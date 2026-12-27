// Talks to the NoMount driver, so redirecting an app needs no CLI of the root manager.
//
// Covers the part of NoMount's own nm that Morphe and the scripts of its modules use, with the same
// arguments and output. The driver takes a page of commands through the payload of a key that is
// never created, a format that has not changed since protocol 22, the first with UID scoped rules.
//
// Hybrid Mount's driver is a fork of NoMount's from before those scopes, and the one used where there
// is no NoMount. It takes the same rules here, see addHybridRule.
//
// See https://github.com/maxsteeel/nomount and https://github.com/Hybrid-Mount/meta-hybrid_mount
#include <errno.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/fsuid.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define KEY_DESCRIPTION "trigger"
#define PAGE_BYTES 4096
// Where the driver leaves the cursor once the whole list was read
#define LIST_END UINT32_MAX

#define EXIT_USAGE 2

struct driver {
    const char *keyType;
    uint64_t magic;
};

static const struct driver NOMOUNT = {"nomount", 0x4E4F4D4F554E54ULL};
static const struct driver HYBRID_MOUNT = {"hybridmount", 0x4859425249444D4FULL};

// The only protocol of Hybrid Mount so far, and the NoMount one whose rules it is made to take
#define HYBRID_PROTOCOL "hm1"
#define HYBRID_NOMOUNT_PROTOCOL 22

enum {
    COMMAND_VERSION = 1,
    COMMAND_ADD_RULE = 2,
    COMMAND_DELETE_RULE = 3,
    COMMAND_LIST_RULES = 9,
    COMMAND_LIST_UIDS = 10
};

enum { FLAG_VIRTUAL_DIR = 1 << 1, FLAG_WHITEOUT = 1 << 2, FLAG_OPAQUE = 1 << 3 };

struct payload {
    uint64_t magic;
    uint32_t command;
    uint32_t targetUid;
    int32_t status;
    uint32_t cursor;
    uint32_t size;
    char data[PAGE_BYTES - 28];
} __attribute__((packed));

_Static_assert(sizeof(struct payload) == PAGE_BYTES, "The driver reads exactly one page");

// The UIDs a rule applies to. All zero, the default, is every UID
struct scope {
    uint32_t first;
    uint32_t last;
    uint32_t excludedFirst;
    uint32_t excludedLast;
};

struct ruleHeader {
    uint32_t flags;
    struct scope scope;
    uint16_t virtualLength;
    uint16_t realLength;
} __attribute__((packed));

struct deleteHeader {
    struct scope scope;
    uint16_t virtualLength;
} __attribute__((packed));

// A Hybrid Mount rule is for every UID, or for a single one that then ignores the rule for every UID
struct hybridRuleHeader {
    uint32_t flags;
    uint32_t uid;
    uint16_t virtualLength;
    uint16_t realLength;
} __attribute__((packed));

struct hybridDeleteHeader {
    uint32_t uid;
    uint16_t virtualLength;
} __attribute__((packed));

#define EVERY_UID 0

static const struct driver *driver = &NOMOUNT;

// The driver rejects a payload that crosses a page
static struct payload payload __attribute__((aligned(PAGE_BYTES)));

// Runs command on the data in the payload and returns 0 or a negative errno. The driver answers
// in the payload and fails the system call either way, so the status tells whether it is there
static int run(uint32_t command) {
    payload.magic = driver->magic;
    payload.command = command;
    payload.status = INT_MIN;
    const uintptr_t address = (uintptr_t) &payload;
    const long result = syscall(SYS_add_key, driver->keyType, KEY_DESCRIPTION, &address, sizeof(address), -1);
    if (payload.status != INT_MIN) return payload.status;
    return result < 0 ? -errno : -EIO;
}

static int report(int status) {
    if (status == 0) return EXIT_SUCCESS;
    fprintf(stderr, "nomount: %s\n", strerror(abs(status)));
    return EXIT_FAILURE;
}

static void clearData(void) {
    payload.cursor = 0;
    payload.size = 0;
}

static bool append(const void *bytes, size_t length) {
    if (length > sizeof(payload.data) - payload.size) return false;
    memcpy(payload.data + payload.size, bytes, length);
    payload.size += length;
    return true;
}

// Leaves the version of the driver in the payload
static int readVersion(void) {
    clearData();
    const int status = run(COMMAND_VERSION);
    if (status != 0) return status;
    return payload.size > sizeof(payload.data) ? -EPROTO : 0;
}

// Picks the driver that is loaded. Hybrid Mount leaves its own out where there is a NoMount
static int findDriver(void) {
    driver = &NOMOUNT;
    const int status = readVersion();
    if (status == 0) return 0;
    driver = &HYBRID_MOUNT;
    if (readVersion() != 0) return status;
    const size_t length = strlen(HYBRID_PROTOCOL);
    return payload.size == length && memcmp(payload.data, HYBRID_PROTOCOL, length) == 0 ? 0 : -EPROTO;
}

static int printVersion(void) {
    if (driver == &HYBRID_MOUNT) printf("%d (", HYBRID_NOMOUNT_PROTOCOL);
    printf("%.*s", (int) payload.size, payload.data);
    printf(driver == &HYBRID_MOUNT ? ")\n" : "\n");
    return EXIT_SUCCESS;
}

static int putHybridRule(uint32_t uid, const char *virtualPath, const char *realPath) {
    const size_t virtualLength = strlen(virtualPath), realLength = strlen(realPath);
    const struct hybridRuleHeader header = {
            .uid = uid, .virtualLength = virtualLength, .realLength = realLength
    };
    clearData();
    if (!append(&header, sizeof(header)) || !append(virtualPath, virtualLength) ||
        !append(realPath, realLength)) {
        return -ENAMETOOLONG;
    }
    return run(COMMAND_ADD_RULE);
}

static int dropHybridRule(uint32_t uid, const char *virtualPath) {
    const size_t virtualLength = strlen(virtualPath);
    const struct hybridDeleteHeader header = {.uid = uid, .virtualLength = virtualLength};
    clearData();
    if (!append(&header, sizeof(header)) || !append(virtualPath, virtualLength)) return -ENAMETOOLONG;
    return run(COMMAND_DELETE_RULE);
}

static bool isEveryUid(struct scope scope) {
    return scope.first == 0 && scope.last == 0 && scope.excludedFirst == 0 && scope.excludedLast == 0;
}

// Whether scope is every UID but one, the only exclusion Hybrid Mount rules can stand in for
static bool isEveryUidButOne(struct scope scope) {
    return scope.first == 0 && scope.last == UINT32_MAX && scope.excludedFirst != 0 &&
           scope.excludedFirst == scope.excludedLast;
}

// Keeps the rule of the excluded UID until the one for every UID is gone, which it would fall back to
static int dropHybridRules(uint32_t excludedUid, const char *virtualPath) {
    const int status = dropHybridRule(EVERY_UID, virtualPath);
    if (status != 0 && status != -ENOENT) return status;
    const int excludedStatus = dropHybridRule(excludedUid, virtualPath);
    return status != 0 ? status : excludedStatus;
}

// Reads the file uid finds at path
static int statAs(uint32_t uid, const char *path, struct stat *file) {
    const int previous = setfsuid(uid);
    // It reports no failure, only the UID that was in place before
    const int status = (uint32_t) setfsuid(-1) != uid ? -EPERM : stat(path, file) != 0 ? -errno : 0;
    setfsuid(previous);
    return status;
}

static bool isSameFile(const struct stat *a, const struct stat *b) {
    return a->st_dev == b->st_dev && a->st_ino == b->st_ino && a->st_size == b->st_size &&
           a->st_mtim.tv_sec == b->st_mtim.tv_sec && a->st_mtim.tv_nsec == b->st_mtim.tv_nsec;
}

// Excludes a UID by giving it a rule of its own that leads the path to the file already there. Drivers
// before Hybrid Mount 6.2.5 report the same protocol but may serve either rule to it, and a
// system_server that finds the patched APK removes the app, so the outcome is checked as that UID
static int addHybridRule(struct scope scope, const char *virtualPath, const char *realPath) {
    if (isEveryUid(scope)) return putHybridRule(EVERY_UID, virtualPath, realPath);
    if (!isEveryUidButOne(scope)) return -EOPNOTSUPP;

    const uint32_t excludedUid = scope.excludedFirst;
    // A rule left in place would show through as the original file
    dropHybridRules(excludedUid, virtualPath);
    struct stat original, excluded, redirected;
    int status = statAs(excludedUid, virtualPath, &original);
    if (status != 0) return status;

    status = putHybridRule(excludedUid, virtualPath, virtualPath);
    if (status == 0) status = putHybridRule(EVERY_UID, virtualPath, realPath);
    if (status == 0) status = statAs(excludedUid, virtualPath, &excluded);
    if (status == 0) status = statAs(getuid(), virtualPath, &redirected);
    if (status == 0 && (!isSameFile(&original, &excluded) || isSameFile(&original, &redirected))) {
        status = -EOPNOTSUPP;
    }
    if (status != 0) dropHybridRules(excludedUid, virtualPath);
    return status;
}

static int deleteHybridRule(struct scope scope, const char *virtualPath) {
    if (isEveryUid(scope)) return dropHybridRule(EVERY_UID, virtualPath);
    if (!isEveryUidButOne(scope)) return -EOPNOTSUPP;
    return dropHybridRules(scope.excludedFirst, virtualPath);
}

static int addRule(struct scope scope, const char *virtualPath, const char *realPath) {
    if (driver == &HYBRID_MOUNT) return report(addHybridRule(scope, virtualPath, realPath));
    const size_t virtualLength = strlen(virtualPath), realLength = strlen(realPath);
    const struct ruleHeader header = {
            .scope = scope, .virtualLength = virtualLength, .realLength = realLength
    };
    clearData();
    if (!append(&header, sizeof(header)) || !append(virtualPath, virtualLength) ||
        !append(realPath, realLength)) {
        return report(-ENAMETOOLONG);
    }
    return report(run(COMMAND_ADD_RULE));
}

static int deleteRule(struct scope scope, const char *virtualPath) {
    if (driver == &HYBRID_MOUNT) return report(deleteHybridRule(scope, virtualPath));
    const size_t virtualLength = strlen(virtualPath);
    const struct deleteHeader header = {.scope = scope, .virtualLength = virtualLength};
    clearData();
    if (!append(&header, sizeof(header)) || !append(virtualPath, virtualLength)) {
        return report(-ENAMETOOLONG);
    }
    return report(run(COMMAND_DELETE_RULE));
}

static void printRange(uint32_t first, uint32_t last) {
    printf("%u", first);
    if (first != last) printf("-%u", last);
}

static void printRule(const struct ruleHeader *rule, const char *paths) {
    printf("%.*s", rule->virtualLength, paths);
    if (rule->flags & FLAG_WHITEOUT) {
        printf(" (whiteout)");
    } else if (rule->flags & FLAG_VIRTUAL_DIR) {
        printf(" (virtual dir)");
    } else {
        printf(" -> %.*s", rule->realLength, paths + rule->virtualLength);
        if (rule->flags & FLAG_OPAQUE) printf(" (opaque)");
    }
    const struct scope scope = rule->scope;
    if (scope.first != 0 || scope.last != 0) {
        printf(" [UID: ");
        printRange(scope.first, scope.last);
        if (scope.excludedFirst != 0) {
            printf(" excl ");
            printRange(scope.excludedFirst, scope.excludedLast);
        }
        printf("]");
    }
    printf("\n");
}

// Reads the header of the next rule in the list at bytes into rule and returns its size, or 0
static size_t readRuleHeader(const char *bytes, size_t available, struct ruleHeader *rule) {
    if (driver == &NOMOUNT) {
        if (available < sizeof(*rule)) return 0;
        memcpy(rule, bytes, sizeof(*rule));
        return sizeof(*rule);
    }
    struct hybridRuleHeader header;
    if (available < sizeof(header)) return 0;
    memcpy(&header, bytes, sizeof(header));
    *rule = (struct ruleHeader) {
            .flags = header.flags, .scope = {.first = header.uid, .last = header.uid},
            .virtualLength = header.virtualLength, .realLength = header.realLength
    };
    return sizeof(header);
}

static int listRules(void) {
    uint32_t cursor = 0;
    do {
        payload.cursor = cursor;
        payload.size = 0;
        const int status = run(COMMAND_LIST_RULES);
        if (status != 0) return report(status);
        if (payload.size == 0) break;
        if (payload.size > sizeof(payload.data) || payload.cursor == cursor) return report(-EPROTO);

        for (size_t offset = 0; offset < payload.size;) {
            struct ruleHeader rule;
            const size_t headerSize = readRuleHeader(payload.data + offset, payload.size - offset, &rule);
            if (headerSize == 0) return report(-EPROTO);
            offset += headerSize;
            const size_t length = (size_t) rule.virtualLength + rule.realLength;
            if (payload.size - offset < length) return report(-EPROTO);
            printRule(&rule, payload.data + offset);
            offset += length;
        }
        cursor = payload.cursor;
    } while (cursor != LIST_END);
    return EXIT_SUCCESS;
}

// Prints the UIDs on the exclusion list, which the driver redirects nothing for
static int listUids(void) {
    const char *separator = "";
    uint32_t cursor = 0;
    printf("[\n");
    do {
        payload.cursor = cursor;
        payload.size = 0;
        const int status = run(COMMAND_LIST_UIDS);
        if (status != 0) return report(status);
        if (payload.size == 0) break;
        if (payload.size > sizeof(payload.data) || payload.size % sizeof(uint32_t) != 0 ||
            payload.cursor == cursor) {
            return report(-EPROTO);
        }

        for (size_t offset = 0; offset < payload.size; offset += sizeof(uint32_t)) {
            uint32_t uid;
            memcpy(&uid, payload.data + offset, sizeof(uid));
            printf("%s  %u", separator, uid);
            separator = ",\n";
        }
        cursor = payload.cursor;
    } while (cursor != LIST_END);
    printf("\n]\n");
    return EXIT_SUCCESS;
}

static bool parseUid(const char *text, char end, uint32_t *uid, const char **rest) {
    if (*text < '0' || *text > '9') return false;
    char *parsed;
    errno = 0;
    const unsigned long long value = strtoull(text, &parsed, 10);
    if (errno != 0 || value > UINT32_MAX || *parsed != end) return false;
    *uid = (uint32_t) value;
    *rest = parsed + 1;
    return true;
}

// Reads a range such as 1000-1000
static bool parseRange(const char *text, uint32_t *first, uint32_t *last) {
    return parseUid(text, '-', first, &text) && parseUid(text, '\0', last, &text) && *first <= *last;
}

// Reads the scope options at the start of arguments and returns how many there are, or -1
static int parseScope(int count, char **arguments, struct scope *scope) {
    int index = 0;
    for (; index < count && strncmp(arguments[index], "--", 2) == 0; index += 2) {
        if (index + 1 == count) return -1;
        const char *option = arguments[index], *value = arguments[index + 1];
        if (strcmp(option, "--uid-range") == 0) {
            if (strcmp(value, "all") == 0) {
                scope->first = 0;
                scope->last = UINT32_MAX;
            } else if (!parseRange(value, &scope->first, &scope->last)) {
                return -1;
            }
        } else if (strcmp(option, "--uid-excluded") != 0 ||
                   !parseRange(value, &scope->excludedFirst, &scope->excludedLast)) {
            return -1;
        }
    }
    return index;
}

static int usage(void) {
    fprintf(stderr,
            "Usage: nm version\n"
            "       nm rule add [scope] <virtual path> <real path>\n"
            "       nm rule del [scope] <virtual path>\n"
            "       nm rule list\n"
            "       nm uid list\n"
            "Scope: --uid-range <all|first-last> [--uid-excluded <first-last>]\n");
    return EXIT_USAGE;
}

int main(int argc, char **argv) {
    const bool isVersion = argc == 2 && strcmp(argv[1], "version") == 0;
    const bool isUidList = argc == 3 && strcmp(argv[1], "uid") == 0 && strcmp(argv[2], "list") == 0;
    if (!isVersion && !isUidList && (argc < 3 || strcmp(argv[1], "rule") != 0)) return usage();
    const int status = findDriver();
    if (status != 0) return report(status);
    if (isVersion) return printVersion();
    if (isUidList) return listUids();

    const char *action = argv[2];
    char **arguments = argv + 3;
    int count = argc - 3;
    if (count == 0 && strcmp(action, "list") == 0) return listRules();

    struct scope scope = {0};
    const int options = parseScope(count, arguments, &scope);
    if (options < 0) return usage();
    arguments += options;
    count -= options;
    // The driver has no working directory to resolve a relative path from
    for (int i = 0; i < count; i++) {
        if (arguments[i][0] != '/') return usage();
    }

    if (count == 2 && strcmp(action, "add") == 0) return addRule(scope, arguments[0], arguments[1]);
    if (count == 1 && strcmp(action, "del") == 0) return deleteRule(scope, arguments[0]);
    return usage();
}
