# sidra.sdr — Self-Hosting Sidra Compiler Makefile

UNAME_S := $(shell uname -s)
UNAME_M := $(shell uname -m)

ifeq ($(origin CC),default)
  CC := clang
endif
CC                  ?= clang
BUILD_DIR           := build
DIST_DIR            ?= dist
VERSION             ?= dev
RUNTIME_LIB         := $(BUILD_DIR)/libsidra_runtime.a
RUNTIME_BC_LIB      := $(BUILD_DIR)/libsidra_runtime_bc.a
RUNTIME_BC_META     := $(BUILD_DIR)/libsidra_runtime_bc.meta
RUNTIME_IOS_LIB     := $(BUILD_DIR)/libsidra_runtime_ios.a
RUNTIME_IOS_SIM_LIB := $(BUILD_DIR)/libsidra_runtime_ios_sim.a
BOOTSTRAP_LOCK      := bootstrap/stage0.json
BOOTSTRAP_TAG       ?=
STAGE0_DIR          := $(BUILD_DIR)/stage0
STAGE0_STAMP        := $(STAGE0_DIR)/.stage0_lock_stamp
COMPILER_SRCS            := $(wildcard src/*.sdr src/*/*.sdr src/*/*/*.sdr src/*/*/*/*.sdr)
RUNTIME_SRCS             := $(wildcard runtime/src/*.sdr runtime/src/*/*.sdr)
PAL_C_OBJS               := $(BUILD_DIR)/sdr_pal.o $(BUILD_DIR)/sdr_os_fs.o $(BUILD_DIR)/sdr_os_net.o $(BUILD_DIR)/sdr_os_poll.o $(BUILD_DIR)/sdr_os_proc.o
RUNTIME_SDR_OBJS         := $(BUILD_DIR)/runtime.o $(BUILD_DIR)/conc.o $(BUILD_DIR)/sys_fs.o
RUNTIME_SDR_BC_OBJS      := $(BUILD_DIR)/runtime_bc.o $(BUILD_DIR)/conc_bc.o $(BUILD_DIR)/sys_fs.o
ENTRY               := src/sidra.sdr
PREFIX              ?= $(HOME)/.sidra
XCODE_DEV           ?= /Applications/Xcode.app/Contents/Developer
IOS_CFLAGS          ?= -O2 -Wall -Wextra -Iruntime/include
IOS_CFLAGS_COLD      = $(IOS_CFLAGS) -Oz

ifeq ($(OS),Windows_NT)
  HOST_OS      := windows
  HOST_ARCH    := x86_64
  HOST_ENV     :=
  HOST_TARGET  := -D_CRT_SECURE_NO_WARNINGS
  HOST_SECTION_FLAGS := -ffunction-sections -fdata-sections
  HOST_LIBS    := -lws2_32 -lbcrypt -ladvapi32 -Wl,/STACK:16777216
  HOST_PTHREAD :=
  EXE_EXT      := .exe
  ifeq ($(origin AR),default)
    AR := llvm-ar
  endif
  AR           ?= llvm-ar
  BC_AR        ?= $(shell if command -v lld-link >/dev/null 2>&1 || command -v lld-link.exe >/dev/null 2>&1; then for c in llvm-ar llvm-ar-20 llvm-ar-19 llvm-ar-18; do if command -v $$c >/dev/null 2>&1; then echo $$c; break; fi; done; fi)
  PYTHON       ?= $(shell command -v python3 >/dev/null 2>&1 && echo python3 || echo python)
else ifeq ($(UNAME_S),Darwin)
  HOST_OS      := darwin
  HOST_ARCH    := $(if $(filter arm64 aarch64,$(UNAME_M)),arm64,x86_64)
  HOST_ENV     := MACOSX_DEPLOYMENT_TARGET=14.0
  HOST_TARGET  := -target $(HOST_ARCH)-apple-macosx14.0
  HOST_SECTION_FLAGS :=
  HOST_LIBS    :=
  HOST_PTHREAD := -pthread
  EXE_EXT      :=
  AR           ?= ar
  BC_AR        ?= $(shell for c in llvm-ar llvm-ar-20 llvm-ar-19 llvm-ar-18 /usr/bin/ar; do if command -v $$c >/dev/null 2>&1 || [ -x "$$c" ]; then echo $$c; break; fi; done)
  PYTHON       ?= python3
else
  HOST_OS      := linux
  HOST_ARCH    := $(if $(filter aarch64 arm64,$(UNAME_M)),arm64,x86_64)
  HOST_ENV     :=
  HOST_TARGET  :=
  HOST_SECTION_FLAGS := -ffunction-sections -fdata-sections
  HOST_LIBS    := -lm
  HOST_PTHREAD := -pthread
  EXE_EXT      :=
  AR           ?= ar
  BC_AR        ?= $(shell if command -v ld.lld >/dev/null 2>&1 || [ -x /usr/bin/ld.lld ] || [ -x /usr/local/bin/ld.lld ]; then for c in llvm-ar llvm-ar-20 llvm-ar-19 llvm-ar-18; do if command -v $$c >/dev/null 2>&1; then echo $$c; break; fi; done; fi)
  PYTHON       ?= python3
endif
META_OS := $(if $(filter darwin,$(HOST_OS)),macos,$(HOST_OS))
LLVM_NM := $(shell for c in llvm-nm llvm-nm-20 llvm-nm-19 llvm-nm-18; do if command -v $$c >/dev/null 2>&1; then echo $$c; break; fi; done)

CFLAGS ?= $(HOST_TARGET) $(HOST_SECTION_FLAGS) -O2 -Wall -Wextra -Iruntime/include
CFLAGS_COLD = $(CFLAGS) -Oz
STAGE0_OPT ?= -O2
STAGE1_OPT ?= -O2
DEV_OPT    ?= -O1
DEV_LTO    ?= 0
STAGE0_CHECK_CMD   := $(PYTHON) scripts/fetch_stage0.py --lock $(BOOTSTRAP_LOCK) --dest $(STAGE0_DIR) --platform $(HOST_OS)-$(HOST_ARCH)

ifeq ($(origin STAGE0),undefined)
  STAGE0                 := $(STAGE0_DIR)/bin/sidra$(EXE_EXT)
  STAGE0_BIN_NEEDS_FETCH := 1
  STAGE0_DEP             := $(STAGE0_STAMP)
else
  STAGE0_BIN_NEEDS_FETCH := 0
  STAGE0_DEP             :=
endif

ifeq ($(origin STAGE0_RUNTIME),undefined)
  ifeq ($(STAGE0_BIN_NEEDS_FETCH),1)
    STAGE0_RUNTIME        := $(STAGE0_DIR)/lib/libsidra_runtime.a
    STAGE0_RT_NEEDS_FETCH := 1
    STAGE0_RUNTIME_DEP    := $(STAGE0_STAMP)
  else
    STAGE0_SIBLING_RT := $(shell $(PYTHON) -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]).parent.parent / "lib" / "libsidra_runtime.a"; print(p if p.is_file() else "")' "$(STAGE0)")
    ifneq ($(STAGE0_SIBLING_RT),)
      STAGE0_RUNTIME        := $(STAGE0_SIBLING_RT)
      STAGE0_RT_NEEDS_FETCH := 0
      STAGE0_RUNTIME_DEP    :=
    else
      STAGE0_RUNTIME        := $(STAGE0_DIR)/lib/libsidra_runtime.a
      STAGE0_RT_NEEDS_FETCH := 1
      STAGE0_RUNTIME_DEP    := $(STAGE0_STAMP)
    endif
  endif
else
  STAGE0_RT_NEEDS_FETCH := 0
  STAGE0_RUNTIME_DEP    :=
endif

HOST_SIDRA  ?= $(shell if [ -x "$(PREFIX)/bin/sidra$(EXE_EXT)" ]; then echo "$(PREFIX)/bin/sidra$(EXE_EXT)"; elif command -v sidra >/dev/null 2>&1; then command -v sidra; else echo "$(STAGE0)"; fi)
DEV_RUNTIME ?= $(if $(wildcard $(RUNTIME_LIB)),$(RUNTIME_LIB),$(if $(wildcard $(PREFIX)/lib/libsidra_runtime.a),$(PREFIX)/lib/libsidra_runtime.a,$(STAGE0_RUNTIME)))

.PHONY: all dev runtime runtime-ios runtime-ios-sim stdlib-bundle stdlib-sdri-bundle check-docs stage0 stage1 stage2 stage3 bootstrap update-bootstrap dist install install-fast test test-compiletest test-sanitizers verify-core clean

all: stage2

# Fast 1-stage local development compiler build (~8s warm incremental; skips
# ThinLTO and 3-stage fixed-point verification, which remain enforced by `make bootstrap`
# and PR CI). Always delegates to `$(HOST_SIDRA) build` so
# Sidra's own content-hash cache handles sub-second edits and zero-change hits.
dev: | $(BUILD_DIR)
	@if [ "$(HOST_SIDRA)" = "$(STAGE0_DIR)/bin/sidra$(EXE_EXT)" ] || [ "$(DEV_RUNTIME)" = "$(STAGE0_DIR)/lib/libsidra_runtime.a" ]; then \
		$(STAGE0_CHECK_CMD); \
	fi
	@$(HOST_ENV) SIDRA_LTO=$(DEV_LTO) CC="$(CC)" $(PYTHON) scripts/stage0_build.py "$(HOST_SIDRA)" build --runtime "$(DEV_RUNTIME)" $(DEV_OPT) -o $(BUILD_DIR)/sidra$(EXE_EXT) || { \
		rc=$$?; \
		if [ "$(HOST_SIDRA)" != "$(STAGE0_DIR)/bin/sidra$(EXE_EXT)" ] && [ -f "$(BOOTSTRAP_LOCK)" ] && [ "$(BOOTSTRAP_LOCK)" -nt "$(HOST_SIDRA)" ]; then \
			echo "hint: $(HOST_SIDRA) is older than $(BOOTSTRAP_LOCK) (grammar/IR cutover?); run 'make stage0 && HOST_SIDRA=$(STAGE0_DIR)/bin/sidra$(EXE_EXT) make dev' or roll 'make install-fast' on main" >&2; \
		fi; \
		exit $$rc; \
	}

$(BUILD_DIR):
	@mkdir -p $(BUILD_DIR)

runtime: $(RUNTIME_LIB) $(if $(BC_AR),$(RUNTIME_BC_LIB),)
ifeq ($(strip $(BC_AR)),)
	rm -f $(RUNTIME_BC_LIB) $(RUNTIME_BC_META)
endif

$(BUILD_DIR)/sdr_pal.o: runtime/sdr_pal.c runtime/include/*.h | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(CFLAGS) -c runtime/sdr_pal.c -o $(BUILD_DIR)/sdr_pal.o

$(BUILD_DIR)/sdr_os_fs.o: runtime/sdr_os_fs.c runtime/include/*.h | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(CFLAGS_COLD) -c runtime/sdr_os_fs.c -o $(BUILD_DIR)/sdr_os_fs.o

$(BUILD_DIR)/sdr_os_net.o: runtime/sdr_os_net.c runtime/include/*.h | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(CFLAGS_COLD) -c runtime/sdr_os_net.c -o $(BUILD_DIR)/sdr_os_net.o

$(BUILD_DIR)/sdr_os_poll.o: runtime/sdr_os_poll.c runtime/include/*.h | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(CFLAGS) -c runtime/sdr_os_poll.c -o $(BUILD_DIR)/sdr_os_poll.o

$(BUILD_DIR)/sdr_os_proc.o: runtime/sdr_os_proc.c runtime/include/*.h | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(CFLAGS_COLD) -c runtime/sdr_os_proc.c -o $(BUILD_DIR)/sdr_os_proc.o

$(BUILD_DIR)/runtime.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) $(RUNTIME_SRCS) | $(BUILD_DIR)
	$(BUILD_DIR)/sidra1$(EXE_EXT) --freestanding --no-project --src-root runtime/src -e runtime/src/runtime.sdr -o $(BUILD_DIR)/runtime.ll

$(BUILD_DIR)/runtime.o: $(BUILD_DIR)/runtime.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(HOST_SECTION_FLAGS) -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/runtime.ll -o $(BUILD_DIR)/runtime.o

$(BUILD_DIR)/conc.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) runtime/src/conc.sdr runtime/src/rc_types.sdr runtime/src/rc_types/kernel.sdr runtime/src/rc_cycle_kernel.sdr runtime/src/rt_externs.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra1$(EXE_EXT) --freestanding --no-project --src-root runtime/src -e runtime/src/conc.sdr -o $(BUILD_DIR)/conc.ll

$(BUILD_DIR)/conc.o: $(BUILD_DIR)/conc.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(HOST_SECTION_FLAGS) -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/conc.ll -o $(BUILD_DIR)/conc.o

$(BUILD_DIR)/sys_fs.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) runtime/src/sys_fs.sdr runtime/src/rt_externs.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra1$(EXE_EXT) --freestanding --no-project --src-root runtime/src -e runtime/src/sys_fs.sdr -o $(BUILD_DIR)/sys_fs.ll

$(BUILD_DIR)/sys_fs.o: $(BUILD_DIR)/sys_fs.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(HOST_SECTION_FLAGS) -Oz -Wno-override-module -x ir -c $(BUILD_DIR)/sys_fs.ll -o $(BUILD_DIR)/sys_fs.o

$(RUNTIME_LIB): $(RUNTIME_SDR_OBJS) $(PAL_C_OBJS) | $(BUILD_DIR)
	rm -f $(RUNTIME_LIB)
	$(AR) rcs $(RUNTIME_LIB) $(RUNTIME_SDR_OBJS) $(PAL_C_OBJS)

$(BUILD_DIR)/runtime_bc.o: $(BUILD_DIR)/runtime.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(HOST_SECTION_FLAGS) -O2 -flto=thin -Wno-override-module -x ir -c $(BUILD_DIR)/runtime.ll -o $(BUILD_DIR)/runtime_bc.o

$(BUILD_DIR)/conc_bc.o: $(BUILD_DIR)/conc.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(HOST_SECTION_FLAGS) -O2 -flto=thin -Wno-override-module -x ir -c $(BUILD_DIR)/conc.ll -o $(BUILD_DIR)/conc_bc.o

$(RUNTIME_BC_LIB): $(RUNTIME_SDR_BC_OBJS) $(PAL_C_OBJS) $(RUNTIME_LIB) | $(BUILD_DIR)
	rm -f $(RUNTIME_BC_LIB) $(RUNTIME_BC_META)
	$(BC_AR) rcs $(RUNTIME_BC_LIB) $(RUNTIME_SDR_BC_OBJS) $(PAL_C_OBJS)
	@$(PYTHON) scripts/gen_rt_bc_meta.py "$(CC)" "$(RUNTIME_LIB)" "$(HOST_ARCH)-$(META_OS)" "$(RUNTIME_BC_META)" "$(RUNTIME_BC_LIB)" "$(LLVM_NM)"

runtime-ios: $(RUNTIME_IOS_LIB)

$(RUNTIME_IOS_LIB): $(BUILD_DIR)/runtime.ll $(BUILD_DIR)/conc.ll $(BUILD_DIR)/sys_fs.ll runtime/sdr_pal.c runtime/sdr_os_fs.c runtime/sdr_os_net.c runtime/sdr_os_poll.c runtime/sdr_os_proc.c runtime/include/*.h | $(BUILD_DIR)
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/runtime.ll -o $(BUILD_DIR)/ios_runtime.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/conc.ll -o $(BUILD_DIR)/ios_conc.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 -Oz -Wno-override-module -x ir -c $(BUILD_DIR)/sys_fs.ll -o $(BUILD_DIR)/ios_sys_fs.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 $(IOS_CFLAGS) -c runtime/sdr_pal.c -o $(BUILD_DIR)/ios_sdr_pal.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 $(IOS_CFLAGS_COLD) -c runtime/sdr_os_fs.c -o $(BUILD_DIR)/ios_sdr_os_fs.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 $(IOS_CFLAGS_COLD) -c runtime/sdr_os_net.c -o $(BUILD_DIR)/ios_sdr_os_net.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 $(IOS_CFLAGS) -c runtime/sdr_os_poll.c -o $(BUILD_DIR)/ios_sdr_os_poll.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 $(IOS_CFLAGS_COLD) -c runtime/sdr_os_proc.c -o $(BUILD_DIR)/ios_sdr_os_proc.o
	rm -f $(RUNTIME_IOS_LIB)
	ar rcs $(RUNTIME_IOS_LIB) $(BUILD_DIR)/ios_runtime.o $(BUILD_DIR)/ios_conc.o $(BUILD_DIR)/ios_sys_fs.o $(BUILD_DIR)/ios_sdr_pal.o $(BUILD_DIR)/ios_sdr_os_fs.o $(BUILD_DIR)/ios_sdr_os_net.o $(BUILD_DIR)/ios_sdr_os_poll.o $(BUILD_DIR)/ios_sdr_os_proc.o

runtime-ios-sim: $(RUNTIME_IOS_SIM_LIB)

$(RUNTIME_IOS_SIM_LIB): $(BUILD_DIR)/runtime.ll $(BUILD_DIR)/conc.ll $(BUILD_DIR)/sys_fs.ll runtime/sdr_pal.c runtime/sdr_os_fs.c runtime/sdr_os_net.c runtime/sdr_os_poll.c runtime/sdr_os_proc.c runtime/include/*.h | $(BUILD_DIR)
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/runtime.ll -o $(BUILD_DIR)/iossim_runtime.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/conc.ll -o $(BUILD_DIR)/iossim_conc.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator -Oz -Wno-override-module -x ir -c $(BUILD_DIR)/sys_fs.ll -o $(BUILD_DIR)/iossim_sys_fs.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator $(IOS_CFLAGS) -c runtime/sdr_pal.c -o $(BUILD_DIR)/iossim_sdr_pal.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator $(IOS_CFLAGS_COLD) -c runtime/sdr_os_fs.c -o $(BUILD_DIR)/iossim_sdr_os_fs.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator $(IOS_CFLAGS_COLD) -c runtime/sdr_os_net.c -o $(BUILD_DIR)/iossim_sdr_os_net.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator $(IOS_CFLAGS) -c runtime/sdr_os_poll.c -o $(BUILD_DIR)/iossim_sdr_os_poll.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator $(IOS_CFLAGS_COLD) -c runtime/sdr_os_proc.c -o $(BUILD_DIR)/iossim_sdr_os_proc.o
	rm -f $(RUNTIME_IOS_SIM_LIB)
	ar rcs $(RUNTIME_IOS_SIM_LIB) $(BUILD_DIR)/iossim_runtime.o $(BUILD_DIR)/iossim_conc.o $(BUILD_DIR)/iossim_sys_fs.o $(BUILD_DIR)/iossim_sdr_pal.o $(BUILD_DIR)/iossim_sdr_os_fs.o $(BUILD_DIR)/iossim_sdr_os_net.o $(BUILD_DIR)/iossim_sdr_os_poll.o $(BUILD_DIR)/iossim_sdr_os_proc.o

stdlib-bundle:
	$(PYTHON) scripts/gen_stdlib.py

stdlib-sdri-bundle:
	$(MAKE) stdlib-bundle
	$(MAKE) dev
	$(BUILD_DIR)/sidra$(EXE_EXT) --emit-builtin-stdlib-sdri src/stdlib_sdri_bundle.sdr

check-docs:
	$(PYTHON) scripts/check_agent_docs.py

stage0: | $(BUILD_DIR)
	$(STAGE0_CHECK_CMD)

$(STAGE0_STAMP): $(BOOTSTRAP_LOCK) scripts/fetch_stage0.py | $(BUILD_DIR)
	$(STAGE0_CHECK_CMD)

stage1: $(BUILD_DIR)/sidra1$(EXE_EXT)

$(BUILD_DIR)/stage1.ll: $(STAGE0_DEP) $(COMPILER_SRCS) sidra.toml sidra.lock scripts/stage0_build.py | $(BUILD_DIR)
	@if [ "$(STAGE0_BIN_NEEDS_FETCH)" = "1" ]; then $(STAGE0_CHECK_CMD); fi
	$(PYTHON) scripts/stage0_build.py "$(STAGE0)" build -e -o $(BUILD_DIR)/stage1.ll

$(BUILD_DIR)/sidra1$(EXE_EXT): $(STAGE0_DEP) $(STAGE0_RUNTIME_DEP) $(COMPILER_SRCS) sidra.toml sidra.lock scripts/stage0_build.py | $(BUILD_DIR)
	@if [ "$(STAGE0_BIN_NEEDS_FETCH)" = "1" ] || [ "$(STAGE0_RT_NEEDS_FETCH)" = "1" ]; then $(STAGE0_CHECK_CMD); fi
	$(HOST_ENV) CC="$(CC)" $(PYTHON) scripts/stage0_build.py "$(STAGE0)" build --runtime "$(STAGE0_RUNTIME)" $(STAGE1_OPT) -o $(BUILD_DIR)/sidra1$(EXE_EXT)

stage2: $(BUILD_DIR)/sidra2$(EXE_EXT)

$(BUILD_DIR)/stage2.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) $(COMPILER_SRCS) sidra.toml sidra.lock
	$(BUILD_DIR)/sidra1$(EXE_EXT) build -e -o $(BUILD_DIR)/stage2.ll

$(BUILD_DIR)/sidra2$(EXE_EXT): $(BUILD_DIR)/sidra1$(EXE_EXT) $(RUNTIME_LIB) $(if $(BC_AR),$(RUNTIME_BC_LIB),) $(COMPILER_SRCS) sidra.toml sidra.lock
	env -u SIDRA_RUNTIME $(HOST_ENV) CC="$(CC)" $(BUILD_DIR)/sidra1$(EXE_EXT) build -O2 -o $(BUILD_DIR)/sidra2$(EXE_EXT)

stage3: $(BUILD_DIR)/sidra3$(EXE_EXT)

$(BUILD_DIR)/stage3.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) $(COMPILER_SRCS) sidra.toml sidra.lock
	$(BUILD_DIR)/sidra2$(EXE_EXT) build -e -o $(BUILD_DIR)/stage3.ll

$(BUILD_DIR)/sidra3$(EXE_EXT): $(BUILD_DIR)/stage3.ll $(RUNTIME_LIB)
	$(HOST_ENV) $(CC) $(HOST_TARGET) -O2 -Wno-override-module $(HOST_PTHREAD) -x ir $(BUILD_DIR)/stage3.ll -x none $(RUNTIME_LIB) $(HOST_LIBS) -o $(BUILD_DIR)/sidra3$(EXE_EXT)

$(BUILD_DIR)/runtime_stage2.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) $(RUNTIME_SRCS) | $(BUILD_DIR)
	$(BUILD_DIR)/sidra2$(EXE_EXT) --freestanding --no-project --src-root runtime/src -e runtime/src/runtime.sdr -o $(BUILD_DIR)/runtime_stage2.ll

$(BUILD_DIR)/conc_stage2.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) runtime/src/conc.sdr runtime/src/rc_types.sdr runtime/src/rc_types/kernel.sdr runtime/src/rc_cycle_kernel.sdr runtime/src/rt_externs.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra2$(EXE_EXT) --freestanding --no-project --src-root runtime/src -e runtime/src/conc.sdr -o $(BUILD_DIR)/conc_stage2.ll

$(BUILD_DIR)/sys_fs_stage2.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) runtime/src/sys_fs.sdr runtime/src/rt_externs.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra2$(EXE_EXT) --freestanding --no-project --src-root runtime/src -e runtime/src/sys_fs.sdr -o $(BUILD_DIR)/sys_fs_stage2.ll

bootstrap: $(BUILD_DIR)/stage2.ll $(BUILD_DIR)/stage3.ll $(BUILD_DIR)/runtime.ll $(BUILD_DIR)/runtime_stage2.ll $(BUILD_DIR)/conc.ll $(BUILD_DIR)/conc_stage2.ll $(BUILD_DIR)/sys_fs.ll $(BUILD_DIR)/sys_fs_stage2.ll $(BUILD_DIR)/sidra2$(EXE_EXT)
	diff -u $(BUILD_DIR)/stage2.ll $(BUILD_DIR)/stage3.ll
	diff -u $(BUILD_DIR)/runtime.ll $(BUILD_DIR)/runtime_stage2.ll
	diff -u $(BUILD_DIR)/conc.ll $(BUILD_DIR)/conc_stage2.ll
	diff -u $(BUILD_DIR)/sys_fs.ll $(BUILD_DIR)/sys_fs_stage2.ll
	cp $(BUILD_DIR)/sidra2$(EXE_EXT) $(BUILD_DIR)/sidra3$(EXE_EXT)
	@echo "Fixed-point verified: stage2.ll == stage3.ll, runtime.ll, conc.ll, and sys_fs.ll."

update-bootstrap:
	@if [ -z "$(BOOTSTRAP_TAG)" ]; then \
		echo "usage: make update-bootstrap BOOTSTRAP_TAG=vX.Y.Z" >&2; \
		echo "Steps to refresh the Stage-0 bootstrap seed lockfile:" >&2; \
		echo "  1. Publish a GitHub Release with all 5 platform archives + SHA256SUMS.txt." >&2; \
		echo "  2. Run: make update-bootstrap BOOTSTRAP_TAG=<tag>" >&2; \
		echo "  3. Verify a clean bootstrap: rm -rf $(STAGE0_DIR) && make runtime bootstrap" >&2; \
		exit 2; \
	fi
	$(PYTHON) scripts/fetch_stage0.py --lock $(BOOTSTRAP_LOCK) --update-lock "$(BOOTSTRAP_TAG)"
	@echo "Updated $(BOOTSTRAP_LOCK) to $(BOOTSTRAP_TAG). Run 'rm -rf $(STAGE0_DIR) && make runtime bootstrap' to verify."

dist: $(BUILD_DIR)/sidra2$(EXE_EXT) $(RUNTIME_LIB)
	VERSION="$(VERSION)" DIST_DIR="$(DIST_DIR)" BUILD_DIR="$(BUILD_DIR)" CC="$(CC)" SIDRA_BIN="$(BUILD_DIR)/sidra2$(EXE_EXT)" sh scripts/package_release.sh

install: $(BUILD_DIR)/sidra3$(EXE_EXT) $(RUNTIME_LIB)
	@mkdir -p "$(PREFIX)/bin" "$(PREFIX)/lib/sidra"
	cp $(BUILD_DIR)/sidra3$(EXE_EXT) "$(PREFIX)/bin/sidra$(EXE_EXT).new.$$$$" && mv -f "$(PREFIX)/bin/sidra$(EXE_EXT).new.$$$$" "$(PREFIX)/bin/sidra$(EXE_EXT)"
	cp $(RUNTIME_LIB) "$(PREFIX)/lib/libsidra_runtime.a.new.$$$$" && mv -f "$(PREFIX)/lib/libsidra_runtime.a.new.$$$$" "$(PREFIX)/lib/libsidra_runtime.a"
	@ver="$(VERSION)"; ver="$${ver#v}"; \
	if [ "$$ver" = "dev" ] || [ -z "$$ver" ]; then \
		rm -f "$(PREFIX)/lib/sidra/VERSION"; \
	else \
		printf '%s\n' "$$ver" > "$(PREFIX)/lib/sidra/VERSION.new.$$$$" && mv -f "$(PREFIX)/lib/sidra/VERSION.new.$$$$" "$(PREFIX)/lib/sidra/VERSION"; \
	fi
	@if [ -n "$(BC_AR)" ] && [ -f "$(RUNTIME_BC_LIB)" ] && [ -f "$(RUNTIME_BC_META)" ]; then \
		cp "$(RUNTIME_BC_LIB)" "$(PREFIX)/lib/libsidra_runtime_bc.a.new.$$$$" && mv -f "$(PREFIX)/lib/libsidra_runtime_bc.a.new.$$$$" "$(PREFIX)/lib/libsidra_runtime_bc.a"; \
		cp "$(RUNTIME_BC_META)" "$(PREFIX)/lib/libsidra_runtime_bc.meta.new.$$$$" && mv -f "$(PREFIX)/lib/libsidra_runtime_bc.meta.new.$$$$" "$(PREFIX)/lib/libsidra_runtime_bc.meta"; \
	else \
		rm -f "$(PREFIX)/lib/libsidra_runtime_bc.a" "$(PREFIX)/lib/libsidra_runtime_bc.meta"; \
	fi
	@if [ -f "tools/sidra_lldb.py" ]; then cp "tools/sidra_lldb.py" "$(PREFIX)/lib/sidra_lldb.py.new.$$$$" && mv -f "$(PREFIX)/lib/sidra_lldb.py.new.$$$$" "$(PREFIX)/lib/sidra_lldb.py"; fi
	@if [ -f "$(RUNTIME_IOS_LIB)" ]; then cp "$(RUNTIME_IOS_LIB)" "$(PREFIX)/lib/libsidra_runtime_ios.a.new.$$$$" && mv -f "$(PREFIX)/lib/libsidra_runtime_ios.a.new.$$$$" "$(PREFIX)/lib/libsidra_runtime_ios.a"; fi
	@if [ -f "$(RUNTIME_IOS_SIM_LIB)" ]; then cp "$(RUNTIME_IOS_SIM_LIB)" "$(PREFIX)/lib/libsidra_runtime_ios_sim.a.new.$$$$" && mv -f "$(PREFIX)/lib/libsidra_runtime_ios_sim.a.new.$$$$" "$(PREFIX)/lib/libsidra_runtime_ios_sim.a"; fi
	@if [ -d "$(HOME)/.local/bin" ]; then ln -sf "$(PREFIX)/bin/sidra$(EXE_EXT)" "$(HOME)/.local/bin/sidra$(EXE_EXT)"; fi
	@echo "Installed sidra toolchain to $(PREFIX)/bin/sidra$(EXE_EXT)"

# Fast atomic rolling install from `make dev` (`build/sidra`) into `$(PREFIX)`.
# Run on clean `main` immediately after merging a grammar/IR PR so sibling worktrees
# pick up the updated `HOST_SIDRA` without falling back to `stage0`.
install-fast: dev
	@mkdir -p "$(PREFIX)/bin" "$(PREFIX)/lib/sidra"
	cp $(BUILD_DIR)/sidra$(EXE_EXT) "$(PREFIX)/bin/sidra$(EXE_EXT).new.$$$$" && mv -f "$(PREFIX)/bin/sidra$(EXE_EXT).new.$$$$" "$(PREFIX)/bin/sidra$(EXE_EXT)"
	@if [ -f "$(DEV_RUNTIME)" ] && [ "$(DEV_RUNTIME)" != "$(PREFIX)/lib/libsidra_runtime.a" ]; then \
		cp "$(DEV_RUNTIME)" "$(PREFIX)/lib/libsidra_runtime.a.new.$$$$" && mv -f "$(PREFIX)/lib/libsidra_runtime.a.new.$$$$" "$(PREFIX)/lib/libsidra_runtime.a"; \
	fi
	@ver="$(VERSION)"; ver="$${ver#v}"; \
	if [ "$$ver" = "dev" ] || [ -z "$$ver" ]; then \
		rm -f "$(PREFIX)/lib/sidra/VERSION"; \
	else \
		printf '%s\n' "$$ver" > "$(PREFIX)/lib/sidra/VERSION.new.$$$$" && mv -f "$(PREFIX)/lib/sidra/VERSION.new.$$$$" "$(PREFIX)/lib/sidra/VERSION"; \
	fi
	@if [ -d "$(HOME)/.local/bin" ]; then ln -sf "$(PREFIX)/bin/sidra$(EXE_EXT)" "$(HOME)/.local/bin/sidra$(EXE_EXT)"; fi
	@echo "Fast-installed dev sidra toolchain to $(PREFIX)/bin/sidra$(EXE_EXT)"

COMPILETEST_BIN     := $(BUILD_DIR)/compiletest$(EXE_EXT)
COMPILETEST_SRCS    := tools/compiletest.sdr $(wildcard tools/compiletest/*.sdr)
COMPILETEST_SIDRA   ?= $(BUILD_DIR)/sidra2$(EXE_EXT)
COMPILETEST_RUNTIME ?= $(RUNTIME_LIB)

test: check-docs $(BUILD_DIR)/sidra2$(EXE_EXT)
	CC="$(CC)" SIDRA_BIN=$(BUILD_DIR)/sidra2$(EXE_EXT) SIDRA_RUNTIME=$(RUNTIME_LIB) sh tests/run_tests.sh

test-compiletest: $(if $(filter $(BUILD_DIR)/sidra2$(EXE_EXT),$(COMPILETEST_SIDRA)),$(BUILD_DIR)/sidra2$(EXE_EXT),) $(if $(filter $(RUNTIME_LIB),$(COMPILETEST_RUNTIME)),$(RUNTIME_LIB),) $(COMPILETEST_SRCS) verify/compiletest_header_protocol.sdr | $(BUILD_DIR)
	$(HOST_ENV) CC="$(CC)" "$(COMPILETEST_SIDRA)" check --no-project --src-root tools tools/compiletest.sdr
	$(HOST_ENV) CC="$(CC)" "$(COMPILETEST_SIDRA)" verify --check-wired --no-project --src-root tools tools/compiletest.sdr
	$(HOST_ENV) CC="$(CC)" "$(COMPILETEST_SIDRA)" verify --protocol --induction --no-project --src-root tools verify/compiletest_header_protocol.sdr
	$(HOST_ENV) CC="$(CC)" "$(COMPILETEST_SIDRA)" build --no-project --src-root tools -O2 --runtime "$(COMPILETEST_RUNTIME)" -o $(COMPILETEST_BIN) tools/compiletest.sdr
	CC="$(CC)" SIDRA_BIN="$(COMPILETEST_SIDRA)" SIDRA_RUNTIME="$(COMPILETEST_RUNTIME)" $(COMPILETEST_BIN) --dir tests/cases -v
	CC="$(CC)" COMPILETEST_BIN="$(COMPILETEST_BIN)" SIDRA_BIN="$(COMPILETEST_SIDRA)" SIDRA_RUNTIME="$(COMPILETEST_RUNTIME)" CASES_DIR=tests/cases sh tests/compiletest_neg.sh

test-sanitizers: $(BUILD_DIR)/sidra2$(EXE_EXT)
	CC="$(CC)" SIDRA_BIN=$(BUILD_DIR)/sidra2$(EXE_EXT) sh tests/run_sanitizers.sh

verify-core: $(BUILD_DIR)/sidra2$(EXE_EXT)
	cd formal && lake build sidra-check
	CC="$(CC)" SIDRA_BIN=$(BUILD_DIR)/sidra2$(EXE_EXT) SIDRA_RUNTIME=$(RUNTIME_LIB) sh formal/tests/verify_core.sh

clean:
	rm -rf $(BUILD_DIR) $(DIST_DIR)
