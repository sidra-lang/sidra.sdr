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
RUNTIME_STAGE0_LIB  := $(BUILD_DIR)/libsidra_runtime_stage0.a
RUNTIME_IOS_LIB     := $(BUILD_DIR)/libsidra_runtime_ios.a
RUNTIME_IOS_SIM_LIB := $(BUILD_DIR)/libsidra_runtime_ios_sim.a
BOOTSTRAP_SEED      := bootstrap/stage0.ll.xz
BOOTSTRAP_BASE_SEED   := bootstrap/stage0_base.ll.xz
BOOTSTRAP_CONC_SEED   := bootstrap/stage0_conc.ll.xz
BOOTSTRAP_GC_AUX_SEED := bootstrap/stage0_gc_aux.ll.xz
BOOTSTRAP_GC_SEED     := bootstrap/stage0_gc.ll.xz
ENTRY               := src/sidra.sdr
PREFIX              ?= $(HOME)/.sidra
XCODE_DEV           ?= /Applications/Xcode.app/Contents/Developer
IOS_CFLAGS          ?= -O2 -Wall -Wextra -Iruntime/include

ifeq ($(OS),Windows_NT)
  HOST_OS      := windows
  HOST_ARCH    := x86_64
  HOST_ENV     :=
  HOST_TARGET  := -D_CRT_SECURE_NO_WARNINGS
  HOST_LIBS    := -lws2_32 -lbcrypt -ladvapi32 -Wl,/STACK:16777216
  HOST_PTHREAD :=
  EXE_EXT      := .exe
  AR           ?= llvm-ar
  PYTHON       ?= $(shell command -v python3 >/dev/null 2>&1 && echo python3 || echo python)
else ifeq ($(UNAME_S),Darwin)
  HOST_OS      := darwin
  HOST_ARCH    := $(if $(filter arm64 aarch64,$(UNAME_M)),arm64,x86_64)
  HOST_ENV     := MACOSX_DEPLOYMENT_TARGET=14.0
  HOST_TARGET  := -target $(HOST_ARCH)-apple-macosx14.0
  HOST_LIBS    :=
  HOST_PTHREAD := -pthread
  EXE_EXT      :=
  AR           ?= ar
  PYTHON       ?= python3
else
  HOST_OS      := linux
  HOST_ARCH    := $(if $(filter aarch64 arm64,$(UNAME_M)),arm64,x86_64)
  HOST_ENV     :=
  HOST_TARGET  :=
  HOST_LIBS    := -lm
  HOST_PTHREAD := -pthread
  EXE_EXT      :=
  AR           ?= ar
  PYTHON       ?= python3
endif

CFLAGS ?= $(HOST_TARGET) -O2 -Wall -Wextra -Iruntime/include
STAGE0_OPT ?= -O2
STAGE1_OPT ?= -O2

ifeq ($(origin STAGE0),undefined)
  STAGE0     := $(BUILD_DIR)/sidra0$(EXE_EXT)
  STAGE0_DEP := $(BUILD_DIR)/sidra0$(EXE_EXT)
else
  STAGE0_DEP :=
endif

.PHONY: all runtime runtime-ios runtime-ios-sim stdlib-bundle check-docs stage0 stage1 stage2 stage3 bootstrap update-bootstrap dist install test test-sanitizers verify-core clean

all: stage2

$(BUILD_DIR):
	@mkdir -p $(BUILD_DIR)

runtime: $(RUNTIME_LIB)

$(BUILD_DIR)/sdr_sys.o: runtime/sdr_sys.c runtime/sdr_sys_win32.inc runtime/include/*.h | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(CFLAGS) -c runtime/sdr_sys.c -o $(BUILD_DIR)/sdr_sys.o

$(BUILD_DIR)/gc_bitmap.o: runtime/runtime/gc_bitmap.c runtime/include/*.h | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(CFLAGS) -c runtime/runtime/gc_bitmap.c -o $(BUILD_DIR)/gc_bitmap.o

$(BUILD_DIR)/stage0_base.ll: $(BOOTSTRAP_BASE_SEED) | $(BUILD_DIR)
	xz -dc $(BOOTSTRAP_BASE_SEED) > $(BUILD_DIR)/stage0_base.ll

$(BUILD_DIR)/stage0_base.o: $(BUILD_DIR)/stage0_base.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(STAGE0_OPT) -Wno-override-module -x ir -c $(BUILD_DIR)/stage0_base.ll -o $(BUILD_DIR)/stage0_base.o

$(BUILD_DIR)/stage0_conc.ll: $(BOOTSTRAP_CONC_SEED) | $(BUILD_DIR)
	xz -dc $(BOOTSTRAP_CONC_SEED) > $(BUILD_DIR)/stage0_conc.ll

$(BUILD_DIR)/stage0_conc.o: $(BUILD_DIR)/stage0_conc.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(STAGE0_OPT) -Wno-override-module -x ir -c $(BUILD_DIR)/stage0_conc.ll -o $(BUILD_DIR)/stage0_conc.o

$(BUILD_DIR)/stage0_gc_aux.ll: $(BOOTSTRAP_GC_AUX_SEED) | $(BUILD_DIR)
	xz -dc $(BOOTSTRAP_GC_AUX_SEED) > $(BUILD_DIR)/stage0_gc_aux.ll

$(BUILD_DIR)/stage0_gc_aux.o: $(BUILD_DIR)/stage0_gc_aux.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(STAGE0_OPT) -Wno-override-module -x ir -c $(BUILD_DIR)/stage0_gc_aux.ll -o $(BUILD_DIR)/stage0_gc_aux.o

$(BUILD_DIR)/stage0_gc.ll: $(BOOTSTRAP_GC_SEED) | $(BUILD_DIR)
	xz -dc $(BOOTSTRAP_GC_SEED) > $(BUILD_DIR)/stage0_gc.ll

$(BUILD_DIR)/stage0_gc.o: $(BUILD_DIR)/stage0_gc.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(STAGE0_OPT) -Wno-override-module -x ir -c $(BUILD_DIR)/stage0_gc.ll -o $(BUILD_DIR)/stage0_gc.o

$(RUNTIME_STAGE0_LIB): $(BUILD_DIR)/stage0_base.o $(BUILD_DIR)/stage0_conc.o $(BUILD_DIR)/stage0_gc_aux.o $(BUILD_DIR)/stage0_gc.o $(BUILD_DIR)/sdr_sys.o $(BUILD_DIR)/gc_bitmap.o | $(BUILD_DIR)
	rm -f $(RUNTIME_STAGE0_LIB)
	$(AR) rcs $(RUNTIME_STAGE0_LIB) $(BUILD_DIR)/stage0_base.o $(BUILD_DIR)/stage0_conc.o $(BUILD_DIR)/stage0_gc_aux.o $(BUILD_DIR)/stage0_gc.o $(BUILD_DIR)/sdr_sys.o $(BUILD_DIR)/gc_bitmap.o

$(BUILD_DIR)/base.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) runtime/base.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra1$(EXE_EXT) --freestanding -e runtime/base.sdr -o $(BUILD_DIR)/base.ll

$(BUILD_DIR)/base.o: $(BUILD_DIR)/base.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/base.ll -o $(BUILD_DIR)/base.o

$(BUILD_DIR)/conc.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) runtime/conc.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra1$(EXE_EXT) --freestanding -e runtime/conc.sdr -o $(BUILD_DIR)/conc.ll

$(BUILD_DIR)/conc.o: $(BUILD_DIR)/conc.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/conc.ll -o $(BUILD_DIR)/conc.o

$(BUILD_DIR)/gc_aux.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) runtime/gc_aux.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra1$(EXE_EXT) --freestanding -e runtime/gc_aux.sdr -o $(BUILD_DIR)/gc_aux.ll

$(BUILD_DIR)/gc_aux.o: $(BUILD_DIR)/gc_aux.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/gc_aux.ll -o $(BUILD_DIR)/gc_aux.o

$(BUILD_DIR)/gc.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) runtime/gc.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra1$(EXE_EXT) --freestanding -e runtime/gc.sdr -o $(BUILD_DIR)/gc.ll

$(BUILD_DIR)/gc.o: $(BUILD_DIR)/gc.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/gc.ll -o $(BUILD_DIR)/gc.o

$(RUNTIME_LIB): $(BUILD_DIR)/base.o $(BUILD_DIR)/conc.o $(BUILD_DIR)/gc_aux.o $(BUILD_DIR)/gc.o $(BUILD_DIR)/sdr_sys.o $(BUILD_DIR)/gc_bitmap.o | $(BUILD_DIR)
	rm -f $(RUNTIME_LIB)
	$(AR) rcs $(RUNTIME_LIB) $(BUILD_DIR)/base.o $(BUILD_DIR)/conc.o $(BUILD_DIR)/gc_aux.o $(BUILD_DIR)/gc.o $(BUILD_DIR)/sdr_sys.o $(BUILD_DIR)/gc_bitmap.o

runtime-ios: $(RUNTIME_IOS_LIB)

$(RUNTIME_IOS_LIB): $(BUILD_DIR)/base.ll $(BUILD_DIR)/conc.ll $(BUILD_DIR)/gc_aux.ll $(BUILD_DIR)/gc.ll runtime/sdr_sys.c runtime/runtime/gc_bitmap.c runtime/include/*.h | $(BUILD_DIR)
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/base.ll -o $(BUILD_DIR)/ios_base.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/conc.ll -o $(BUILD_DIR)/ios_conc.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/gc_aux.ll -o $(BUILD_DIR)/ios_gc_aux.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/gc.ll -o $(BUILD_DIR)/ios_gc.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 $(IOS_CFLAGS) -c runtime/sdr_sys.c -o $(BUILD_DIR)/ios_sdr_sys.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphoneos clang -target arm64-apple-ios16.0 $(IOS_CFLAGS) -c runtime/runtime/gc_bitmap.c -o $(BUILD_DIR)/ios_gc_bitmap.o
	rm -f $(RUNTIME_IOS_LIB)
	ar rcs $(RUNTIME_IOS_LIB) $(BUILD_DIR)/ios_base.o $(BUILD_DIR)/ios_conc.o $(BUILD_DIR)/ios_gc_aux.o $(BUILD_DIR)/ios_gc.o $(BUILD_DIR)/ios_sdr_sys.o $(BUILD_DIR)/ios_gc_bitmap.o

runtime-ios-sim: $(RUNTIME_IOS_SIM_LIB)

$(RUNTIME_IOS_SIM_LIB): $(BUILD_DIR)/base.ll $(BUILD_DIR)/conc.ll $(BUILD_DIR)/gc_aux.ll $(BUILD_DIR)/gc.ll runtime/sdr_sys.c runtime/runtime/gc_bitmap.c runtime/include/*.h | $(BUILD_DIR)
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/base.ll -o $(BUILD_DIR)/iossim_base.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/conc.ll -o $(BUILD_DIR)/iossim_conc.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/gc_aux.ll -o $(BUILD_DIR)/iossim_gc_aux.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator -O2 -Wno-override-module -x ir -c $(BUILD_DIR)/gc.ll -o $(BUILD_DIR)/iossim_gc.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator $(IOS_CFLAGS) -c runtime/sdr_sys.c -o $(BUILD_DIR)/iossim_sdr_sys.o
	DEVELOPER_DIR=$(XCODE_DEV) IPHONEOS_DEPLOYMENT_TARGET=16.0 xcrun --sdk iphonesimulator clang -target arm64-apple-ios16.0-simulator $(IOS_CFLAGS) -c runtime/runtime/gc_bitmap.c -o $(BUILD_DIR)/iossim_gc_bitmap.o
	rm -f $(RUNTIME_IOS_SIM_LIB)
	ar rcs $(RUNTIME_IOS_SIM_LIB) $(BUILD_DIR)/iossim_base.o $(BUILD_DIR)/iossim_conc.o $(BUILD_DIR)/iossim_gc_aux.o $(BUILD_DIR)/iossim_gc.o $(BUILD_DIR)/iossim_sdr_sys.o $(BUILD_DIR)/iossim_gc_bitmap.o

stdlib-bundle:
	$(PYTHON) scripts/gen_stdlib.py

check-docs:
	$(PYTHON) scripts/check_agent_docs.py

stage0: $(BUILD_DIR)/sidra0$(EXE_EXT)

$(BUILD_DIR)/stage0.ll: $(BOOTSTRAP_SEED) | $(BUILD_DIR)
	xz -dc $(BOOTSTRAP_SEED) > $(BUILD_DIR)/stage0.ll

$(BUILD_DIR)/stage0.o: $(BUILD_DIR)/stage0.ll | $(BUILD_DIR)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(STAGE0_OPT) -Wno-override-module -x ir -c $(BUILD_DIR)/stage0.ll -o $(BUILD_DIR)/stage0.o

$(BUILD_DIR)/sidra0$(EXE_EXT): $(BUILD_DIR)/stage0.o $(RUNTIME_STAGE0_LIB)
	$(HOST_ENV) $(CC) $(HOST_TARGET) $(STAGE0_OPT) $(HOST_PTHREAD) $(BUILD_DIR)/stage0.o $(RUNTIME_STAGE0_LIB) $(HOST_LIBS) -o $(BUILD_DIR)/sidra0$(EXE_EXT)

stage1: $(BUILD_DIR)/sidra1$(EXE_EXT)

$(BUILD_DIR)/stage1.ll: $(STAGE0_DEP) $(wildcard src/*.sdr src/*/*.sdr src/*/*/*.sdr) sidra.toml sidra.lock | $(BUILD_DIR)
	$(STAGE0) build -e -o $(BUILD_DIR)/stage1.ll

$(BUILD_DIR)/sidra1$(EXE_EXT): $(STAGE0_DEP) $(RUNTIME_STAGE0_LIB) $(wildcard src/*.sdr src/*/*.sdr src/*/*/*.sdr) sidra.toml sidra.lock | $(BUILD_DIR)
	$(HOST_ENV) CC="$(CC)" $(STAGE0) build --runtime $(RUNTIME_STAGE0_LIB) $(STAGE1_OPT) -o $(BUILD_DIR)/sidra1$(EXE_EXT)

stage2: $(BUILD_DIR)/sidra2$(EXE_EXT)

$(BUILD_DIR)/stage2.ll: $(BUILD_DIR)/sidra1$(EXE_EXT) $(wildcard src/*.sdr src/*/*.sdr src/*/*/*.sdr) sidra.toml sidra.lock
	$(BUILD_DIR)/sidra1$(EXE_EXT) build -e -o $(BUILD_DIR)/stage2.ll

$(BUILD_DIR)/sidra2$(EXE_EXT): $(BUILD_DIR)/sidra1$(EXE_EXT) $(RUNTIME_LIB) $(wildcard src/*.sdr src/*/*.sdr src/*/*/*.sdr) sidra.toml sidra.lock
	$(HOST_ENV) CC="$(CC)" $(BUILD_DIR)/sidra1$(EXE_EXT) build --runtime $(RUNTIME_LIB) -O2 -o $(BUILD_DIR)/sidra2$(EXE_EXT)

stage3: $(BUILD_DIR)/sidra3$(EXE_EXT)

$(BUILD_DIR)/stage3.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) $(wildcard src/*.sdr src/*/*.sdr src/*/*/*.sdr) sidra.toml sidra.lock
	$(BUILD_DIR)/sidra2$(EXE_EXT) build -e -o $(BUILD_DIR)/stage3.ll

$(BUILD_DIR)/sidra3$(EXE_EXT): $(BUILD_DIR)/stage3.ll $(RUNTIME_LIB)
	$(HOST_ENV) $(CC) $(HOST_TARGET) -O2 -Wno-override-module $(HOST_PTHREAD) -x ir $(BUILD_DIR)/stage3.ll -x none $(RUNTIME_LIB) $(HOST_LIBS) -o $(BUILD_DIR)/sidra3$(EXE_EXT)

$(BUILD_DIR)/base_stage2.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) runtime/base.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra2$(EXE_EXT) --freestanding -e runtime/base.sdr -o $(BUILD_DIR)/base_stage2.ll

$(BUILD_DIR)/conc_stage2.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) runtime/conc.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra2$(EXE_EXT) --freestanding -e runtime/conc.sdr -o $(BUILD_DIR)/conc_stage2.ll

$(BUILD_DIR)/gc_aux_stage2.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) runtime/gc_aux.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra2$(EXE_EXT) --freestanding -e runtime/gc_aux.sdr -o $(BUILD_DIR)/gc_aux_stage2.ll

$(BUILD_DIR)/gc_stage2.ll: $(BUILD_DIR)/sidra2$(EXE_EXT) runtime/gc.sdr | $(BUILD_DIR)
	$(BUILD_DIR)/sidra2$(EXE_EXT) --freestanding -e runtime/gc.sdr -o $(BUILD_DIR)/gc_stage2.ll

bootstrap: $(BUILD_DIR)/stage2.ll $(BUILD_DIR)/stage3.ll $(BUILD_DIR)/base.ll $(BUILD_DIR)/base_stage2.ll $(BUILD_DIR)/conc.ll $(BUILD_DIR)/conc_stage2.ll $(BUILD_DIR)/gc_aux.ll $(BUILD_DIR)/gc_aux_stage2.ll $(BUILD_DIR)/gc.ll $(BUILD_DIR)/gc_stage2.ll $(BUILD_DIR)/sidra2$(EXE_EXT)
	diff -u $(BUILD_DIR)/stage2.ll $(BUILD_DIR)/stage3.ll
	diff -u $(BUILD_DIR)/base.ll $(BUILD_DIR)/base_stage2.ll
	diff -u $(BUILD_DIR)/conc.ll $(BUILD_DIR)/conc_stage2.ll
	diff -u $(BUILD_DIR)/gc_aux.ll $(BUILD_DIR)/gc_aux_stage2.ll
	diff -u $(BUILD_DIR)/gc.ll $(BUILD_DIR)/gc_stage2.ll
	cp $(BUILD_DIR)/sidra2$(EXE_EXT) $(BUILD_DIR)/sidra3$(EXE_EXT)
	@echo "Fixed-point verified: stage2.ll == stage3.ll, base.ll == base_stage2.ll, conc.ll == conc_stage2.ll, gc_aux.ll == gc_aux_stage2.ll, and gc.ll == gc_stage2.ll."

update-bootstrap: bootstrap
	@mkdir -p bootstrap
	xz -9 -e -c $(BUILD_DIR)/stage3.ll > $(BOOTSTRAP_SEED)
	xz -9 -e -c $(BUILD_DIR)/base_stage2.ll > $(BOOTSTRAP_BASE_SEED)
	xz -9 -e -c $(BUILD_DIR)/conc_stage2.ll > $(BOOTSTRAP_CONC_SEED)
	xz -9 -e -c $(BUILD_DIR)/gc_aux_stage2.ll > $(BOOTSTRAP_GC_AUX_SEED)
	xz -9 -e -c $(BUILD_DIR)/gc_stage2.ll > $(BOOTSTRAP_GC_SEED)
	@echo "Updated portable bootstrap seeds $(BOOTSTRAP_SEED), $(BOOTSTRAP_BASE_SEED), $(BOOTSTRAP_CONC_SEED), $(BOOTSTRAP_GC_AUX_SEED), and $(BOOTSTRAP_GC_SEED)"

dist: $(BUILD_DIR)/sidra2$(EXE_EXT) $(RUNTIME_LIB)
	VERSION="$(VERSION)" DIST_DIR="$(DIST_DIR)" BUILD_DIR="$(BUILD_DIR)" CC="$(CC)" SIDRA_BIN="$(BUILD_DIR)/sidra2$(EXE_EXT)" sh scripts/package_release.sh

install: $(BUILD_DIR)/sidra3$(EXE_EXT) $(RUNTIME_LIB)
	@mkdir -p "$(PREFIX)/bin" "$(PREFIX)/lib"
	cp $(BUILD_DIR)/sidra3$(EXE_EXT) "$(PREFIX)/bin/sidra$(EXE_EXT)"
	cp $(RUNTIME_LIB) "$(PREFIX)/lib/libsidra_runtime.a"
	@if [ -f "tools/sidra_lldb.py" ]; then cp "tools/sidra_lldb.py" "$(PREFIX)/lib/sidra_lldb.py"; fi
	@if [ -f "$(RUNTIME_IOS_LIB)" ]; then cp "$(RUNTIME_IOS_LIB)" "$(PREFIX)/lib/libsidra_runtime_ios.a"; fi
	@if [ -f "$(RUNTIME_IOS_SIM_LIB)" ]; then cp "$(RUNTIME_IOS_SIM_LIB)" "$(PREFIX)/lib/libsidra_runtime_ios_sim.a"; fi
	@if [ -d "$(HOME)/.local/bin" ]; then ln -sf "$(PREFIX)/bin/sidra$(EXE_EXT)" "$(HOME)/.local/bin/sidra$(EXE_EXT)"; fi
	@echo "Installed sidra toolchain to $(PREFIX)/bin/sidra$(EXE_EXT)"

test: check-docs $(BUILD_DIR)/sidra2$(EXE_EXT)
	CC="$(CC)" SIDRA_BIN=$(BUILD_DIR)/sidra2$(EXE_EXT) SIDRA_RUNTIME=$(RUNTIME_LIB) sh tests/run_tests.sh

test-sanitizers: $(BUILD_DIR)/sidra2$(EXE_EXT)
	CC="$(CC)" SIDRA_BIN=$(BUILD_DIR)/sidra2$(EXE_EXT) sh tests/run_sanitizers.sh

verify-core: $(BUILD_DIR)/sidra2$(EXE_EXT)
	cd formal && lake build sidra-check
	CC="$(CC)" SIDRA_BIN=$(BUILD_DIR)/sidra2$(EXE_EXT) SIDRA_RUNTIME=$(RUNTIME_LIB) sh formal/tests/verify_core.sh

clean:
	rm -rf $(BUILD_DIR) $(DIST_DIR)
