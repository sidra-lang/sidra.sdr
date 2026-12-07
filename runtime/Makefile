# Makefile for Sidra runtime library

ifeq ($(origin CC), default)
CC := clang
endif
CFLAGS = -c -O2 -Wall
IR_CFLAGS = -c -O2 -Wno-override-module -x ir
DEBUG_FLAGS = -D__DEBUG
SIDRA ?= ../build/sidra2
RUNTIME_SEED ?= ../bootstrap/stage0_runtime.ll.xz
RUNTIME_DEP := $(if $(wildcard $(SIDRA)),$(SIDRA),$(RUNTIME_SEED))
RUNTIME_SRCS := $(wildcard src/*.sdr)

# Source files
SRCS = $(RUNTIME_SRCS) sdr_sys.c
OBJS = runtime_sdr.o sdr_sys.o

# Output directory (project root)
OUT_DIR = ../..

.PHONY: all clean debug

all: $(OUT_DIR)/runtime.o

# Emit freestanding IR from the unified pure Sidra runtime package (fallback to bootstrap seed if sidra2 is absent)
runtime_sdr.ll: $(RUNTIME_SRCS) $(RUNTIME_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding --no-project --src-root src -e src/runtime.sdr -o $@; \
	else \
		xz -dc "$(RUNTIME_SEED)" > $@; \
	fi

%.o: %.ll
	$(CC) $(IR_CFLAGS) -o $@ $<

sdr_sys.o: sdr_sys.c sdr_sys_win32.inc include/gc_bitmap.h include/gc.h include/sdrvalue.h include/sdr_os_thread.h
	$(CC) $(CFLAGS) -Iinclude -o $@ sdr_sys.c

# Combine into single runtime object using partial linking
$(OUT_DIR)/runtime.o: $(OBJS)
	ld -r -o $@ $(OBJS)

# Debug build with tracing output
debug: CFLAGS += $(DEBUG_FLAGS)
debug: clean all

clean:
	rm -f runtime_sdr.ll $(OBJS) $(OUT_DIR)/runtime.o
