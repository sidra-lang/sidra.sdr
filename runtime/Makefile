# Makefile for Sidra runtime library

ifeq ($(origin CC), default)
CC := clang
endif
CFLAGS = -c -O2 -Wall
IR_CFLAGS = -c -O2 -Wno-override-module -x ir
DEBUG_FLAGS = -D__DEBUG
SIDRA ?= ../build/sidra2
BASE_SEED ?= ../bootstrap/stage0_base.ll.xz
BASE_DEP := $(if $(wildcard $(SIDRA)),$(SIDRA),$(BASE_SEED))

# Source files
SRCS = base.sdr runtime/gc_bitmap.c
OBJS = base.o gc_bitmap.o

# Output directory (project root)
OUT_DIR = ../..

.PHONY: all clean debug

all: $(OUT_DIR)/runtime.o

# Emit base.ll from pure Sidra base.sdr (fallback to bootstrap seed if sidra2 is absent)
base.ll: base.sdr $(BASE_DEP)
	@if [ -x "$(SIDRA)" ]; then \
		"$(SIDRA)" --freestanding -e base.sdr -o $@; \
	else \
		xz -dc "$(BASE_SEED)" > $@; \
	fi

# Compile base.ll
base.o: base.ll
	$(CC) $(IR_CFLAGS) -o $@ base.ll

# Compile gc_bitmap.c
gc_bitmap.o: runtime/gc_bitmap.c include/gc_bitmap.h include/gc.h include/sdrvalue.h
	$(CC) $(CFLAGS) -o $@ runtime/gc_bitmap.c

# Combine into single runtime object using partial linking
$(OUT_DIR)/runtime.o: base.o gc_bitmap.o
	ld -r -o $@ base.o gc_bitmap.o

# Debug build with tracing output
debug: CFLAGS += $(DEBUG_FLAGS)
debug: clean all

clean:
	rm -f base.ll $(OBJS) $(OUT_DIR)/runtime.o
