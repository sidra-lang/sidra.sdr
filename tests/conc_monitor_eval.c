#include "gc.h"
#include "sdr_conc.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static uint64_t make_sched_word(uint64_t epoch, uint32_t state)
{
    return (epoch << 2) | (uint64_t)(state & 3u);
}

static void test_fragmented_short_wait_25ms_stall_rescue(void)
{
    sdr_conc_mon_slot_t slots[4];
    memset(slots, 0, sizeof(slots));
    uint64_t sw0 = make_sched_word(10u, GC_SCHED_STATE_RUNNING);
    slots[0].in_use = true;
    slots[0].active = true;
    slots[0].idle = false;
    slots[0].generation = 1u;
    slots[0].gc_sched_word = &sw0;

    int64_t last_pop_ns = 1000000000LL; /* t = 1000 ms */
    uint64_t pop_seq = 1u;
    uint64_t stall_rescues = 0u;
    sdr_conc_mon_eval_t eval;

    /* Alternate short 1ms blocks with advancing epoch every 2ms so confirmed_blocked stays 0. */
    for (int step = 0; step < 12; step++) {
        int64_t now_ns = last_pop_ns + (int64_t)(step * 2) * 1000000LL; /* 0..22 ms */
        uint64_t ep = 10u + (uint64_t)step;
        uint32_t st = (step % 2 == 0) ? GC_SCHED_STATE_BLOCKED : GC_SCHED_STATE_RUNNING;
        __atomic_store_n(&sw0, make_sched_word(ep, st), __ATOMIC_RELEASE);

        sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 1u, pop_seq, last_pop_ns, now_ns, &eval);
        assert(eval.confirmed_blocked == 0);
        assert(eval.any_block_activity_in_stall);
        assert(eval.to_spawn == 0);
        assert(!eval.stall_rescue);
    }

    /* At t = 24 ms: still below 25 ms stall threshold. */
    __atomic_store_n(&sw0, make_sched_word(23u, GC_SCHED_STATE_RUNNING), __ATOMIC_RELEASE);
    sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 1u, pop_seq, last_pop_ns,
                           last_pop_ns + 24000000LL, &eval);
    assert(eval.to_spawn == 0);
    assert(!eval.stall_rescue);

    /* At t = 25 ms: fragmented short-wait rescue triggers deterministically with confirmed_blocked == 0. */
    __atomic_store_n(&sw0, make_sched_word(24u, GC_SCHED_STATE_RUNNING), __ATOMIC_RELEASE);
    sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 1u, pop_seq, last_pop_ns,
                           last_pop_ns + 25000000LL, &eval);
    assert(eval.confirmed_blocked == 0);
    assert(eval.any_block_activity_in_stall);
    assert(eval.stall_rescue);
    assert(eval.to_spawn == 1);
    if (eval.stall_rescue) {
        last_pop_ns = last_pop_ns + 25000000LL;
        stall_rescues++;
    }
    assert(stall_rescues == 1u);

    /* Immediately after resetting last_pop_ns, rescue does not fire again until another 25 ms elapses. */
    sdr_conc_mon_eval_step(slots, 4, 1, 2, 0, 0, 1u, pop_seq, last_pop_ns,
                           last_pop_ns + 10000000LL, &eval);
    assert(eval.to_spawn == 0);
    assert(!eval.stall_rescue);
}

static void test_pure_cpu_and_stw_parked_never_expand(void)
{
    sdr_conc_mon_slot_t slots[4];
    memset(slots, 0, sizeof(slots));
    uint64_t sw0 = make_sched_word(5u, GC_SCHED_STATE_RUNNING);
    slots[0].in_use = true;
    slots[0].active = true;
    slots[0].generation = 1u;
    slots[0].gc_sched_word = &sw0;

    int64_t last_pop_ns = 1000000000LL;
    sdr_conc_mon_eval_t eval;

    /* Pure CPU bound for 100ms: constant epoch, RUNNING -> never triggers grace or 25ms stall rescue. */
    for (int ms = 0; ms <= 100; ms += 5) {
        sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 4u, 1u, last_pop_ns,
                               last_pop_ns + (int64_t)ms * 1000000LL, &eval);
        assert(eval.to_spawn == 0);
        assert(!eval.stall_rescue);
        assert(!eval.any_block_activity_in_stall);
    }

    /* STW PARKED -> RUNNING with unchanged epoch (gc_set_thread_state only bumps epoch on THR_BLOCKED). */
    __atomic_store_n(&sw0, make_sched_word(5u, GC_SCHED_STATE_PARKED), __ATOMIC_RELEASE);
    sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 4u, 1u, last_pop_ns,
                           last_pop_ns + 105000000LL, &eval);
    assert(eval.to_spawn == 0);
    assert(!eval.stall_rescue);
    assert(!eval.any_block_activity_in_stall);

    __atomic_store_n(&sw0, make_sched_word(5u, GC_SCHED_STATE_RUNNING), __ATOMIC_RELEASE);
    sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 4u, 1u, last_pop_ns,
                           last_pop_ns + 150000000LL, &eval);
    assert(eval.to_spawn == 0);
    assert(!eval.stall_rescue);
    assert(!eval.any_block_activity_in_stall);
}

static void test_sustained_block_grace_and_generation_reset(void)
{
    sdr_conc_mon_slot_t slots[4];
    memset(slots, 0, sizeof(slots));
    uint64_t sw0 = make_sched_word(42u, GC_SCHED_STATE_BLOCKED);
    slots[0].in_use = true;
    slots[0].active = true;
    slots[0].generation = 1u;
    slots[0].gc_sched_word = &sw0;

    int64_t t0 = 2000000000LL;
    sdr_conc_mon_eval_t eval;

    /* First sample starts grace timer (unconfirmed). */
    sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 2u, 1u, t0, t0, &eval);
    assert(eval.confirmed_blocked == 0);
    assert(eval.unconfirmed_blocked == 1);
    assert(eval.to_spawn == 0);
    assert(!eval.stall_rescue);

    /* Same word after 2ms confirms sustained block via normal grace path (NOT stall_rescue). */
    sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 2u, 1u, t0, t0 + 2000000LL, &eval);
    assert(eval.confirmed_blocked == 1);
    assert(eval.to_spawn == 1);
    assert(!eval.stall_rescue);

    /* Slot generation bump resets stale blocked sample even if sw0 happens to match. */
    slots[0].generation = 2u;
    sdr_conc_mon_eval_step(slots, 4, 1, 1, 0, 0, 2u, 1u, t0, t0 + 5000000LL, &eval);
    assert(eval.confirmed_blocked == 0);
    assert(eval.unconfirmed_blocked == 1);
    assert(eval.to_spawn == 0);
}

int main(void)
{
    test_fragmented_short_wait_25ms_stall_rescue();
    test_pure_cpu_and_stw_parked_never_expand();
    test_sustained_block_grace_and_generation_reset();
    puts("CONC_MONITOR_EVAL_OK");
    return 0;
}
