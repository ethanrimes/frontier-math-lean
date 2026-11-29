"""Necessary integer conditions for involutions of a 32-block packing on 27 points."""

from itertools import product


def local_counts(fixed, moved_pairs, replication):
    """Count block orbits through one fixed point by their number of fixed points."""
    choices = []
    for free, one, three in product(range(replication // 2 + 1), range(replication + 1), range(replication + 1)):
        five = replication - 2 * free - one - three
        if five < 0:
            continue
        covered_fixed = 2 * three + 4 * five
        covered_moved = 4 * free + 2 * one + three
        if covered_fixed > fixed - 1 or covered_moved > moved_pairs:
            continue
        leave_degree = fixed - 1 - covered_fixed + 2 * (moved_pairs - covered_moved)
        if leave_degree == 26 - 4 * replication:
            choices.append((free, one, three, five))
    return choices


def feasible_totals(fixed, replications):
    moved_pairs = (27 - fixed) // 2
    cross_pair_orbits = moved_pairs * (moved_pairs - 1)
    states = {(0, 0, 0, 0)}
    for replication in replications:
        options = local_counts(fixed, moved_pairs, replication)
        next_states = set()
        for state in states:
            for option in options:
                totals = tuple(a + b for a, b in zip(state, option))
                free, one, three_incidence, _ = totals
                if 2 * one + (three_incidence + 2) // 3 <= moved_pairs:
                    if 6 * free + 2 * one <= cross_pair_orbits:
                        next_states.add(totals)
        states = next_states

    feasible = []
    for free, one, three_incidence, five_incidence in sorted(states):
        if three_incidence % 3 or five_incidence % 5:
            continue
        three = three_incidence // 3
        five = five_incidence // 5
        invariant = one + three + five
        if invariant % 2:
            continue
        pure = (32 - invariant) // 2 - free
        if pure < 0:
            continue
        missing_fixed_mover = fixed * moved_pairs - (4 * free + 2 * one + 3 * three)
        # Every unused conjugate edge takes one of the mover's leave neighbors.
        moved_extra_deficit = 4 if sum(replications) == 6 * fixed else 0
        if missing_fixed_mover > moved_pairs + 2 * one + three + moved_extra_deficit:
            continue
        if 6 * free + 2 * one + 10 * pure <= cross_pair_orbits:
            feasible.append((free, one, three, five))
    return feasible


if __name__ == "__main__":
    for fixed in range(1, 27, 2):
        placements = [[4] + [6] * (fixed - 1), [6] * fixed]
        if fixed >= 3:
            placements.append([5, 5] + [6] * (fixed - 2))
        counts = [len(feasible_totals(fixed, replications)) for replications in placements]
        print(f"{fixed:2} fixed: {counts}")
        assert bool(max(counts)) == (fixed in {1, 3, 5, 7})
