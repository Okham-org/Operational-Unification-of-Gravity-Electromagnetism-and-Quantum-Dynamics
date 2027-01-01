"""Online revision from events only, with an independent exhaustive check.

The maintained sets contain endpoint pairs, not transition frequencies.
Only the independent test enumerates predicates and recomputes paths.
"""
from itertools import product


def extend(paths, a, b):
    # Theorem one_update. Paths already contain the diagonal.
    left = {x for x, y in paths if y == a}
    right = {y for x, y in paths if x == b}
    return paths | set(product(left, right))


class Memory:
    def __init__(self, states):
        self.paths = {(x, x) for x in states}
        self.connected = self.paths.copy()

    def observe(self, a, b):
        if (a, a) not in self.paths or (b, b) not in self.paths:
            raise ValueError("state outside the selected interface")
        revise_constants = (a, b) not in self.connected
        revise_implications = (a, b) not in self.paths
        self.paths = extend(self.paths, a, b)
        self.connected = extend(extend(self.connected, a, b), b, a)
        return revise_constants, revise_implications


def closure(states, edges):
    reached = {(x, x) for x in states} | edges
    while True:
        grown = reached | {(s, t) for s, m in reached for k, t in edges if k == m}
        if grown == reached:
            return reached
        reached = grown


def laws(edges, predicates):
    same = {p for p in predicates if all(p[x] == p[y] for x, y in edges)}
    persists = {p for p in predicates if all(p[x] <= p[y] for x, y in edges)}
    return same, persists


def exhaust():
    states = range(3)
    pairs = list(product(states, repeat=2))
    predicates = list(product((0, 1), repeat=3))
    count, types = 0, {}
    for mask in range(1 << len(pairs)):
        edges = {p for i, p in enumerate(pairs) if mask & (1 << i)}
        before = laws(edges, predicates)
        for a, b in pairs:
            learner = Memory(states)
            for x, y in sorted(edges):
                learner.observe(x, y)
            flags = learner.observe(a, b)
            updated = edges | {(a, b)}
            assert learner.paths == closure(states, updated)
            reverse = {(v, u) for u, v in updated}
            assert learner.connected == closure(states, updated | reverse)
            after = laws(updated, predicates)
            assert all(t <= s for s, t in zip(before, after))
            assert flags == tuple(t < s for s, t in zip(before, after))
            types[flags] = types.get(flags, 0) + 1
            count += 1
    assert (True, False) not in types
    print(count, "single-edge checks on all 512 three-state relations")
    print("Revisions (conserved, persistent):", types)


def arm():
    from fractions import Fraction as Q
    # Phases in units of pi. Equality of records at these phases follows
    # from ArmEcho.two_cycle, distinctness from the same theorem.
    x, y = Q(1, 6), Q(5, 6)
    model = Memory((x, y))
    phase = x
    for n in range(20):
        successor = (2*phase + Q(1, 2)) % 2
        assert successor == (y if n % 2 == 0 else x)
        assert model.observe(phase, successor) == (n == 0, n < 2)
        phase = successor
    print("Arm return: both families revised, then only persistence, then stable")


def example():
    model = Memory("ABC")
    changes = [model.observe(*edge) for edge in ("AB", "BC", "AC", "CA")]
    assert changes == [(True, True), (True, True), (False, False), (False, True)]
    assert len(model.paths) == 9
    print("AB, BC, AC, CA:", changes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    arm()
    example()
    exhaust()
