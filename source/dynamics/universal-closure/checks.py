"""Direct tests of distinguishability on finite state spaces.

Starting from each pair of rows, enumerate the pairs reachable under the
same input word. A differing reading or target at any reachable pair
separates the two rows. Small tables allow direct enumeration.
"""
from collections import namedtuple
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")


Table = namedtuple("Table", "readings targets transitions candidates permitted",
                   defaults=(None,))


def values(column):
    """Use the actual values, with tuples for vector-valued observations."""
    return [tuple(x) if isinstance(x, list) else x for x in column]


def counts(table, extra=()):
    visible = list(zip(table.readings, *(table.candidates[key] for key in extra)))
    observations = list(zip(visible, *table.targets.values()))
    moves = list(table.transitions.values())

    def same(i, j):
        pending = [(i, j)]
        visited = set()
        while pending:
            x, y = pending.pop()
            if (x, y) in visited:
                continue
            if observations[x] != observations[y]:
                return False
            visited.add((x, y))
            pending.extend((move[x], move[y]) for move in moves)
        return True

    representatives = []
    for i in range(len(visible)):
        if not any(same(i, j) for j in representatives):
            representatives.append(i)
    return len(set(visible)), len(representatives)


def compare(name, table, expected, chosen=None, legal=None):
    n = len(table.readings)
    assert n and table.targets, name
    for series in (table.targets, table.transitions, table.candidates):
        assert all(len(col) == n for col in series.values()), name
    assert all(0 <= j < n for move in table.transitions.values() for j in move), name
    before, after = counts(table)
    assert [before, after] == expected, name

    # Check every smaller subset, including all ties at the first viable size.
    minimum = []
    if before != after:
        for size in range(1, len(table.candidates) + 1):
            for subset in combinations(table.candidates, size):
                a, b = counts(table, subset)
                if a == b:
                    minimum.append(set(subset))
            if minimum:
                break
    if chosen:
        assert len(set(chosen)) == len(chosen) and set(chosen) in minimum, name
    else:
        assert not minimum, name

    permitted = None
    if table.permitted is not None:
        assert len(table.permitted) == n, name
        permitted = all(j in table.permitted[i] for move in table.transitions.values()
                      for i, j in enumerate(move))
    assert permitted == legal, name
    return dict(distinct_readings=before, distinct_behaviours=after,
                identifiable=before == after, additional_observations=chosen,
                transitions_permitted=permitted)


def run():
    report = {}
    # Enumerate every transition table, output table and initial pointer.
    states = list(product(range(2), repeat=5))
    move = [states.index((a,b,c,d,(a,b)[s])) for a,b,c,d,s in states]
    out = [(c,d)[s] for a,b,c,d,s in states]
    nxt = [out[j] for j in move]
    later = [nxt[j] for j in move]
    triples = list(zip(out, nxt, later))
    assert set(triples) == {(0,0,0),(1,1,1),(0,1,1),(1,0,0),(0,1,0),(1,0,1)}
    base = Table(readings=out, targets={"port":out}, transitions={"step":move},
                candidates={"second":nxt, "third":later})
    report["one"] = compare("one", base, [2,6], ["second","third"])
    two = base._replace(readings=values(list(zip(out,nxt))))
    report["two"] = compare("two", two, [4,6], ["third"])
    three = base._replace(readings=values(triples))
    report["three"] = compare("three", three, [6,6])
    # Compile the 32 interpreter states into a single 32-position table.
    # Projection to future behavior makes a smaller, six-position interpreter.
    codes = sorted(set(triples))
    reduced = [codes.index((b,c,b)) for a,b,c in codes]
    assert all(codes[reduced[codes.index(t)]] == triples[move[i]] for i,t in enumerate(triples))
    for title, table, reading in (("self32",move,out), ("quotient6",reduced,[t[0] for t in codes])):
        case = base._replace(readings=list(range(len(table))), targets={"port":reading},
                    transitions={"step":table}, candidates={})
        report[title] = compare(title, case, [len(table)]*2)
    # One extra parity bit records all steps, even when the pointer stays fixed.
    pairs = list(product(range(32),range(2)))
    parity = [b for _,b in pairs]
    lifts = [2*move[j]+1-b for j,b in pairs]
    phases = [[k for k,c in enumerate(parity) if c != b] for b in parity]
    lifted = Table(readings=values([triples[j] for j,_ in pairs]),
                  targets={"port":[out[j] for j,_ in pairs]}, transitions={"step":lifts},
                  candidates={"parity":parity}, permitted=phases)
    report["lift"] = compare("lift", lifted, [6,6], legal=True)
    visible = lifted._replace(targets={**lifted.targets,"memory":parity})
    report["read_bit"] = compare("read_bit", visible, [6,12], ["parity"], True)
    frozen = lifted._replace(transitions={"step":[2*move[j]+b for j,b in pairs]})
    report["frozen"] = compare("frozen", frozen, [6,6], legal=False)
    # Same private wires (b, b xor e), two different receivers.
    bits = list(product(range(2), repeat=2))
    link = Table(readings=[d for b,d in bits], targets={"screen":[d for b,d in bits]},
                candidates={"private":[b for b,d in bits]},
                transitions={str(e):[2*b+(b^(b^e)) for b,d in bits] for e in range(2)})
    report["xor"] = compare("xor", link, [2,2])
    first = link._replace(transitions={str(e):[2*b+b for b,d in bits] for e in range(2)})
    report["first"] = compare("first", first, [2,4], ["private"])
    # The same swap is forbidden for two isolated stores but legal jointly.
    swap = Table(readings=list(range(4)), targets={"left":[b for b,d in bits]},
                candidates={}, transitions={"swap":[2*d+b for b,d in bits]},
                permitted=[[i] for i in range(4)])
    report["isolated"] = compare("isolated",swap,[4,4],legal=False)
    both = [[k for k,(u,v) in enumerate(bits) if b+d == u+v] for b,d in bits]
    report["exchange"] = compare("exchange",swap._replace(permitted=both),[4,4],legal=True)
    # Equal step graphs and outputs, distinct interpretation of the command.
    model = Table(readings=[s for _,s in bits], targets={"port":[s for _,s in bits]},
                 transitions={str(i):[2*f+(i^(f*s)) for f,s in bits] for i in range(2)},
                 candidates={"program":[f for f,s in bits]})
    report["same_graph"] = compare("same_graph",model,[2,4],["program"])
    return report


if __name__ == "__main__":
    result = run()
    archived = json.loads(Path(__file__).with_name("cases.json").read_text(encoding="utf-8"))
    assert json.loads(json.dumps(result)) == archived
    print(json.dumps(result, ensure_ascii=False, indent=2))
