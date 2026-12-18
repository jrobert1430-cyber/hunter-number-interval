"""Regenerate F2Small.lean's antichain and test the threshold at small sizes.

No code or masks are imported from the sibling or Lean. We generate edges by
interval intersection. Each frontier is a family of possible-position sets
reachable in at most t shots, retaining only inclusion-minimal sets. Deleting
dominated sets preserves existence of a win because each fixed word is
monotone in its input. At least two surviving vertices means it suffices to
shoot two of them; smaller shots can only enlarge the following set.
"""

from itertools import accumulate, combinations
from pathlib import Path
import re


def graph(a, b):
    left = list(accumulate([1, 3] + [3] * a + [2] * 3 + [3] * b + [3, 1], initial=0))
    return [frozenset(j for j, y in enumerate(left) if 0 < abs(x - y) <= 4) for x in left]


def search(neighbors):
    frontier = {frozenset(range(len(neighbors)))}
    rounds = 0
    while True:
        candidates = set(frontier)
        for current in frontier:
            if len(current) <= 2:
                return rounds + 1, set()
            for shot in combinations(current, 2):
                candidates.add(frozenset().union(*(neighbors[i] for i in current.difference(shot))))
        minimal = set()
        for positions in sorted(candidates, key=len):
            if not any(old < positions for old in minimal):
                minimal.add(positions)
        if minimal == frontier:
            return None, minimal
        frontier = minimal
        rounds += 1


def masks(states):
    return [sum(2**v for v in state) for state in states]


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions by running without -O")
    source = Path(__file__).with_name("F2Small.lean").read_text()
    raw = source.split("private def masks : List Nat :=", 1)[1].split("private def nbr", 1)[0]
    expected = sorted(map(int, re.findall(r"\d+", raw)))
    _, fixed = search(graph(3, 0))
    assert sorted(masks(fixed)) == expected and len(fixed) == 30
    print("Reproduced all 30 lower bounds for (3,0)")
    count = 0
    for a in range(6):
        for b in range(6):
            neighbors = graph(a, b)
            m, c = a + 2, a + b + 5
            for x, adj in enumerate(neighbors):
                assert adj == {
                    y for y in range(c + 3) if abs(x - y) == 1 or (abs(x - y) == 2 and min(x, y) in (0, m, m + 1, c))
                }
            distance, _ = search(neighbors)
            assert (distance is not None) == (max(a, b) >= 4 and abs(a - b) >= 3), (a, b)
            print(f"({a},{b}):", "loss" if distance is None else f"win in {distance}")
            count += 1
    print("Cross-checked", count, "ordered pairs")


if __name__ == "__main__":
    check()
