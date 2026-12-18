"""Independent small-case check for the non-monotone F2 classification (Python 3.10+).

Build the model by interval intersections. Test every ordered pair with n<=18.
For each losing pair the BFS runs to exhaustion. For balanced pairs test the
post-shot invariant directly on ALL subsets, even those unreachable in play.
No theorem files, precomputed strategies, masks or third-party modules used.
"""

from itertools import accumulate, combinations


def neighborhoods(a: int, b: int) -> list[int]:
    """Open neighborhoods of every subset, indexed by subset mask."""
    gaps = [1, 3] + [3] * a + [2, 2, 2] + [3] * b + [3, 1]
    points = list(accumulate(gaps, initial=0))
    rows = [
        sum(1 << j for j, v in enumerate(points) if 0 < abs(u - v) <= 4)
        for u in points
    ]
    images = [0]
    for row in rows:
        images.extend([z | row for z in images])
    return images


def two_wins(images: list[int]) -> tuple[bool, int]:
    """A smaller shot can be padded with extra vertices by monotonicity."""
    full = len(images) - 1
    keep = [full ^ (1 << i) ^ (1 << j) for i, j in combinations(range(full.bit_length()), 2)]
    seen = {full}
    queue = [full]
    for z in queue:
        for mask in keep:
            y = images[z & mask]
            if y == 0:
                return True, len(seen)
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return False, len(seen)


def check_cut(a: int, b: int, images: list[int]) -> int:
    assert 0 <= a - b <= 2
    gap_two = a - b == 2
    k = a + 2 if gap_two else a + 3
    checked = 0
    for u, v in enumerate(images):
        if u.bit_count() < k or (u.bit_count() == k and gap_two and u & 3 == 3):
            continue
        assert v.bit_count() >= k + 2, (a, b, u, v)
        assert v.bit_count() > k + 2 or not gap_two or v & 3 != 3, (a, b, u, v)
        checked += 1
    return checked


def main() -> None:
    if not __debug__:
        raise RuntimeError("run without -O so that every check executes")
    pairs = wins = cuts = 0
    for n in range(8, 19):
        for a in range(n - 7):
            b = n - 8 - a
            images = neighborhoods(a, b)
            if 0 <= a - b <= 2:
                cuts += check_cut(a, b, images)
            won, states = two_wins(images)
            assert won == (max(a, b) >= 4 and abs(a - b) >= 3), (a, b)
            if {a, b} == {0, 3}:
                print(f"F2({a},{b}) exhausts {states} pre-shot states without reaching empty")
            pairs += 1
            wins += int(won)
    print(f"PASS {pairs} ordered pairs, {wins} wins, {pairs-wins} losses, {cuts} cut checks")


if __name__ == "__main__":
    main()
