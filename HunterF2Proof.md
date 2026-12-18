# Exact hunter number of the F₂ family

Assume a ≥ b ≥ 0. F₂(a,b) is a path with L + 4 + R vertices numbered from zero, L = a + 2 and R = b + 2. Add a triangle on the first three vertices and another on the last three. The four central vertices induce the square of a four-vertex path. In particular if b = 0, one vertex of the right triangle belongs to that square.

Hunters choose a fixed finite list of shot sets of size at most k. A surviving invisible rabbit must move to a neighbor after every shot. The hunter number is the least k that guarantees capture from an arbitrary initial position.

**Theorem.** The hunter number is 2 if a ≥ 4 and a ≥ b + 3. In every other case it is 3. Reversing the path exchanges a and b. Thus for every n ≥ 1 the sequence F₂(n+2,n), F₂(n+3,n), F₂(n+3,n+1) has hunter numbers 3,2,3. Each step subdivides one bridge edge, and the last pair starts the same sequence with n incremented.

The graphs are unit interval graphs. Place equal closed intervals of length 4 at successive gaps 1,3 on the left triangle, then a gaps of 3, then 2,2,2 on the diamond, b gaps of 3, and 3,1 on the right triangle. Precisely the consecutive pairs and specified chords intersect. One hunter cannot even clear the first triangle, since at least two triangle vertices remain possible before every shot. Three suffice by shooting all consecutive triples in increasing order, as no edge spans more than two places.

## The three infinite losing families

For a − b ≤ 2, no two-hunter strategy wins. Write U for the possible rabbit positions **after** a shot and before movement, V = N(U) for their open neighborhood. The next U is V minus at most two vertices. Put K = L + 1 if L − R ≤ 1, and K = L otherwise. The invariant is

* |U| ≥ K.
* If L − R = 2 and |U| = K, then U omits at least one of the first two vertices.

It holds strictly after the first shot. We show |V| ≥ K + 2, with a missing first or second vertex in V if equality holds and L − R = 2. This suffices for induction.

### Accounting on each arm

Order each arm from its terminal end toward the core. On an arm of length h (= L or R) let u₀,…,uₕ₋₁ be membership bits of U, and let uₕ = q be the bit of its neighboring core vertex. Let x and y be the counts on the arm in U and V respectively, excluding the core. Set g = max(u₀,u₁), c = u₂, and form the word

    g, c, u₃, …, uₕ

ending in p,q. For h = 2 this word is just g,q. Write D = y − x − q. Then

    D = c(1 − u₀ − u₁) + number of drops from 1 to 0 two places apart in the word.

Indeed V at the first two vertices has bits max(u₁,c) and max(u₀,c). At each subsequent arm vertex the bit of V is the larger of the two neighboring word bits. Subtracting the right bit leaves exactly the drop indicator. In particular

1. D ≥ −1, and D = −1 forces p = q = 1 and x = h. Both parity subsequences then start at 1 and cannot drop.
2. D = 0 and p = q = 0 force x = 0. If both initial word bits g and c are 1 then each parity must drop, which costs at least two. Otherwise any initial or later 1 costs at least one drop and the initial term is nonnegative.
3. If U misses a twin (one of the first two vertices) but V contains both, c = 1. Then D ≥ 2 − p − q. Each zero at the end requires a drop or an initial zero paid for by the initial term. D = 0 thus forces x = h − 1, since precisely one twin is present and both parity subsequences stay at 1.

### Core and cut sizes

Denote the core bits from left to right by q,r,s,t, the two inward arm bits by p,p', and the two defects by Dₗ,Dᵣ. Thus t plays the role of q for the right arm. The total growth Δ = |V| − |U| equals Dₗ + Dᵣ + E where E counts core vertices in V minus r+s. Directly from the diamond edges,

| r+s | E |
|---|---|
| 0 | p+p' + 2 max(q,t) |
| 1 | 2 + max(q,t) |
| 2 | 2 |

Write w = |U|, n = L+R+4. Suppose w ≥ K.

* If r+s = 0 and q=t=0, the two arm contributions Dₗ+p and Dᵣ+p' are nonnegative. A zero contribution forces that arm empty. Thus Δ ≥ 1, and Δ = 1 implies w ≤ L, with equality for L − R = 2 only if the left arm is full. The invariant excludes both possibilities for Δ = 1.
* If r+s = 0 and q+t > 0, then Δ ≥ 2, since the same two arm contributions are nonnegative.
* If r+s = 1, then Δ ≥ 2 unless both defects are −1. In that case w = n − 1 and Δ = 1.
* If r+s = 2, then Δ ≥ 2 unless some defect is −1. Two such defects give w = n and Δ = 0. Exactly one gives w ≥ R + 3 and Δ ≥ 1. This already yields |V| ≥ K + 2. When L − R = 2, equality here requires w = R + 3, with the right arm full, t=1, left arm empty and q=0. V then misses both left twins.

The only remaining issue is L − R = 2, w = L, Δ = 2. Suppose V contains both left twins. Property 3 gives Dₗ ≥ 2 − p − q, and Dₗ = 0 forces the left count to be L − 1 and p=q=1. The right defect cannot be −1 when r+s = 2 since then w ≥ R + 3 > L.

* If r+s = 0, Δ ≥ 2 − q + 2 max(q,t) + (Dᵣ+p'). Hence equality requires q=t=0 and Dᵣ+p'=0. The right arm is empty, so w = L forces the left arm full, a contradiction.
* If r+s = 1 and q=t=0 then Δ ≥ 3. Otherwise Δ = 2 requires Dₗ = 0 and Dᵣ = −1, so the left count plus q and r+s alone exceeds L.
* If r+s = 2, equality requires Dₗ = 0, again giving w > L.

This proves the invariant for every length in the three infinite losing families. The isolated losing pair (3,0) requires its own check.

## The exceptional pair (3,0)

Here there are 11 vertices. Start from the full set of possible positions. Whenever a new possible set Z is found, add every set N(Z ∖ {i,j}) for distinct i,j to the queue if unseen. Shots of size below two can be padded, since deleting extra positions can only shrink all later sets. The queue exhausts exactly 103 states and never reaches the empty set. This calculation can be reproduced with `check_expansion.py`. The separate kernel proof in `F2Small.lean` checks a smaller certificate of 30 nonempty masks. Every possible set contains one of these masks, since the initial set does and every pair of shots on a mask leads to a set containing another mask.

## A winning word when a ≥ max(4,b+3)

Let m = a+2 and C = m+3+b, so the core is m through m+3 and the right triangle starts at C. We have m ≥ 6 and m ≥ b+5. Below, each pair is one shot, and each listed set bounds the possible positions **after movement**. All bounds are intersected with the vertex set. They can be checked by deleting the named pair from the preceding bound and taking open neighbors.

Start with (0,2) twice. The first shot leaves 1 impossible after movement, so the second restricts the rabbit to x ≥ 2. Shoot (i,i+1) for i = 2 through m−1. After each shot x ≥ i+1. In particular we reach x ≥ m.

### Positive right bridge

For b > 0, use four shots to initiate a retreat.

| Pair | Possible positions x |
|---|---|
| (m+1,m+2) | m−1 or x ≥ m+1 |
| (m+1,m+3) | m−2, m, m+1 or x ≥ m+3 |
| (m+1,m+4) | m−3, m−1, m+1, m+2 or x ≥ m+4 |
| (m+1,m+2) | F(m) |

Here F(t) allows x in {t−4,t−2,t}, or x+t ≤ 5, or x ≥ m+3. The extra inequality covers the chord from 2 to 0 when t reaches 6. For t decreasing from m through m−b−1, shoot (t,m+3). Each such shot maps F(t) into F(t−1). Indeed the two remaining isolated points move by one, except for the terminal chord, while the portion x ≥ m+4 can return no farther left than m+3. For t = 5 or 4 the extra portion x ≤ 5−t moves to x ≤ 6−t except that 0 can jump to 2 at t = 5, which lands at (t−1)−2. At the end t has decreased to m−b−2 ≥ 3.

Now shoot (i,i+1) for i increasing from m+3 through C−1. After the first shot the possible positions satisfy x ≤ m−b−1 or x ≥ m+4. At each subsequent step both bounds advance by one. The final bound is x ≤ m−2 or x ≥ C.

### Shared right triangle vertex

For b = 0 the right triangle begins at C = m+3. Use the following eight shots instead.

| Pair | Possible positions x |
|---|---|
| (m+1,m+2) | m−1 or x ≥ m+1 |
| (C,C+1) | m−2 or m ≤ x ≤ C+1 |
| (C,C+1) | m−3, m−1 or m ≤ x ≤ C |
| (m,C) | m−4, m−2 or m ≤ x ≤ C |
| (m+1,m+2) | x ≤ m−5, m−3, m−1, m+1, m+2 or x ≥ C+1 |
| (m+1,m+2) | x ≤ m−4, m−2, m or x ≥ C |
| (m,C) | x ≤ m−3, m−1 or x ≥ C |
| (m−1,C) | x ≤ m−2 or x ≥ C |

### Common finish

Shoot (C,C+1) twice. After the first shot x ≤ m−1 or x belongs to {C,C+1}. After the second x ≤ m+1. Shoot (i,i+1) from i = m down through 2, leaving x ≤ i at every step. Finally (0,2) twice clears the remaining triangle.

The Lean theorem `HunterNumberInterval.F2Win.classification` checks the exact budget equivalence for all natural a,b,k. The finite enumeration is an independent cross-check of the game semantics.
