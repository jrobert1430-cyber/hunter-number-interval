# Non-Monotone Hunter Number on Interval and Unit Interval Graphs

Standalone Lean 4.36.0 formalization (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) and zero-dependency Python verifier advancing the open problem of characterizing the non-monotone hunter number $h(G) \in \{\omega(G)-1, \omega(G)\}$ on interval and unit interval graphs (Dissaux, Fioravantes, Gahlawat & Nisse, *Information and Computation* 305 (2025), 105302, [`arXiv:2309.16533`](https://arxiv.org/abs/2309.16533), Section 4.1 Theorem 4 and Section 7).

## Main Formalized Results (`HunterNumberInterval.lean`)

1. **Exact Path-Power Phase Transition (`pathPower_phase_transition`):**
   For every $\omega \ge 3$, the unit interval graph $P_n^{\omega-1}$ (`pathPower n w`) satisfies:
   - `pathPower_isUnitInterval`: $P_n^{\omega-1}$ is a unit interval graph for every $n, \omega$.
   - `pathPower_wins_le`: `Wins (pathPower n w) (w - 1)` for every $n \le \omega + 2$ (explicit 4-round strategy `[S1, S2, S2, S1]`).
   - `pathPower_not_wins_ge`: `¬ Wins (pathPower n w) (w - 1)` for every $n \ge \omega + 3$ (exact 5-state closed rabbit invariant).
   - `pathPower_not_monotoneWins`: `¬ MonotoneWins (pathPower (w + 2) w) (w - 1)` (exact 3-state monotone invariant), separating $h = \omega - 1$ from $mh = \omega$ sharply at $n = \omega + 2$.

2. **Split Interval Graphs (`split_interval_wins_clique_sub_one`):**
   For every interval graph $G$ admitting a maximal clique $C$ of size $|C| \ge 2$ whose complement is an independent set, Helly intersection yields distinct $x, y \in C$ with no common neighbor outside $C$ (`split_interval_helly_pair`), giving the universal 4-round winning strategy `[C \ {x}, C \ {y}, C \ {y}, C \ {x}]` with $|C| - 1$ hunters.

3. **Universal Light-Cone Unit-Interval Family $F_1(\omega; a, b)$ (`F1_isUnitInterval`, `F1_wins_of_lt`, `F1_zero_not_wins`):**
   Define $F_1(\omega; a, b)$ on $a + b + 2\omega + 1$ vertices by attaching a left path of $a$ edges and a right bridge of $b$ edges (identifying $r_0 = c$ when $b = 0$) connecting the core path power $P_{\omega+2}^{\omega-1}$ to a right clique $K_\omega$. For every $\omega \ge 3$:
   - `F1_isUnitInterval`: $F_1(\omega; a, b)$ is a unit interval graph for all $a, b \in \mathbb{N}$ via an explicit closed-form interval embedding of length $L = 2\omega$.
   - `F1_wins_of_lt`: For **every** $\omega \ge 3$ and **every** $0 \le a < b$, `Wins (F1 w a b) (w - 1)` via an explicit $(2a + 2b + 8)$-round palindromic V-sweep strategy exploiting parity-wave reflection off $K_\omega$.
   - `F1_zero_not_wins`: For **every** $\omega \ge 3$, `¬ Wins (F1 w 0 0) (w - 1)` via an exact 3-clause closed rabbit invariant.

## Formalization Scope & Empirical Extensions

- **Machine-Checked in Lean 4.36.0 (`HunterNumberInterval.lean`):** Theorems 1, 2, and 3 (`pathPower_phase_transition`, `split_interval_wins_clique_sub_one`, `F1_isUnitInterval`, `F1_wins_of_lt`, `F1_zero_not_wins`) are proved end-to-end directly over the standard mandatory-jump combinatorial game semantics (`step`, `run`, `Wins`, `MonotoneWins`) on finite simple graphs `SGraph n`, with no external library dependencies and strictly standard Lean axioms. Combining these exact $(\omega - 1)$-hunter threshold results with the standard interval-graph bounds $\omega(G) - 1 \le h(G) \le mh(G) \le \omega(G)$ (Theorem 4 of `arXiv:2309.16533`) yields exact $h(G)$ / $mh(G)$ values on connected instances (note that mandatory-jump semantics assumes connected graphs / $\delta(G) \ge 1$; isolated vertices are cleared in 1 step).
- **Computational / Empirical Extensions (`verify.py`):** Independently verifies Theorems 1–3 via exact bitmask BFS on small instances, confirms the sharp light-cone phase transition $h(F_1(3; a, b)) = 2 \iff b > a$ exhaustively for $0 \le a, b \le 3$, and verifies the $\omega = 3$ bridge-subdivision oscillation family $F_2(d_1, d_2)$ (two $K_3$ ends linked by paths of $d_1, d_2$ edges to a central $K_4 - e$: universal 2-hunter winning strategy for $4 \le d_1 \le 12, 0 \le d_2 \le d_1 - 3$, plus exact BFS confirmation of `(3,0): 3 -> (4,0): 2 -> (4,2): 3 -> (5,2): 2`). General-$a$ analytic proof of `¬ Wins (F1 w a a) (w - 1)` for $a \ge 1$ is left for future work.

## Verification

```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -DwarningAsError=true HunterNumberInterval.lean
python3 verify.py
```
