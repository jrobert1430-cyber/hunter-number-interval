# Non-Monotone Hunter Number on Interval and Unit Interval Graphs

Standalone Lean 4.36.0 formalization (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`) and zero-dependency Python verifier advancing the open problem of characterizing the non-monotone hunter number $h(G) \in \{\omega(G)-1, \omega(G)\}$ on interval and unit interval graphs (Dissaux, Fioravantes, Gahlawat & Nisse, *Information and Computation* 305 (2025), 105302, [`arXiv:2309.16533`](https://arxiv.org/abs/2309.16533), Section 4.1 Theorem 4 and Section 7).

## Exact hunter number for the two-bridge family

For $F_2(a,b)$ put a triangle at each end and a diamond in the middle, with bridges of $a,b$ edges. A zero-length bridge identifies its endpoints. Write $L=\max(a,b)$ and $S=\min(a,b)$.

**Two hunters win exactly when $L\ge4$ and $L-S\ge3$.** Every other member requires three. The exceptional pair $(3,0)$ and its reflection explain why the gap alone is insufficient. Starting at $(n+2,n)$ for any $n\ge1$, subdivide the longer bridge once and the shorter one once. The hunter numbers are $3,2,3$, and the last graph starts the next iteration.

[Manuscript (PDF)](paper/HunterF2.pdf) · [LaTeX source](paper/HunterF2.tex) · [Proof and strategy](HunterF2Proof.md) · [Lean classification](F2Classification.lean) · [Graph definition and winning sweep](F2Win.lean) · [Infinite losing bands](F2Loss.lean) · [Exceptional loss](F2Small.lean)

The theorem `HunterNumberInterval.F2Win.classification` covers all natural $a,b,k$ under the original mandatory-move game and proves unit interval membership. The monotone hunter number corollary ($mh(F_2(a,b)) = 3$) relies separately on Dissaux, Fioravantes, Gahlawat & Nisse (*Information and Computation* 305 (2025), 105302, [`arXiv:2309.16533`](https://arxiv.org/abs/2309.16533), Theorem 4) and is outside the formal Lean statement. The general interval graph complexity question remains open in this work.

## Main Formalized Results (`HunterNumberInterval.lean`)

1. **Exact Path-Power Phase Transition (`pathPower_phase_transition`):**
   For every $\omega \ge 3$, the unit interval graph $P_n^{\omega-1}$ (`pathPower n w`) satisfies:
   - `pathPower_isUnitInterval`: $P_n^{\omega-1}$ is a unit interval graph for every $n, \omega$.
   - `pathPower_wins_le`: `Wins (pathPower n w) (w - 1)` for every $n \le \omega + 2$ (explicit 4-round strategy `[S1, S2, S2, S1]`).
   - `pathPower_not_wins_ge`: `¬ Wins (pathPower n w) (w - 1)` for every $n \ge \omega + 3$ (exact 5-state closed rabbit invariant).
   - `pathPower_not_monotoneWins`: `¬ MonotoneWins (pathPower (w + 2) w) (w - 1)` (exact 3-state monotone invariant), separating $h = \omega - 1$ from $mh = \omega$ sharply at $n = \omega + 2$.

2. **Split Interval Graphs (`split_interval_wins_clique_sub_one`):**
   For every interval graph $G$ admitting a maximal clique $C$ of size $|C| \ge 2$ whose complement is an independent set, Helly intersection yields distinct $x, y \in C$ with no common neighbor outside $C$ (`split_interval_helly_pair`), giving the universal 4-round winning strategy `[C \ {x}, C \ {y}, C \ {y}, C \ {x}]` with $|C| - 1$ hunters.

3. **Complete Sharp Light-Cone Characterization of $F_1(\omega; a, b)$ (`F1_isUnitInterval`, `F1_wins_of_lt`, `F1_zero_not_wins`, `F1_diag_not_wins`, `F1_not_wins_of_ge`, `F1_wins_iff`):**
   Define $F_1(\omega; a, b)$ on $a + b + 2\omega + 1$ vertices by attaching a left path of $a$ edges and a right bridge of $b$ edges (identifying $r_0 = c$ when $b = 0$) connecting the core path power $P_{\omega+2}^{\omega-1}$ to a right clique $K_\omega$. For **every** $\omega \ge 3$ and **every** $a, b \in \mathbb{N}$:
   - `F1_isUnitInterval`: $F_1(\omega; a, b)$ is a unit interval graph for all $a, b \in \mathbb{N}$ via an explicit closed-form interval embedding of length $L = 2\omega$.
   - `F1_wins_of_lt`: For **every** $\omega \ge 3$ and **every** $0 \le a < b$, `Wins (F1 w a b) (w - 1)` via an explicit $(2a + 2b + 8)$-round palindromic V-sweep strategy exploiting parity-wave reflection off $K_\omega$.
   - `F1_zero_not_wins` & `F1_diag_not_wins`: For **every** $\omega \ge 3$ and **every** $a \in \mathbb{N}$, `¬ Wins (F1 w a a) (w - 1)` via an exact 3-clause invariant ($a = 0$) and a 3-state unfolded double-cover two-block invariant ($a \ge 1$).
   - `F1_not_wins_of_ge` & `F1_wins_iff`: Combining diagonal non-winnability with subgraph monotonicity (`wins_of_subgraph_embedding`) yields the complete sharp iff characterization:
     $$\text{Wins}(F_1(\omega; a, b),\, \omega - 1) \iff a < b \qquad (\forall \omega \ge 3,\ \forall a, b \in \mathbb{N}).$$

4. **No Finite Forbidden (Induced) Subgraph Characterization (`F1_no_finite_forbidden_induced`):**
   For **every** fixed $\omega \ge 3$ and **every** vertex bound $M \in \mathbb{N}$, the unit interval graph $F_1(\omega; M, M)$ satisfies `¬ Wins (F1 w M M) (w - 1)`, yet **every** subgraph (and in particular every induced subgraph) $H$ of $F_1(\omega; M, M)$ on $m \le M$ vertices satisfies `Wins H (w - 1)`. Consequently, for every fixed $\omega \ge 3$, the unit interval graphs with $h(G) \le \omega - 1$ (equivalently, $h(G) = \omega - 1$ among connected unit interval graphs of clique number $\omega$) admit **no** finite forbidden subgraph or finite forbidden induced subgraph characterization.

## Formalization Scope & Empirical Extensions

- **Machine-Checked in Lean 4.36.0 (`HunterNumberInterval.lean`):** Theorems 1–4 (`pathPower_phase_transition`, `split_interval_wins_clique_sub_one`, `F1_isUnitInterval`, `F1_wins_of_lt`, `F1_zero_not_wins`, `F1_diag_not_wins`, `F1_not_wins_of_ge`, `F1_wins_iff`, `F1_no_finite_forbidden_induced`) are proved end-to-end directly over the standard mandatory-jump combinatorial game semantics (`step`, `run`, `Wins`, `MonotoneWins`) on finite simple graphs `SGraph n`, with no external library dependencies and strictly standard Lean axioms. Combining these exact $(\omega - 1)$-hunter threshold results with the elementary clique-number identities $\omega(P_n^{\omega-1}) = \omega$ ($n \ge \omega$), $\omega(F_1(\omega; a, b)) = \omega$ (independently checked in `verify.py` for $\omega \in \{3,4,5\}, 0 \le a,b \le 2$, not mechanized in Lean), and the standard interval-graph bounds $\omega(G) - 1 \le h(G) \le mh(G) \le \omega(G)$ (Theorem 4 of `arXiv:2309.16533`) yields exact $h(G)$ / $mh(G)$ values on connected instances (note that mandatory-jump semantics assumes connected graphs / $\delta(G) \ge 1$; isolated vertices are cleared in 1 step).
- **Computational / Empirical Extensions (`verify.py`):** Independently verifies Theorems 1–4 via exact bitmask BFS on small instances, confirms the sharp light-cone phase transition $h(F_1(3; a, b)) = 2 \iff b > a$ exhaustively for $0 \le a, b \le 3$, single-vertex deletion criticality on $F_1(3; M, M)$ ($M \le 2$), exact clique number $\omega(F_1(\omega; a, b)) = \omega$ ($\omega \in \{3,4,5\}, a,b \le 2$), and the $\omega = 3$ bridge-subdivision oscillation family $F_2(d_1, d_2)$ (two $K_3$ ends linked by paths of $d_1, d_2$ edges to a central $K_4 - e$: universal 2-hunter winning strategy for $4 \le d_1 \le 12, 0 \le d_2 \le d_1 - 3$, plus exact BFS confirmation of `(3,0): 3 -> (4,0): 2 -> (4,2): 3 -> (5,2): 2`).

## Verification

The F₂ build uses an empty temporary directory. The two independent searches reconstruct the graph by interval intersection, check 66 ordered pairs with at most 18 vertices, test 643,599 invariant cases and recover all 30 masks for the exceptional pair.

```sh
python3 verify_f2.py
python3 check_expansion.py
python3 boundary_check.py
```

Original results and small examples

```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -DwarningAsError=true HunterNumberInterval.lean
python3 verify.py
```

## Attribution, Assisted-Work Disclosure & License

- **Author:** Josh Roberts (Independent Researcher, ORCID `0009-0005-6232-3934`).
- **Prior Work:** Builds on the open problems and monotone characterization of Dissaux, Fioravantes, Gahlawat & Nisse (*Information and Computation* 305 (2025), 105302, [`arXiv:2309.16533`](https://arxiv.org/abs/2309.16533)).
- **AI-Assisted Workflow Disclosure:** Automated AI research assistants supported proof exploration, Lean 4.36.0 formalization, and verification scripting under author direction and mechanical oracle adjudication (`verify/authorship_judgment.json`). This release has not undergone external peer review.
- **Archival DOI:** Concept DOI `10.5281/zenodo.25108739` (see `CITATION.cff` and `.zenodo.json`).
- **License:** MIT License (see `LICENSE`).
