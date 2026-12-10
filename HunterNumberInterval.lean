/-
  HunterNumberInterval.lean

  Non-Monotone Hunter Number on Interval and Unit Interval Graphs
  ===============================================================

  Standalone Lean 4.36.0 (`Init` only, 0 Mathlib, 0 `sorry`, 0 `native_decide`).

  Directly advances the open problem of characterizing the non-monotone hunter
  number h(G) ∈ {ω(G) - 1, ω(G)} on interval and unit interval graphs
  (Dissaux, Fioravantes, Gahlawat & Nisse, "Further results on the Hunters and
  Rabbit game through monotonicity", Information and Computation 305 (2025),
  105302, arXiv:2309.16533, Section 4.1 Theorem 4 and Section 7).

  Main Formalized Results (all proved end-to-end with zero external axioms):

  1. Exact Path-Power Phase Transition (`pathPower_phase_transition`):
     For every ω ≥ 3, the unit interval graph P_n^{ω - 1} satisfies:
     - `Wins (pathPower n ω) (ω - 1)` for every n ≤ ω + 2 (4-round strategy),
     - `¬ Wins (pathPower n ω) (ω - 1)` for every n ≥ ω + 3 (5-state closed invariant),
     - `¬ MonotoneWins (pathPower (ω + 2) ω) (ω - 1)` (3-state monotone invariant),
     separating h = ω - 1 from mh = ω sharply at n = ω + 2.

  2. Split Interval Graphs (`split_interval_wins_clique_sub_one`):
     For every interval graph G with a maximal clique C of size |C| ≥ 2 whose
     complement is an independent set, `Wins G (|C| - 1)` via Helly intersection
     and a universal 4-round strategy `[C \ {x}, C \ {y}, C \ {y}, C \ {x}]`.

  3. Complete Sharp Light-Cone Characterization of F₁(ω; a, b) (`F1_isUnitInterval`,
     `F1_wins_of_lt`, `F1_zero_not_wins`, `F1_diag_not_wins`, `F1_not_wins_of_ge`,
     `F1_wins_iff`):
     For every ω ≥ 3 and ALL a, b : Nat, F₁(ω; a, b) := P_a - P_{ω+2}^{ω-1} - P_b - K_ω
     is a unit interval graph satisfying the exact sharp threshold:
     `Wins (F1 ω a b) (ω - 1) ↔ a < b`
     (proved via an explicit (2a + 2b + 8)-round palindromic V-sweep for a < b,
      an exact 3-clause invariant for a = 0, a 3-state unfolded double-cover
      two-block invariant for all a ≥ 1, and subgraph monotonicity for b ≤ a).

  4. No Finite Forbidden Induced Subgraph Characterization
     (`F1_no_finite_forbidden_induced`):
     For every fixed ω ≥ 3 and every size bound M : Nat, the unit interval graph
     F₁(ω; M, M) satisfies `¬ Wins (F1 ω M M) (ω - 1)` while EVERY subgraph
     (in particular, every induced subgraph) on m ≤ M vertices satisfies
     `Wins H (ω - 1)`. Thus, for every fixed ω ≥ 3, the unit interval graphs
     with h(G) = ω - 1 admit NO finite forbidden (induced) subgraph characterization.
-/

namespace HunterNumberInterval

/-! ## Section 1: Finite Simple Graphs, Game Dynamics, and Combinatorial Primitives -/

structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def IsIntervalGraph {n : Nat} (G : SGraph n) : Prop :=
  ∃ I : Fin n → Nat × Nat,
    (∀ u, (I u).1 ≤ (I u).2) ∧
    ∀ u v, G.adj u v = true ↔ u ≠ v ∧ (I u).1 ≤ (I v).2 ∧ (I v).1 ≤ (I u).2

def IsUnitIntervalGraph {n : Nat} (G : SGraph n) : Prop :=
  ∃ (L : Nat) (l : Fin n → Nat),
    ∀ u v, G.adj u v = true ↔ u ≠ v ∧ l u ≤ l v + L ∧ l v ≤ l u + L

theorem unitInterval_is_interval {n : Nat} (G : SGraph n)
    (h : IsUnitIntervalGraph G) : IsIntervalGraph G := by
  rcases h with ⟨L, l, hl⟩
  refine ⟨fun u => (l u, l u + L), fun u => Nat.le_add_right _ _, ?_⟩
  intro u v
  exact hl u v

/-- One round of the Hunters and Rabbit game: hunters shoot `S`, surviving rabbits jump. -/
def step {n : Nat} (G : SGraph n) (Z : Fin n → Prop) (S : List (Fin n)) : Fin n → Prop :=
  fun v => ∃ u : Fin n, Z u ∧ u ∉ S ∧ G.adj u v = true

/-- Iterated game execution over a finite shot sequence. -/
def run {n : Nat} (G : SGraph n) : (Fin n → Prop) → List (List (Fin n)) → (Fin n → Prop)
  | Z, [] => Z
  | Z, S :: rest => run G (step G Z S) rest

theorem run_append {n : Nat} (G : SGraph n) (Z : Fin n → Prop)
    (s1 s2 : List (List (Fin n))) :
    run G Z (s1 ++ s2) = run G (run G Z s1) s2 := by
  induction s1 generalizing Z with
  | nil => rfl
  | cons S rest ih => exact ih (step G Z S)

theorem step_mono {n : Nat} (G : SGraph n) {Z1 Z2 : Fin n → Prop}
    (h : ∀ v, Z1 v → Z2 v) (S : List (Fin n)) :
    ∀ v, step G Z1 S v → step G Z2 S v := by
  intro v ⟨u, hu1, hns, hadj⟩
  exact ⟨u, h u hu1, hns, hadj⟩

theorem run_mono {n : Nat} (G : SGraph n) {Z1 Z2 : Fin n → Prop}
    (h : ∀ v, Z1 v → Z2 v) (strat : List (List (Fin n))) :
    ∀ v, run G Z1 strat v → run G Z2 strat v := by
  induction strat generalizing Z1 Z2 with
  | nil => exact h
  | cons S rest ih => exact ih (step_mono G h S)

/-- Non-monotone hunter win with budget `k`. -/
def Wins {n : Nat} (G : SGraph n) (k : Nat) : Prop :=
  ∃ strat : List (List (Fin n)),
    (∀ S ∈ strat, S.length ≤ k) ∧
    ∀ v : Fin n, ¬ run G (fun _ => True) strat v

/-- Monotone hunter win with budget `k` (Z_{t+1} ⊆ Z_t at every round). -/
def IsMonotoneRun {n : Nat} (G : SGraph n) : (Fin n → Prop) → List (List (Fin n)) → Prop
  | _, [] => True
  | Z, S :: rest => (∀ v, step G Z S v → Z v) ∧ IsMonotoneRun G (step G Z S) rest

def MonotoneWins {n : Nat} (G : SGraph n) (k : Nat) : Prop :=
  ∃ strat : List (List (Fin n)),
    (∀ S ∈ strat, S.length ≤ k) ∧
    IsMonotoneRun G (fun _ => True) strat ∧
    ∀ v : Fin n, ¬ run G (fun _ => True) strat v

/-- Rabbit invariant principle for non-monotone games. -/
theorem not_wins_of_invariant {n : Nat} (G : SGraph n) (k : Nat)
    (P : (Fin n → Prop) → Prop)
    (hInit : P (fun _ => True))
    (hStep : ∀ Z S, P Z → S.length ≤ k → P (step G Z S))
    (hNonEmpty : ∀ Z, P Z → ∃ v, Z v) :
    ¬ Wins G k := by
  rintro ⟨strat, hlen, hclear⟩
  have hInv : ∀ (st : List (List (Fin n))) (Z : Fin n → Prop),
      P Z → (∀ S ∈ st, S.length ≤ k) → P (run G Z st) := by
    intro st
    induction st with
    | nil => intro Z hZ _; exact hZ
    | cons S rest ih =>
      intro Z hZ hst
      apply ih (step G Z S)
      · exact hStep Z S hZ (hst S (List.Mem.head _))
      · intro T hT; exact hst T (List.Mem.tail _ hT)
  have hFinal := hInv strat (fun _ => True) hInit hlen
  rcases hNonEmpty _ hFinal with ⟨v, hv⟩
  exact hclear v hv

/-- Rabbit invariant principle for monotone games. -/
theorem not_monotoneWins_of_invariant {n : Nat} (G : SGraph n) (k : Nat)
    (P : (Fin n → Prop) → Prop)
    (hInit : P (fun _ => True))
    (hStep : ∀ Z S, P Z → S.length ≤ k → (∀ v, step G Z S v → Z v) → P (step G Z S))
    (hNonEmpty : ∀ Z, P Z → ∃ v, Z v) :
    ¬ MonotoneWins G k := by
  rintro ⟨strat, hlen, hmono, hclear⟩
  have hInv : ∀ (st : List (List (Fin n))) (Z : Fin n → Prop),
      P Z → (∀ S ∈ st, S.length ≤ k) → IsMonotoneRun G Z st → P (run G Z st) := by
    intro st
    induction st with
    | nil => intro Z hZ _ _; exact hZ
    | cons S rest ih =>
      intro Z hZ hst ⟨hsub, hrest⟩
      apply ih (step G Z S)
      · exact hStep Z S hZ (hst S (List.Mem.head _)) hsub
      · intro T hT; exact hst T (List.Mem.tail _ hT)
      · exact hrest
  have hFinal := hInv strat (fun _ => True) hInit hlen hmono
  rcases hNonEmpty _ hFinal with ⟨v, hv⟩
  exact hclear v hv

/-! ### List Pigeonhole / Distinct-Element Counting Primitives -/

def Nodup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Nodup xs

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {L : List α}, Nodup L → Nodup (L.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hnot, hnd⟩ => by
      simp only [List.filter]
      cases hp : p x with
      | false => exact nodup_filter p hnd
      | true =>
        refine ⟨?_, nodup_filter p hnd⟩
        intro hmem
        exact hnot (List.mem_filter.mp hmem).1

theorem nodup_map {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, Nodup L → Nodup (L.map f)
  | [], _ => trivial
  | x :: xs, ⟨hnot, hnd⟩ => by
      refine ⟨?_, nodup_map f hinj hnd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hnot ((hinj y x hfy) ▸ hy)

theorem mem_erase_of_ne [DecidableEq α] {x y : α} {L : List α} (hne : x ≠ y) (hx : x ∈ L) :
    x ∈ L.erase y := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.erase]
    by_cases hay : (a == y) = true
    · have haeq : a = y := beq_iff_eq.mp hay
      simp only [hay]
      cases hx with
      | head => exact absurd haeq hne
      | tail _ htail => exact htail
    · have hfalse : (a == y) = false := by cases h : (a == y) <;> simp_all
      simp only [hfalse]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ htail => exact List.Mem.tail _ (ih htail)

theorem length_erase_of_mem [DecidableEq α] {x : α} {L : List α} (hx : x ∈ L) :
    (L.erase x).length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.erase]
    by_cases hax : (a == x) = true
    · simp [hax]
    · have hfalse : (a == x) = false := by cases h : (a == x) <;> simp_all
      have hne : a ≠ x := by intro heq; subst heq; simp at hax
      simp only [hfalse, List.length_cons]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ htail =>
        have := ih htail
        omega

/-- Every duplicate-free list `L` has at most `S.length` elements in `S`. -/
theorem filter_mem_length_le [DecidableEq α] (L S : List α) (hnd : Nodup L) :
    (L.filter (fun x => decide (x ∈ S))).length ≤ S.length := by
  induction L generalizing S with
  | nil => simp
  | cons x xs ih =>
    rcases hnd with ⟨hnot, hndxs⟩
    simp only [List.filter]
    by_cases hx : x ∈ S
    · simp only [decide_eq_true hx, List.length_cons]
      have hsub : ∀ y ∈ xs, y ∈ S → y ∈ S.erase x := by
        intro y hy hys
        have hne : y ≠ x := fun heq => hnot (heq ▸ hy)
        exact mem_erase_of_ne hne hys
      have hle1 : (xs.filter (fun y => decide (y ∈ S))).length ≤
                  (xs.filter (fun y => decide (y ∈ S.erase x))).length := by
        clear ih hndxs hnot hx
        induction xs with
        | nil => simp
        | cons a as ihas =>
          simp only [List.filter]
          have hsub_tl : ∀ y ∈ as, y ∈ S → y ∈ S.erase x :=
            fun y hy => hsub y (List.Mem.tail _ hy)
          by_cases ha : a ∈ S
          · have ha' : a ∈ S.erase x := hsub a (List.Mem.head _) ha
            simp only [decide_eq_true ha, decide_eq_true ha', List.length_cons]
            exact Nat.succ_le_succ (ihas hsub_tl)
          · simp only [decide_eq_false ha]
            cases decide (a ∈ S.erase x) <;> simp only [List.length_cons]
            · exact ihas hsub_tl
            · exact Nat.le_succ_of_le (ihas hsub_tl)
      have hle2 := ih (S.erase x) hndxs
      have her := length_erase_of_mem hx
      omega
    · simp only [decide_eq_false hx]
      exact ih S hndxs

theorem filter_compl_sum {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases p x <;> simp [List.length_cons] <;> omega

/-- Core pigeonhole count: if `L` is `Nodup`, at least `L.length - S.length` elements avoid `S`. -/
theorem filter_not_mem_length_ge [DecidableEq α] (L S : List α) (hnd : Nodup L) :
    L.length ≤ (L.filter (fun x => !decide (x ∈ S))).length + S.length := by
  have h1 := filter_mem_length_le L S hnd
  have h2 := filter_compl_sum (fun x => decide (x ∈ S)) L
  omega

theorem filter_not_mem_length_ge_of_iff [DecidableEq α] (L S : List α) (hnd : Nodup L)
    (p : α → Bool) (hp : ∀ x, p x = true ↔ x ∉ S) :
    L.length ≤ (L.filter p).length + S.length := by
  have h1 := filter_not_mem_length_ge L S hnd
  have heq : L.filter (fun x => !decide (x ∈ S)) = L.filter p := by
    clear h1 hnd
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter]
      by_cases ha : a ∈ S
      · have hpa : p a = false := by cases h : p a; rfl; exact absurd ((hp a).mp h) (fun hn => hn ha)
        simp [ha, hpa, ih]
      · have hpa : p a = true := (hp a).mpr ha
        simp [ha, hpa, ih]
  rw [heq] at h1
  exact h1

/-- If `L ⊆ S`, `Nodup L`, and `S.length ≤ L.length`, then every element of `S` belongs to `L`
    (equivalently, no vertex outside `L` can be in `S`). -/
theorem not_mem_of_subset_eq_len [DecidableEq α] {L S : List α} {x : α}
    (hnd : Nodup L) (hsub : ∀ u ∈ L, u ∈ S) (hlen : S.length ≤ L.length) (hx : x ∉ L) :
    x ∉ S := by
  intro hxS
  have hnd' : Nodup (x :: L) := ⟨hx, hnd⟩
  have hall : ((x :: L).filter (fun y => decide (y ∈ S))).length = (x :: L).length := by
    have : ∀ (M : List α), (∀ y ∈ M, y ∈ S) → (M.filter (fun y => decide (y ∈ S))).length = M.length := by
      intro M hM
      induction M with
      | nil => rfl
      | cons a as ih =>
        simp [decide_eq_true (hM a (List.Mem.head _)), ih (fun y hy => hM y (List.Mem.tail _ hy))]
    apply this
    intro y hy
    cases hy with
    | head => exact hxS
    | tail _ htail => exact hsub y htail
  have hle := filter_mem_length_le (x :: L) S hnd'
  simp only [List.length_cons] at hall
  omega

theorem exists_mem_of_length_pos {α : Type} {L : List α} (h : 1 ≤ L.length) :
    ∃ x, x ∈ L := by
  cases L with
  | nil => simp at h
  | cons x _ => exact ⟨x, List.Mem.head _⟩

theorem exists_two_of_nodup_length_ge_two {α : Type} {L : List α}
    (hnd : Nodup L) (h : 2 ≤ L.length) :
    ∃ x y, x ∈ L ∧ y ∈ L ∧ x ≠ y := by
  cases L with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      rcases hnd with ⟨hnot, _⟩
      refine ⟨x, y, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), ?_⟩
      intro heq
      exact hnot (heq ▸ List.Mem.head _)

theorem exists_three_of_nodup_length_ge_three {α : Type} {L : List α}
    (hnd : Nodup L) (h : 3 ≤ L.length) :
    ∃ x y z, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases L with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil => simp at h
      | cons z zs =>
        rcases hnd with ⟨hnotx, hnoty, _⟩
        refine ⟨x, y, z, List.Mem.head _, List.Mem.tail _ (List.Mem.head _),
                List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), ?_, ?_, ?_⟩
        · intro heq; exact hnotx (heq ▸ List.Mem.head _)
        · intro heq; exact hnotx (heq ▸ List.Mem.tail _ (List.Mem.head _))
        · intro heq; exact hnoty (heq ▸ List.Mem.head _)

/-- Range of vertices `[lo, lo + len)` inside `Fin n`. -/
def finRangeFrom (n lo len : Nat) (h : lo + len ≤ n) : List (Fin n) :=
  match len with
  | 0 => []
  | len' + 1 =>
    ⟨lo, by omega⟩ :: finRangeFrom n (lo + 1) len' (by omega)

theorem length_finRangeFrom (n lo len : Nat) (h : lo + len ≤ n) :
    (finRangeFrom n lo len h).length = len := by
  induction len generalizing lo with
  | zero => rfl
  | succ len' ih => simp [finRangeFrom, ih]

theorem mem_finRangeFrom_iff {n lo len : Nat} {h : lo + len ≤ n} {v : Fin n} :
    v ∈ finRangeFrom n lo len h ↔ lo ≤ v.val ∧ v.val < lo + len := by
  induction len generalizing lo with
  | zero => simp [finRangeFrom]
  | succ len' ih =>
    simp only [finRangeFrom, List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · dsimp; omega
      · have := (ih (lo := lo + 1) (h := by omega)).mp hmem; omega
    · intro hv
      by_cases heq : v.val = lo
      · left; exact Fin.ext heq
      · right; exact (ih (lo := lo + 1) (h := by omega)).mpr (by omega)

theorem nodup_finRangeFrom (n lo len : Nat) (h : lo + len ≤ n) :
    Nodup (finRangeFrom n lo len h) := by
  induction len generalizing lo with
  | zero => trivial
  | succ len' ih =>
    refine ⟨?_, ih (lo + 1) (by omega)⟩
    intro hmem
    have := (mem_finRangeFrom_iff (h := by omega)).mp hmem
    dsimp at this; omega

/-- Subgraph monotonicity: an injective adjacency-preserving embedding `f : H → G`
    pulls any `k`-hunter winning strategy on `G` back to `H`. -/
theorem wins_of_inj_adj_preserving {m n : Nat} (H : SGraph m) (G : SGraph n) (k : Nat)
    (f : Fin m → Fin n) (hinj : ∀ u v, f u = f v → u = v)
    (hf : ∀ u v, H.adj u v = true → G.adj (f u) (f v) = true)
    (hG : Wins G k) : Wins H k := by
  rcases hG with ⟨strat, hlen, hclear⟩
  let allM := finRangeFrom m 0 m (by omega)
  let pull : List (Fin n) → List (Fin m) := fun S => allM.filter (fun u => decide (f u ∈ S))
  refine ⟨strat.map pull, ?_, ?_⟩
  · intro S' hS'
    rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
    have hndAll : Nodup allM := nodup_finRangeFrom m 0 m (by omega)
    have hndMap : Nodup (allM.map f) := nodup_map f hinj hndAll
    have hlenEq : (pull S).length = ((allM.map f).filter (fun y => decide (y ∈ S))).length := by
      have hgen : ∀ L : List (Fin m),
          (L.filter (fun u => decide (f u ∈ S))).length =
          ((L.map f).filter (fun y => decide (y ∈ S))).length := by
        intro L
        induction L with
        | nil => rfl
        | cons a as ih =>
          simp only [List.map, List.filter]
          cases decide (f a ∈ S) <;> simp [ih]
      exact hgen allM
    have hle := filter_mem_length_le (allM.map f) S hndMap
    have hk := hlen S hS
    omega
  · have hSim : ∀ (st : List (List (Fin n))) (ZH : Fin m → Prop) (ZG : Fin n → Prop),
        (∀ u, ZH u → ZG (f u)) →
        ∀ u, run H ZH (st.map pull) u → run G ZG st (f u) := by
      intro st
      induction st with
      | nil => intro ZH ZG hsub u hu; exact hsub u hu
      | cons S rest ih =>
        intro ZH ZG hsub u hu
        apply ih (step H ZH (pull S)) (step G ZG S) _ u hu
        intro v ⟨w, hwZ, hwnot, hadj⟩
        refine ⟨f w, hsub w hwZ, ?_, hf w v hadj⟩
        intro hfw
        apply hwnot
        apply List.mem_filter.mpr
        refine ⟨(mem_finRangeFrom_iff (h := by omega)).mpr ⟨Nat.zero_le _, by omega⟩, decide_eq_true hfw⟩
    intro v hv
    exact hclear (f v) (hSim strat (fun _ => True) (fun _ => True) (fun _ _ => trivial) v hv)

/-! ## Section 2: Theorem 1 — Exact Path-Power Phase Transition (All ω ≥ 3) -/

/-- Path power P_n^{ω - 1}: vertices `0 .. n-1`, adjacent iff `1 ≤ |u - v| ≤ ω - 1`. -/
def pathPower (n w : Nat) : SGraph n where
  adj u v := decide (u.val ≠ v.val ∧ u.val ≤ v.val + (w - 1) ∧ v.val ≤ u.val + (w - 1))
  symm u v := by
    by_cases h : u.val ≠ v.val ∧ u.val ≤ v.val + (w - 1) ∧ v.val ≤ u.val + (w - 1)
    · have h' : v.val ≠ u.val ∧ v.val ≤ u.val + (w - 1) ∧ u.val ≤ v.val + (w - 1) := by omega
      simp [h, h']
    · have h' : ¬ (v.val ≠ u.val ∧ v.val ≤ u.val + (w - 1) ∧ u.val ≤ v.val + (w - 1)) := by omega
      simp [h, h']
  loopless u := by simp

theorem pathPower_isUnitInterval (n w : Nat) : IsUnitIntervalGraph (pathPower n w) := by
  refine ⟨w - 1, fun u => u.val, ?_⟩
  intro u v
  simp only [pathPower, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, h1, h2⟩
    exact ⟨fun heq => hne (congrArg Fin.val heq), h1, h2⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨fun heq => hne (Fin.ext heq), h1, h2⟩

/-- Explicit 4-round winning strategy for P_{ω+2}^{ω-1} with ω - 1 hunters (all ω ≥ 3). -/
theorem pathPower_wins_exact (w : Nat) (hw : 3 ≤ w) :
    Wins (pathPower (w + 2) w) (w - 1) := by
  let S1 := finRangeFrom (w + 2) 1 (w - 1) (by omega)
  let S2 := finRangeFrom (w + 2) 2 (w - 1) (by omega)
  refine ⟨[S1, S2, S2, S1], ?_, ?_⟩
  · intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> simp [S1, S2, length_finRangeFrom]
  · -- Round 1: Z1 ⊆ {1 .. w + 1} (vertex 0 is cleared)
    have hZ1 : ∀ v : Fin (w + 2), step (pathPower (w + 2) w) (fun _ => True) S1 v → v.val ≠ 0 := by
      rintro v ⟨u, _, hnot, hadj⟩ hv0
      simp only [pathPower, decide_eq_true_eq] at hadj
      have hu : ¬ (1 ≤ u.val ∧ u.val < 1 + (w - 1)) :=
        fun h => hnot ((mem_finRangeFrom_iff (h := by omega)).mpr h)
      omega
    -- Round 2: Z2 avoids {1, w + 1}
    have hZ2 : ∀ v : Fin (w + 2),
        step (pathPower (w + 2) w) (step (pathPower (w + 2) w) (fun _ => True) S1) S2 v →
        v.val ≠ 1 ∧ v.val ≠ w + 1 := by
      rintro v ⟨u, hu1, hnot, hadj⟩
      have hu0 := hZ1 u hu1
      simp only [pathPower, decide_eq_true_eq] at hadj
      have huS2 : ¬ (2 ≤ u.val ∧ u.val < 2 + (w - 1)) :=
        fun h => hnot ((mem_finRangeFrom_iff (h := by omega)).mpr h)
      omega
    -- Round 3: Z3 ⊆ {1 .. w - 1} = S1
    have hZ3 : ∀ v : Fin (w + 2),
        step (pathPower (w + 2) w)
          (step (pathPower (w + 2) w) (step (pathPower (w + 2) w) (fun _ => True) S1) S2) S2 v →
        v ∈ S1 := by
      rintro v ⟨u, hu2, hnot, hadj⟩
      have ⟨hu1, huw1⟩ := hZ2 u hu2
      simp only [pathPower, decide_eq_true_eq] at hadj
      have huS2 : ¬ (2 ≤ u.val ∧ u.val < 2 + (w - 1)) :=
        fun h => hnot ((mem_finRangeFrom_iff (h := by omega)).mpr h)
      have hu0 : u.val = 0 := by omega
      exact (mem_finRangeFrom_iff (h := by omega)).mpr (by omega)
    -- Round 4: Z4 = ∅
    intro v hv
    simp only [run] at hv
    rcases hv with ⟨u, hu3, hnot, _⟩
    exact hnot (hZ3 u hu3)

/-- For all ω ≥ 3 and all n ≤ ω + 2, `Wins (pathPower n ω) (ω - 1)`. -/
theorem pathPower_wins_le (n w : Nat) (hw : 3 ≤ w) (hn : n ≤ w + 2) :
    Wins (pathPower n w) (w - 1) := by
  refine wins_of_inj_adj_preserving (pathPower n w) (pathPower (w + 2) w) (w - 1)
    (fun u => ⟨u.val, by omega⟩) ?_ ?_ (pathPower_wins_exact w hw)
  · intro u v heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro u v hadj; exact hadj

/-- Exact 5-state closed invariant proving `¬ Wins (pathPower (w + 3) w) (w - 1)` for all ω ≥ 3. -/
theorem pathPower_not_wins_exact (w : Nat) (hw : 3 ≤ w) :
    ¬ Wins (pathPower (w + 3) w) (w - 1) := by
  let P : (Fin (w + 3) → Prop) → Prop := fun Z =>
    (∀ v : Fin (w + 3), Z v) ∨
    (∀ v : Fin (w + 3), v.val ≠ 0 → Z v) ∨
    (∀ v : Fin (w + 3), v.val ≠ 1 → Z v) ∨
    (∀ v : Fin (w + 3), v.val ≠ w + 1 → Z v) ∨
    (∀ v : Fin (w + 3), v.val ≠ w + 2 → Z v)
  apply not_wins_of_invariant (pathPower (w + 3) w) (w - 1) P
  · exact Or.inl (fun _ => trivial)
  · intro Z S hZ hS
    -- In every state of P, at least w + 2 vertices belong to Z, so ≥ 3 survive S.
    have h3 : ∃ a b c : Fin (w + 3),
        Z a ∧ Z b ∧ Z c ∧ a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      have extract3 : ∀ (L : List (Fin (w + 3))), Nodup L → L.length ≥ w + 2 →
          (∀ u ∈ L, Z u) →
          ∃ a b c : Fin (w + 3),
            Z a ∧ Z b ∧ Z c ∧ a ∉ S ∧ b ∉ S ∧ c ∉ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        intro L hnd hlen hL
        let F := L.filter (fun x => !decide (x ∈ S))
        have hFnd : Nodup F := nodup_filter _ hnd
        have hFlen : 3 ≤ F.length := by
          dsimp only [F]
          have := filter_not_mem_length_ge L S hnd
          omega
        rcases exists_three_of_nodup_length_ge_three hFnd hFlen with
          ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
        have ha' := List.mem_filter.mp ha
        have hb' := List.mem_filter.mp hb
        have hc' := List.mem_filter.mp hc
        refine ⟨a, b, c, hL a ha'.1, hL b hb'.1, hL c hc'.1, ?_, ?_, ?_, hab, hac, hbc⟩
        · intro hm; simp [hm] at ha'
        · intro hm; simp [hm] at hb'
        · intro hm; simp [hm] at hc'
      rcases hZ with hAll | hNo0 | hNo1 | hNow1 | hNow2
      · exact extract3 (finRangeFrom (w + 3) 0 (w + 3) (by omega))
          (nodup_finRangeFrom _ _ _ _) (by rw [length_finRangeFrom]; omega) (fun u _ => hAll u)
      · exact extract3 (finRangeFrom (w + 3) 1 (w + 2) (by omega))
          (nodup_finRangeFrom _ _ _ _) (by rw [length_finRangeFrom]; omega)
          (fun u hu => hNo0 u (by have := (mem_finRangeFrom_iff (h := by omega)).mp hu; omega))
      · let L := ⟨0, by omega⟩ :: finRangeFrom (w + 3) 2 (w + 1) (by omega)
        have hndL : Nodup L := by
          refine ⟨?_, nodup_finRangeFrom _ _ _ _⟩
          intro hm; have := (mem_finRangeFrom_iff (h := by omega)).mp hm; dsimp at this; omega
        exact extract3 L hndL (by simp [L, length_finRangeFrom]) (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | ht
          · exact hNo1 _ (by simp)
          · exact hNo1 u (by have := (mem_finRangeFrom_iff (h := by omega)).mp ht; omega))
      · let L := finRangeFrom (w + 3) 0 (w + 1) (by omega) ++ [⟨w + 2, by omega⟩]
        have hndL : Nodup L := by
          have : ∀ (M : List (Fin (w + 3))) (x : Fin (w + 3)), Nodup M → x ∉ M → Nodup (M ++ [x]) := by
            intro M x hM hx
            induction M with
            | nil => exact ⟨by simp, trivial⟩
            | cons y ys ih =>
              refine ⟨?_, ih hM.2 (fun h => hx (List.Mem.tail _ h))⟩
              intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hM.1 h1
              · simp at h2; subst h2; exact hx (List.Mem.head _)
          apply this _ _ (nodup_finRangeFrom _ _ _ _)
          intro hm; have := (mem_finRangeFrom_iff (h := by omega)).mp hm; dsimp at this; omega
        exact extract3 L hndL (by simp [L, length_finRangeFrom]) (by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact hNow1 u (by have := (mem_finRangeFrom_iff (h := by omega)).mp h1; omega)
          · simp at h2; subst h2; exact hNow1 _ (by dsimp; omega))
      · exact extract3 (finRangeFrom (w + 3) 0 (w + 2) (by omega))
          (nodup_finRangeFrom _ _ _ _) (by rw [length_finRangeFrom]; omega)
          (fun u hu => hNow2 u (by have := (mem_finRangeFrom_iff (h := by omega)).mp hu; omega))
    rcases h3 with ⟨a, b, c, hZa, hZb, hZc, haS, hbS, hcS, hab, hac, hbc⟩
    have hmid : ∀ v : Fin (w + 3), 2 ≤ v.val → v.val ≤ w → step (pathPower (w + 3) w) Z S v := by
      intro v hv1 hv2
      by_cases h1 : (pathPower (w + 3) w).adj a v = true
      · exact ⟨a, hZa, haS, h1⟩
      · by_cases h2 : (pathPower (w + 3) w).adj b v = true
        · exact ⟨b, hZb, hbS, h2⟩
        · refine ⟨c, hZc, hcS, ?_⟩
          simp only [pathPower, decide_eq_true_eq] at h1 h2 ⊢
          have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
          have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
          have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
          omega
    -- Check the 4 boundary vertices: at most one can fail to be hit by {a, b, c}.
    have hne_ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hne_ac : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hne_bc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    have hhit : ∀ v : Fin (w + 3),
        ((pathPower (w + 3) w).adj a v = true ∨
         (pathPower (w + 3) w).adj b v = true ∨
         (pathPower (w + 3) w).adj c v = true) →
        step (pathPower (w + 3) w) Z S v := by
      rintro v (h | h | h)
      · exact ⟨a, hZa, haS, h⟩
      · exact ⟨b, hZb, hbS, h⟩
      · exact ⟨c, hZc, hcS, h⟩
    by_cases h0 : step (pathPower (w + 3) w) Z S ⟨0, by omega⟩
    · by_cases h1 : step (pathPower (w + 3) w) Z S ⟨1, by omega⟩
      · by_cases hw1 : step (pathPower (w + 3) w) Z S ⟨w + 1, by omega⟩
        · by_cases hw2 : step (pathPower (w + 3) w) Z S ⟨w + 2, by omega⟩
          · refine Or.inl (fun v => ?_)
            by_cases hv0 : v.val = 0
            · exact (show ⟨0, by omega⟩ = v from Fin.ext hv0.symm) ▸ h0
            · by_cases hv1 : v.val = 1
              · exact (show ⟨1, by omega⟩ = v from Fin.ext hv1.symm) ▸ h1
              · by_cases hvw1 : v.val = w + 1
                · exact (show ⟨w + 1, by omega⟩ = v from Fin.ext hvw1.symm) ▸ hw1
                · by_cases hvw2 : v.val = w + 2
                  · exact (show ⟨w + 2, by omega⟩ = v from Fin.ext hvw2.symm) ▸ hw2
                  · exact hmid v (by omega) (by omega)
          · refine Or.inr (Or.inr (Or.inr (Or.inr (fun v hne => ?_))))
            by_cases hv0 : v.val = 0
            · exact (show ⟨0, by omega⟩ = v from Fin.ext hv0.symm) ▸ h0
            · by_cases hv1 : v.val = 1
              · exact (show ⟨1, by omega⟩ = v from Fin.ext hv1.symm) ▸ h1
              · by_cases hvw1 : v.val = w + 1
                · exact (show ⟨w + 1, by omega⟩ = v from Fin.ext hvw1.symm) ▸ hw1
                · exact hmid v (by omega) (by omega)
        · -- hw1 failed, so hw2 must hold
          have hw2 : step (pathPower (w + 3) w) Z S ⟨w + 2, by omega⟩ := by
            apply hhit
            exact Classical.byContradiction (fun hno => by
              have hno1 : ¬ ((pathPower (w + 3) w).adj a ⟨w + 1, by omega⟩ = true ∨
                             (pathPower (w + 3) w).adj b ⟨w + 1, by omega⟩ = true ∨
                             (pathPower (w + 3) w).adj c ⟨w + 1, by omega⟩ = true) :=
                fun h => hw1 (hhit _ h)
              simp only [pathPower, decide_eq_true_eq] at hno hno1
              omega)
          refine Or.inr (Or.inr (Or.inr (Or.inl (fun v hne => ?_))))
          by_cases hv0 : v.val = 0
          · exact (show ⟨0, by omega⟩ = v from Fin.ext hv0.symm) ▸ h0
          · by_cases hv1 : v.val = 1
            · exact (show ⟨1, by omega⟩ = v from Fin.ext hv1.symm) ▸ h1
            · by_cases hvw2 : v.val = w + 2
              · exact (show ⟨w + 2, by omega⟩ = v from Fin.ext hvw2.symm) ▸ hw2
              · exact hmid v (by omega) (by omega)
      · -- h1 failed, so hw1 and hw2 both hold
        have hno1 : ¬ ((pathPower (w + 3) w).adj a ⟨1, by omega⟩ = true ∨
                       (pathPower (w + 3) w).adj b ⟨1, by omega⟩ = true ∨
                       (pathPower (w + 3) w).adj c ⟨1, by omega⟩ = true) :=
          fun h => h1 (hhit _ h)
        have hw1 : step (pathPower (w + 3) w) Z S ⟨w + 1, by omega⟩ := by
          apply hhit; exact Classical.byContradiction (fun hno => by
            simp only [pathPower, decide_eq_true_eq] at hno hno1; omega)
        have hw2 : step (pathPower (w + 3) w) Z S ⟨w + 2, by omega⟩ := by
          apply hhit; exact Classical.byContradiction (fun hno => by
            simp only [pathPower, decide_eq_true_eq] at hno hno1; omega)
        refine Or.inr (Or.inr (Or.inl (fun v hne => ?_)))
        by_cases hv0 : v.val = 0
        · exact (show ⟨0, by omega⟩ = v from Fin.ext hv0.symm) ▸ h0
        · by_cases hvw1 : v.val = w + 1
          · exact (show ⟨w + 1, by omega⟩ = v from Fin.ext hvw1.symm) ▸ hw1
          · by_cases hvw2 : v.val = w + 2
            · exact (show ⟨w + 2, by omega⟩ = v from Fin.ext hvw2.symm) ▸ hw2
            · exact hmid v (by omega) (by omega)
    · -- h0 failed, so h1, hw1, hw2 all hold
      have hno0 : ¬ ((pathPower (w + 3) w).adj a ⟨0, by omega⟩ = true ∨
                     (pathPower (w + 3) w).adj b ⟨0, by omega⟩ = true ∨
                     (pathPower (w + 3) w).adj c ⟨0, by omega⟩ = true) :=
        fun h => h0 (hhit _ h)
      have h1 : step (pathPower (w + 3) w) Z S ⟨1, by omega⟩ := by
        apply hhit; exact Classical.byContradiction (fun hno => by
          simp only [pathPower, decide_eq_true_eq] at hno hno0; omega)
      have hw1 : step (pathPower (w + 3) w) Z S ⟨w + 1, by omega⟩ := by
        apply hhit; exact Classical.byContradiction (fun hno => by
          simp only [pathPower, decide_eq_true_eq] at hno hno0; omega)
      have hw2 : step (pathPower (w + 3) w) Z S ⟨w + 2, by omega⟩ := by
        apply hhit; exact Classical.byContradiction (fun hno => by
          simp only [pathPower, decide_eq_true_eq] at hno hno0; omega)
      refine Or.inr (Or.inl (fun v hne => ?_))
      by_cases hv1 : v.val = 1
      · exact (show ⟨1, by omega⟩ = v from Fin.ext hv1.symm) ▸ h1
      · by_cases hvw1 : v.val = w + 1
        · exact (show ⟨w + 1, by omega⟩ = v from Fin.ext hvw1.symm) ▸ hw1
        · by_cases hvw2 : v.val = w + 2
          · exact (show ⟨w + 2, by omega⟩ = v from Fin.ext hvw2.symm) ▸ hw2
          · exact hmid v (by omega) (by omega)
  · intro Z hZ
    rcases hZ with h | h | h | h | h
    · exact ⟨⟨2, by omega⟩, h _⟩
    · exact ⟨⟨2, by omega⟩, h _ (by dsimp; omega)⟩
    · exact ⟨⟨2, by omega⟩, h _ (by dsimp; omega)⟩
    · exact ⟨⟨2, by omega⟩, h _ (by dsimp; omega)⟩
    · exact ⟨⟨2, by omega⟩, h _ (by dsimp; omega)⟩

/-- For all ω ≥ 3 and all n ≥ ω + 3, `¬ Wins (pathPower n ω) (ω - 1)`. -/
theorem pathPower_not_wins_ge (n w : Nat) (hw : 3 ≤ w) (hn : w + 3 ≤ n) :
    ¬ Wins (pathPower n w) (w - 1) := by
  intro hWin
  apply pathPower_not_wins_exact w hw
  refine wins_of_inj_adj_preserving (pathPower (w + 3) w) (pathPower n w) (w - 1)
    (fun u => ⟨u.val, by omega⟩) ?_ ?_ hWin
  · intro u v heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro u v hadj; exact hadj

/-- Exact 3-state monotone invariant proving `¬ MonotoneWins (pathPower (w + 2) w) (w - 1)`
    for all ω ≥ 3 (hence h = ω - 1 < ω = mh at n = ω + 2). -/
theorem pathPower_not_monotoneWins (w : Nat) (hw : 3 ≤ w) :
    ¬ MonotoneWins (pathPower (w + 2) w) (w - 1) := by
  let P : (Fin (w + 2) → Prop) → Prop := fun Z =>
    (∀ v : Fin (w + 2), Z v) ∨
    (∀ v : Fin (w + 2), v.val ≠ 0 → Z v) ∨
    (∀ v : Fin (w + 2), v.val ≠ w + 1 → Z v)
  apply not_monotoneWins_of_invariant (pathPower (w + 2) w) (w - 1) P
  · exact Or.inl (fun _ => trivial)
  · intro Z S hZ hS hmono
    -- Case split on whether all of Z holds, or Z 0 is false, or Z (w + 1) is false.
    by_cases hAll : ∀ v : Fin (w + 2), Z v
    · -- From full V, at least 3 vertices survive S, so at most one of {0, w + 1} fails.
      let allV := finRangeFrom (w + 2) 0 (w + 2) (by omega)
      let F := allV.filter (fun x => !decide (x ∈ S))
      have hndAll : Nodup allV := nodup_finRangeFrom _ _ _ _
      have hFnd : Nodup F := nodup_filter _ hndAll
      have hFlen : 3 ≤ F.length := by
        dsimp only [F]
        have := filter_not_mem_length_ge allV S hndAll
        rw [length_finRangeFrom] at this
        omega
      rcases exists_three_of_nodup_length_ge_three hFnd hFlen with
        ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
      have haS : a ∉ S := fun hm => by have := (List.mem_filter.mp ha).2; simp [hm] at this
      have hbS : b ∉ S := fun hm => by have := (List.mem_filter.mp hb).2; simp [hm] at this
      have hcS : c ∉ S := fun hm => by have := (List.mem_filter.mp hc).2; simp [hm] at this
      have hne_ab : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hne_ac : a.val ≠ c.val := fun h => hac (Fin.ext h)
      have hne_bc : b.val ≠ c.val := fun h => hbc (Fin.ext h)
      have hhit : ∀ v : Fin (w + 2),
          ((pathPower (w + 2) w).adj a v = true ∨
           (pathPower (w + 2) w).adj b v = true ∨
           (pathPower (w + 2) w).adj c v = true) →
          step (pathPower (w + 2) w) Z S v := by
        rintro v (h | h | h)
        · exact ⟨a, hAll a, haS, h⟩
        · exact ⟨b, hAll b, hbS, h⟩
        · exact ⟨c, hAll c, hcS, h⟩
      have hmid : ∀ v : Fin (w + 2), 1 ≤ v.val → v.val ≤ w → step (pathPower (w + 2) w) Z S v := by
        intro v hv1 hv2
        apply hhit; exact Classical.byContradiction (fun hno => by
          simp only [pathPower, decide_eq_true_eq] at hno; omega)
      by_cases h0 : step (pathPower (w + 2) w) Z S ⟨0, by omega⟩
      · by_cases hw1 : step (pathPower (w + 2) w) Z S ⟨w + 1, by omega⟩
        · refine Or.inl (fun v => ?_)
          by_cases hv0 : v.val = 0
          · exact (show ⟨0, by omega⟩ = v from Fin.ext hv0.symm) ▸ h0
          · by_cases hvw1 : v.val = w + 1
            · exact (show ⟨w + 1, by omega⟩ = v from Fin.ext hvw1.symm) ▸ hw1
            · exact hmid v (by omega) (by omega)
        · refine Or.inr (Or.inr (fun v hne => ?_))
          by_cases hv0 : v.val = 0
          · exact (show ⟨0, by omega⟩ = v from Fin.ext hv0.symm) ▸ h0
          · exact hmid v (by omega) (by omega)
      · have hw1 : step (pathPower (w + 2) w) Z S ⟨w + 1, by omega⟩ := by
          apply hhit; exact Classical.byContradiction (fun hno => by
            have hno0 : ¬ ((pathPower (w + 2) w).adj a ⟨0, by omega⟩ = true ∨
                           (pathPower (w + 2) w).adj b ⟨0, by omega⟩ = true ∨
                           (pathPower (w + 2) w).adj c ⟨0, by omega⟩ = true) :=
              fun h => h0 (hhit _ h)
            simp only [pathPower, decide_eq_true_eq] at hno hno0; omega)
        refine Or.inr (Or.inl (fun v hne => ?_))
        by_cases hvw1 : v.val = w + 1
        · exact (show ⟨w + 1, by omega⟩ = v from Fin.ext hvw1.symm) ▸ hw1
        · exact hmid v (by omega) (by omega)
    · -- Not all of Z holds, so either Z 0 is false (case 2) or Z (w + 1) is false (case 3).
      rcases hZ with hT | hNo0 | hNoW1
      · exact absurd hT hAll
      · have hZ0false : ¬ Z ⟨0, by omega⟩ := by
          intro hz0; apply hAll; intro v
          by_cases hv0 : v.val = 0
          · exact (show ⟨0, by omega⟩ = v from Fin.ext hv0.symm) ▸ hz0
          · exact hNo0 v hv0
        -- Monotonicity forces all w - 1 neighbors {1 .. w - 1} of 0 into S.
        let N0 := finRangeFrom (w + 2) 1 (w - 1) (by omega)
        have hsub : ∀ u ∈ N0, u ∈ S := by
          intro u hu
          have hrange := (mem_finRangeFrom_iff (h := by omega)).mp hu
          exact Classical.byContradiction (fun hnot => by
            have hstep0 : step (pathPower (w + 2) w) Z S ⟨0, by omega⟩ := by
              refine ⟨u, hNo0 u (by omega), hnot, ?_⟩
              simp only [pathPower, decide_eq_true_eq]; omega
            exact hZ0false (hmono _ hstep0))
        have hndN0 : Nodup N0 := nodup_finRangeFrom _ _ _ _
        have hlenN0 : S.length ≤ N0.length := by rw [length_finRangeFrom]; exact hS
        have hw_notS : ⟨w, by omega⟩ ∉ S :=
          not_mem_of_subset_eq_len hndN0 hsub hlenN0 (fun hm => by
            have := (mem_finRangeFrom_iff (h := by omega)).mp hm; dsimp at this; omega)
        have hw1_notS : ⟨w + 1, by omega⟩ ∉ S :=
          not_mem_of_subset_eq_len hndN0 hsub hlenN0 (fun hm => by
            have := (mem_finRangeFrom_iff (h := by omega)).mp hm; dsimp at this; omega)
        refine Or.inr (Or.inl (fun v hne => ?_))
        by_cases hvw : v.val = w
        · refine ⟨⟨w + 1, by omega⟩, hNo0 _ (by dsimp; omega), hw1_notS, ?_⟩
          simp only [pathPower, decide_eq_true_eq]; omega
        · refine ⟨⟨w, by omega⟩, hNo0 _ (by dsimp; omega), hw_notS, ?_⟩
          simp only [pathPower, decide_eq_true_eq]; omega
      · have hZW1false : ¬ Z ⟨w + 1, by omega⟩ := by
          intro hzw; apply hAll; intro v
          by_cases hv : v.val = w + 1
          · exact (show ⟨w + 1, by omega⟩ = v from Fin.ext hv.symm) ▸ hzw
          · exact hNoW1 v hv
        -- Monotonicity forces all w - 1 neighbors {2 .. w} of w + 1 into S.
        let NW1 := finRangeFrom (w + 2) 2 (w - 1) (by omega)
        have hsub : ∀ u ∈ NW1, u ∈ S := by
          intro u hu
          have hrange := (mem_finRangeFrom_iff (h := by omega)).mp hu
          exact Classical.byContradiction (fun hnot => by
            have hstepW1 : step (pathPower (w + 2) w) Z S ⟨w + 1, by omega⟩ := by
              refine ⟨u, hNoW1 u (by omega), hnot, ?_⟩
              simp only [pathPower, decide_eq_true_eq]; omega
            exact hZW1false (hmono _ hstepW1))
        have hndNW1 : Nodup NW1 := nodup_finRangeFrom _ _ _ _
        have hlenNW1 : S.length ≤ NW1.length := by rw [length_finRangeFrom]; exact hS
        have h0_notS : ⟨0, by omega⟩ ∉ S :=
          not_mem_of_subset_eq_len hndNW1 hsub hlenNW1 (fun hm => by
            have := (mem_finRangeFrom_iff (h := by omega)).mp hm; dsimp at this; omega)
        have h1_notS : ⟨1, by omega⟩ ∉ S :=
          not_mem_of_subset_eq_len hndNW1 hsub hlenNW1 (fun hm => by
            have := (mem_finRangeFrom_iff (h := by omega)).mp hm; dsimp at this; omega)
        refine Or.inr (Or.inr (fun v hne => ?_))
        by_cases hv1 : v.val = 1
        · refine ⟨⟨0, by omega⟩, hNoW1 _ (by dsimp; omega), h0_notS, ?_⟩
          simp only [pathPower, decide_eq_true_eq]; omega
        · refine ⟨⟨1, by omega⟩, hNoW1 _ (by dsimp; omega), h1_notS, ?_⟩
          simp only [pathPower, decide_eq_true_eq]; omega
  · intro Z hZ
    rcases hZ with h | h | h
    · exact ⟨⟨1, by omega⟩, h _⟩
    · exact ⟨⟨1, by omega⟩, h _ (by dsimp; omega)⟩
    · exact ⟨⟨1, by omega⟩, h _ (by dsimp; omega)⟩

theorem pathPower_phase_transition (w : Nat) (hw : 3 ≤ w) :
    (∀ n, IsUnitIntervalGraph (pathPower n w)) ∧
    (∀ n, n ≤ w + 2 → Wins (pathPower n w) (w - 1)) ∧
    (∀ n, w + 3 ≤ n → ¬ Wins (pathPower n w) (w - 1)) ∧
    ¬ MonotoneWins (pathPower (w + 2) w) (w - 1) :=
  ⟨fun n => pathPower_isUnitInterval n w,
   fun n hn => pathPower_wins_le n w hw hn,
   fun n hn => pathPower_not_wins_ge n w hw hn,
   pathPower_not_monotoneWins w hw⟩

/-! ## Section 3: Theorem 2 — Split Interval Graphs Always Satisfy h(G) ≤ |C| - 1 -/

/-- Helper: every nonempty list has an element minimizing a `Nat`-valued key. -/
theorem exists_min_of_nonempty {α : Type} (f : α → Nat) :
    ∀ {L : List α}, L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, f x ≤ f y
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
  | x :: y :: rest, _ => by
      rcases exists_min_of_nonempty f (L := y :: rest) (by simp) with ⟨m, hm, hmin⟩
      by_cases hxm : f x ≤ f m
      · refine ⟨x, List.Mem.head _, fun z hz => ?_⟩
        cases hz with
        | head => exact Nat.le_refl _
        | tail _ hzt => exact Nat.le_trans hxm (hmin z hzt)
      · refine ⟨m, List.Mem.tail _ hm, fun z hz => ?_⟩
        cases hz with
        | head => omega
        | tail _ hzt => exact hmin z hzt

/-- Helper: every nonempty list has an element maximizing a `Nat`-valued key. -/
theorem exists_max_of_nonempty {α : Type} (f : α → Nat) :
    ∀ {L : List α}, L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.Mem.head _, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
  | x :: y :: rest, _ => by
      rcases exists_max_of_nonempty f (L := y :: rest) (by simp) with ⟨m, hm, hmax⟩
      by_cases hmx : f m ≤ f x
      · refine ⟨x, List.Mem.head _, fun z hz => ?_⟩
        cases hz with
        | head => exact Nat.le_refl _
        | tail _ hzt => exact Nat.le_trans (hmax z hzt) hmx
      · refine ⟨m, List.Mem.tail _ hm, fun z hz => ?_⟩
        cases hz with
        | head => omega
        | tail _ hzt => exact hmax z hzt

/-- Helly Intersection Lemma for split interval graphs: in any interval graph with
    a maximal clique `C` (`|C| ≥ 2`), there exist two distinct vertices `x, y ∈ C`
    sharing no common neighbor outside `C`. -/
theorem split_interval_helly_pair {n : Nat} (G : SGraph n)
    (hInt : IsIntervalGraph G)
    (C : List (Fin n)) (hnd : Nodup C) (hC2 : 2 ≤ C.length)
    (hClique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.adj u v = true)
    (hMax : ∀ z : Fin n, z ∉ C → ∃ u ∈ C, G.adj z u = false) :
    ∃ x y, x ∈ C ∧ y ∈ C ∧ x ≠ y ∧
      ∀ z : Fin n, z ∉ C → ¬ (G.adj z x = true ∧ G.adj z y = true) := by
  rcases hInt with ⟨I, hIvalid, hIadj⟩
  have hne : C ≠ [] := by intro h; subst h; simp at hC2
  rcases exists_min_of_nonempty (fun u => (I u).2) hne with ⟨x, hxC, hxmin⟩
  rcases exists_max_of_nonempty (fun u => (I u).1) hne with ⟨y, hyC, hymax⟩
  by_cases hxy : x = y
  · -- Then I x ⊆ I u for every u ∈ C, so x has no neighbor outside C at all!
    subst hxy
    rcases exists_two_of_nodup_length_ge_two hnd hC2 with ⟨a, b, haC, hbC, hab⟩
    let y' := if a = x then b else a
    have hy'C : y' ∈ C := by by_cases h : a = x <;> simp [y', h, haC, hbC]
    have hxy' : x ≠ y' := by
      by_cases h : a = x
      · simp [y', h]; intro heq; exact hab (h.trans heq)
      · simp [y', h]; exact fun heq => h heq.symm
    refine ⟨x, y', hxC, hy'C, hxy', ?_⟩
    rintro z hzC ⟨hzx, _⟩
    have hzx' := (hIadj z x).mp hzx
    rcases hMax z hzC with ⟨u, huC, hzu⟩
    have hzu_true : G.adj z u = true := by
      apply (hIadj z u).mpr
      refine ⟨fun heq => hzC (heq ▸ huC), ?_, ?_⟩
      · exact Nat.le_trans hzx'.2.1 (hxmin u huC)
      · exact Nat.le_trans (hymax u huC) hzx'.2.2
    rw [hzu_true] at hzu
    cases hzu
  · refine ⟨x, y, hxC, hyC, hxy, ?_⟩
    rintro z hzC ⟨hzx, hzy⟩
    have hzx' := (hIadj z x).mp hzx
    have hzy' := (hIadj z y).mp hzy
    rcases hMax z hzC with ⟨u, huC, hzu⟩
    have hzu_true : G.adj z u = true := by
      apply (hIadj z u).mpr
      refine ⟨fun heq => hzC (heq ▸ huC), ?_, ?_⟩
      · exact Nat.le_trans hzx'.2.1 (hxmin u huC)
      · exact Nat.le_trans (hymax u huC) hzy'.2.2
    rw [hzu_true] at hzu
    cases hzu

/-- Theorem 2: Every split interval graph (interval graph with a maximal clique `C`,
    `|C| ≥ 2`, whose complement is an independent set) satisfies `Wins G (|C| - 1)`
    via the universal 4-round strategy `[C \ {x}, C \ {y}, C \ {y}, C \ {x}]`. -/
theorem split_interval_wins_clique_sub_one {n : Nat} (G : SGraph n)
    (hInt : IsIntervalGraph G)
    (C : List (Fin n)) (hnd : Nodup C) (hC2 : 2 ≤ C.length)
    (hClique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.adj u v = true)
    (hMax : ∀ z : Fin n, z ∉ C → ∃ u ∈ C, G.adj z u = false)
    (hInd : ∀ u v : Fin n, u ∉ C → v ∉ C → G.adj u v = false) :
    Wins G (C.length - 1) := by
  rcases split_interval_helly_pair G hInt C hnd hC2 hClique hMax with
    ⟨x, y, hxC, hyC, hxy, hNoCommon⟩
  let Sx := C.erase x
  let Sy := C.erase y
  have hSxLen : Sx.length = C.length - 1 := by
    dsimp only [Sx]; have := length_erase_of_mem hxC; omega
  have hSyLen : Sy.length = C.length - 1 := by
    dsimp only [Sy]; have := length_erase_of_mem hyC; omega
  refine ⟨[Sx, Sy, Sy, Sx], ?_, ?_⟩
  · intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> omega
  · -- Round 1 (Sx): Z1 ⊆ C ∪ N_Ind(x)
    have hZ1 : ∀ v : Fin n, step G (fun _ => True) Sx v → v ∈ C ∨ G.adj v x = true := by
      rintro v ⟨u, _, huNot, huv⟩
      by_cases hvC : v ∈ C
      · exact Or.inl hvC
      · right
        by_cases huC : u ∈ C
        · have hux : u = x := Classical.byContradiction (fun hne =>
            huNot (mem_erase_of_ne hne huC))
          subst hux
          rw [G.symm]; exact huv
        · have hfalse := hInd u v huC hvC
          rw [huv] at hfalse; cases hfalse
    -- Round 2 (Sy): Z2 ⊆ (C \ {y}) ∪ N_Ind(y)
    have hZ2 : ∀ v : Fin n,
        step G (step G (fun _ => True) Sx) Sy v →
        (v ∈ C ∧ v ≠ y) ∨ (v ∉ C ∧ G.adj v y = true) := by
      rintro v ⟨u, hu1, huNot, huv⟩
      have huSpec : u = y ∨ (u ∉ C ∧ G.adj u x = true) := by
        by_cases huC : u ∈ C
        · left
          exact Classical.byContradiction (fun hne =>
            huNot (mem_erase_of_ne hne huC))
        · right
          rcases hZ1 u hu1 with h | h
          · exact absurd h huC
          · exact ⟨huC, h⟩
      by_cases hvC : v ∈ C
      · left
        refine ⟨hvC, ?_⟩
        intro hvy; subst hvy
        rcases huSpec with rfl | ⟨huNotC, hux⟩
        · rw [G.loopless] at huv; cases huv
        · exact hNoCommon u huNotC ⟨hux, huv⟩
      · right
        refine ⟨hvC, ?_⟩
        rcases huSpec with rfl | ⟨huNotC, _⟩
        · rw [G.symm]; exact huv
        · have hfalse := hInd u v huNotC hvC
          rw [huv] at hfalse; cases hfalse
    -- Round 3 (Sy): Z3 ⊆ C \ {x} = Sx
    have hZ3 : ∀ v : Fin n,
        step G (step G (step G (fun _ => True) Sx) Sy) Sy v →
        v ∈ Sx := by
      rintro v ⟨u, hu2, huNot, huv⟩
      have huIndY : u ∉ C ∧ G.adj u y = true := by
        rcases hZ2 u hu2 with ⟨huC, huy⟩ | h
        · exact absurd (mem_erase_of_ne huy huC) huNot
        · exact h
      have hvC : v ∈ C := Classical.byContradiction (fun hvNotC => by
        have hfalse := hInd u v huIndY.1 hvNotC
        rw [huv] at hfalse; cases hfalse)
      have hvx : v ≠ x := by
        intro hvx'; subst hvx'
        exact hNoCommon u huIndY.1 ⟨huv, huIndY.2⟩
      exact mem_erase_of_ne hvx hvC
    -- Round 4 (Sx): Z4 = ∅
    intro v hv
    simp only [run] at hv
    rcases hv with ⟨u, hu3, huNot, _⟩
    exact huNot (hZ3 u hu3)

/-! ## Section 4: Theorem 3 — Universal Light-Cone Family F₁(ω; a, b) (All ω ≥ 3) -/

/-- Vertex count of F₁(ω; a, b) := P_a - P_{ω+2}^{ω-1} - P_b - K_ω. -/
abbrev f1N (w a b : Nat) : Nat := a + b + 2 * w + 1

/-- Explicit integer unit-interval left endpoints (common length `L = 2 * w`) for F₁(ω; a, b). -/
def f1Coord (w a b : Nat) (v : Nat) : Nat :=
  let r0 := a + w + 1
  let c := r0 + b
  if v ≤ a then
    2 * w * v
  else if v = a + 1 then
    2 * w * a + 1
  else if v < a + w then
    2 * w * a + w + (v - a) - 1
  else if v = a + w then
    2 * w * a + 2 * w + 1
  else if v ≤ c then
    2 * w * a + 3 * w + 1 + 2 * w * (v - r0)
  else
    2 * w * a + 3 * w + 1 + 2 * w * b + w + (v - c)

/-- Adjacency predicate for F₁(ω; a, b) = P_a - P_{ω+2}^{ω-1} - P_b - K_ω. -/
def f1AdjBool (w a b u v : Nat) : Bool :=
  let r0 := a + w + 1
  let c := r0 + b
  decide (
    u ≠ v ∧ (
      -- Left tail P_a: edges (i, i + 1) for 0 ≤ i < a
      (u ≤ a ∧ v ≤ a ∧ (u + 1 = v ∨ v + 1 = u)) ∨
      -- Core P_{ω+2}^{ω-1} on [a .. a + w + 1]
      (a ≤ u ∧ u ≤ r0 ∧ a ≤ v ∧ v ≤ r0 ∧ u ≤ v + (w - 1) ∧ v ≤ u + (w - 1)) ∨
      -- Right bridge P_b on [r0 .. c]
      (r0 ≤ u ∧ u ≤ c ∧ r0 ≤ v ∧ v ≤ c ∧ (u + 1 = v ∨ v + 1 = u)) ∨
      -- Right clique K_ω on [c .. c + w - 1]
      (c ≤ u ∧ c ≤ v)
    )
  )

def F1 (w a b : Nat) : SGraph (f1N w a b) where
  adj u v := f1AdjBool w a b u.val v.val
  symm u v := by
    simp only [f1AdjBool]
    by_cases h :
      u.val ≠ v.val ∧ (
        (u.val ≤ a ∧ v.val ≤ a ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (a ≤ u.val ∧ u.val ≤ a + w + 1 ∧ a ≤ v.val ∧ v.val ≤ a + w + 1 ∧
          u.val ≤ v.val + (w - 1) ∧ v.val ≤ u.val + (w - 1)) ∨
        (a + w + 1 ≤ u.val ∧ u.val ≤ a + w + 1 + b ∧ a + w + 1 ≤ v.val ∧ v.val ≤ a + w + 1 + b ∧
          (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (a + w + 1 + b ≤ u.val ∧ a + w + 1 + b ≤ v.val))
    · have h' :
        v.val ≠ u.val ∧ (
          (v.val ≤ a ∧ u.val ≤ a ∧ (v.val + 1 = u.val ∨ u.val + 1 = v.val)) ∨
          (a ≤ v.val ∧ v.val ≤ a + w + 1 ∧ a ≤ u.val ∧ u.val ≤ a + w + 1 ∧
            v.val ≤ u.val + (w - 1) ∧ u.val ≤ v.val + (w - 1)) ∨
          (a + w + 1 ≤ v.val ∧ v.val ≤ a + w + 1 + b ∧ a + w + 1 ≤ u.val ∧ u.val ≤ a + w + 1 + b ∧
            (v.val + 1 = u.val ∨ u.val + 1 = v.val)) ∨
          (a + w + 1 + b ≤ v.val ∧ a + w + 1 + b ≤ u.val)) := by omega
      simp [h, h']
    · have h' : ¬ (
        v.val ≠ u.val ∧ (
          (v.val ≤ a ∧ u.val ≤ a ∧ (v.val + 1 = u.val ∨ u.val + 1 = v.val)) ∨
          (a ≤ v.val ∧ v.val ≤ a + w + 1 ∧ a ≤ u.val ∧ u.val ≤ a + w + 1 ∧
            v.val ≤ u.val + (w - 1) ∧ u.val ≤ v.val + (w - 1)) ∨
          (a + w + 1 ≤ v.val ∧ v.val ≤ a + w + 1 + b ∧ a + w + 1 ≤ u.val ∧ u.val ≤ a + w + 1 + b ∧
            (v.val + 1 = u.val ∨ u.val + 1 = v.val)) ∨
          (a + w + 1 + b ≤ v.val ∧ a + w + 1 + b ≤ u.val))) := by omega
      simp [h, h']
  loopless u := by simp [f1AdjBool]

/-- Helper: linear multiplication difference identities for `omega` on `2 * w * k`. -/
theorem mul_step_ge {m p q : Nat} (h : p + 1 ≤ q) : m * p + m ≤ m * q := by
  calc m * p + m = m * (p + 1) := by rw [Nat.mul_succ]
    _ ≤ m * q := Nat.mul_le_mul_left m h

theorem mul_step2_ge {m p q : Nat} (h : p + 2 ≤ q) : m * p + 2 * m ≤ m * q := by
  calc m * p + 2 * m = m * (p + 2) := by rw [Nat.mul_add, Nat.mul_comm m 2]
    _ ≤ m * q := Nat.mul_le_mul_left m h

/-- Every F₁(ω; a, b) with ω ≥ 3 is a genuine unit interval graph (explicit length `2 * ω`). -/
theorem F1_isUnitInterval (w a b : Nat) (hw : 3 ≤ w) :
    IsUnitIntervalGraph (F1 w a b) := by
  refine ⟨2 * w, fun u => f1Coord w a b u.val, ?_⟩
  intro u v
  suffices hOrd : ∀ x y : Fin (f1N w a b), x.val ≤ y.val →
      ((F1 w a b).adj x y = true ↔
        x ≠ y ∧ f1Coord w a b x.val ≤ f1Coord w a b y.val + 2 * w ∧
        f1Coord w a b y.val ≤ f1Coord w a b x.val + 2 * w) by
    by_cases hle : u.val ≤ v.val
    · exact hOrd u v hle
    · rw [(F1 w a b).symm u v, hOrd v u (by omega)]
      constructor
      · rintro ⟨hne, h1, h2⟩; exact ⟨hne.symm, h2, h1⟩
      · rintro ⟨hne, h1, h2⟩; exact ⟨hne.symm, h2, h1⟩
  intro x y hxy
  have hxLt := x.isLt
  have hyLt := y.isLt
  have hne_iff : x ≠ y ↔ x.val ≠ y.val :=
    ⟨fun h hv => h (Fin.ext hv), fun h hv => h (congrArg Fin.val hv)⟩
  simp only [F1, f1AdjBool, f1N, decide_eq_true_eq, hne_iff] at *
  -- Provide key linear bounds on `2 * w * _` for omega
  have hL_xy : x.val ≤ y.val → 2 * w * x.val ≤ 2 * w * y.val := fun h => Nat.mul_le_mul_left (2 * w) h
  have hL_xa : x.val ≤ a → 2 * w * x.val ≤ 2 * w * a := fun h => Nat.mul_le_mul_left (2 * w) h
  have hL_xa1 : x.val + 1 ≤ a → 2 * w * x.val + 2 * w ≤ 2 * w * a := fun h => mul_step_ge h
  have hL_xy1 : x.val + 1 ≤ y.val → 2 * w * x.val + 2 * w ≤ 2 * w * y.val := fun h => mul_step_ge h
  have hL_xy2 : x.val + 2 ≤ y.val → 2 * w * x.val + 2 * (2 * w) ≤ 2 * w * y.val := fun h => mul_step2_ge h
  have hR_le : ∀ p q, p ≤ q → 2 * w * p ≤ 2 * w * q := fun _ _ h => Nat.mul_le_mul_left (2 * w) h
  have hR_1 : ∀ p q, p + 1 ≤ q → 2 * w * p + 2 * w ≤ 2 * w * q := fun _ _ h => mul_step_ge h
  have hR_2 : ∀ p q, p + 2 ≤ q → 2 * w * p + 2 * (2 * w) ≤ 2 * w * q := fun _ _ h => mul_step2_ge h
  have hR_eq1 : ∀ p, 2 * w * (p + 1) = 2 * w * p + 2 * w := fun p => Nat.mul_succ (2 * w) p
  -- Split x and y by region (6 regions, 21 ordered pairs x ≤ y)
  simp only [f1Coord]
  by_cases hx1 : x.val ≤ a
  · simp only [hx1, ↓reduceIte]
    by_cases hy1 : y.val ≤ a
    · simp only [hy1, ↓reduceIte]
      have hle := hL_xy hxy
      by_cases h1 : x.val + 1 = y.val
      · have hmul : 2 * w * y.val = 2 * w * x.val + 2 * w := by rw [← h1, Nat.mul_succ]
        exact iff_of_true ⟨by omega, Or.inl ⟨trivial, trivial, Or.inl h1⟩⟩ (by omega)
      · by_cases h0 : x.val = y.val
        · omega
        · have h2 := hL_xy2 (by omega)
          omega
    · simp only [hy1, ↓reduceIte]
      by_cases hxa : x.val = a
      · have hxa_eq : 2 * w * x.val = 2 * w * a := by rw [hxa]
        by_cases hy2 : y.val = a + 1
        · simp only [hy2, ↓reduceIte]; omega
        · simp only [hy2, ↓reduceIte]
          by_cases hy3 : y.val < a + w
          · simp only [hy3, ↓reduceIte]; omega
          · simp only [hy3, ↓reduceIte]
            by_cases hy4 : y.val = a + w
            · simp only [hy4, ↓reduceIte]; omega
            · simp only [hy4, ↓reduceIte]
              by_cases hy5 : y.val ≤ a + w + 1 + b
              · simp only [hy5, ↓reduceIte]; omega
              · simp only [hy5, ↓reduceIte]; omega
      · have hxa1 := hL_xa1 (by omega)
        by_cases hy2 : y.val = a + 1
        · simp only [hy2, ↓reduceIte]; omega
        · simp only [hy2, ↓reduceIte]
          by_cases hy3 : y.val < a + w
          · simp only [hy3, ↓reduceIte]; omega
          · simp only [hy3, ↓reduceIte]
            by_cases hy4 : y.val = a + w
            · simp only [hy4, ↓reduceIte]; omega
            · simp only [hy4, ↓reduceIte]
              by_cases hy5 : y.val ≤ a + w + 1 + b
              · simp only [hy5, ↓reduceIte]; omega
              · simp only [hy5, ↓reduceIte]; omega
  · simp only [hx1, ↓reduceIte]
    have hy1 : ¬ y.val ≤ a := by omega
    simp only [hy1, ↓reduceIte]
    by_cases hx2 : x.val = a + 1
    · simp only [hx2, ↓reduceIte]
      by_cases hy2 : y.val = a + 1
      · simp only [hy2, ↓reduceIte]; omega
      · simp only [hy2, ↓reduceIte]
        by_cases hy3 : y.val < a + w
        · simp only [hy3, ↓reduceIte]; omega
        · simp only [hy3, ↓reduceIte]
          by_cases hy4 : y.val = a + w
          · simp only [hy4, ↓reduceIte]; omega
          · simp only [hy4, ↓reduceIte]
            by_cases hy5 : y.val ≤ a + w + 1 + b
            · simp only [hy5, ↓reduceIte]; omega
            · simp only [hy5, ↓reduceIte]; omega
    · simp only [hx2, ↓reduceIte]
      have hy2 : ¬ y.val = a + 1 := by omega
      simp only [hy2, ↓reduceIte]
      by_cases hx3 : x.val < a + w
      · simp only [hx3, ↓reduceIte]
        by_cases hy3 : y.val < a + w
        · simp only [hy3, ↓reduceIte]; omega
        · simp only [hy3, ↓reduceIte]
          by_cases hy4 : y.val = a + w
          · simp only [hy4, ↓reduceIte]; omega
          · simp only [hy4, ↓reduceIte]
            by_cases hy5 : y.val ≤ a + w + 1 + b
            · simp only [hy5, ↓reduceIte]
              by_cases hyr0 : y.val = a + w + 1
              · have h0 : 2 * w * (y.val - (a + w + 1)) = 0 := by rw [hyr0]; simp
                omega
              · have h1 := hR_1 0 (y.val - (a + w + 1)) (by omega)
                simp only [Nat.mul_zero, Nat.zero_add] at h1
                omega
            · simp only [hy5, ↓reduceIte]; omega
      · simp only [hx3, ↓reduceIte]
        have hy3 : ¬ y.val < a + w := by omega
        simp only [hy3, ↓reduceIte]
        by_cases hx4 : x.val = a + w
        · simp only [hx4, ↓reduceIte]
          by_cases hy4 : y.val = a + w
          · simp only [hy4, ↓reduceIte]; omega
          · simp only [hy4, ↓reduceIte]
            by_cases hy5 : y.val ≤ a + w + 1 + b
            · simp only [hy5, ↓reduceIte]
              by_cases hyr0 : y.val = a + w + 1
              · have h0 : 2 * w * (y.val - (a + w + 1)) = 0 := by rw [hyr0]; simp
                omega
              · have h1 := hR_1 0 (y.val - (a + w + 1)) (by omega)
                simp only [Nat.mul_zero, Nat.zero_add] at h1
                omega
            · simp only [hy5, ↓reduceIte]; omega
        · simp only [hx4, ↓reduceIte]
          have hy4 : ¬ y.val = a + w := by omega
          simp only [hy4, ↓reduceIte]
          by_cases hx5 : x.val ≤ a + w + 1 + b
          · simp only [hx5, ↓reduceIte]
            by_cases hy5 : y.val ≤ a + w + 1 + b
            · simp only [hy5, ↓reduceIte]
              have hle := hR_le (x.val - (a + w + 1)) (y.val - (a + w + 1)) (by omega)
              by_cases h0 : x.val = y.val
              · omega
              · by_cases h1 : x.val + 1 = y.val
                · have hsub : y.val - (a + w + 1) = (x.val - (a + w + 1)) + 1 := by omega
                  have hmul := hR_eq1 (x.val - (a + w + 1))
                  rw [← hsub] at hmul
                  exact iff_of_true ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl h1⟩))⟩ (by omega)
                · have h2 := hR_2 (x.val - (a + w + 1)) (y.val - (a + w + 1)) (by omega)
                  omega
            · simp only [hy5, ↓reduceIte]
              by_cases hxc : x.val = a + w + 1 + b
              · have hsub : x.val - (a + w + 1) = b := by omega
                rw [hsub]; omega
              · have h1 := hR_1 (x.val - (a + w + 1)) b (by omega)
                omega
          · simp only [hx5, ↓reduceIte]
            have hy5 : ¬ y.val ≤ a + w + 1 + b := by omega
            simp only [hy5, ↓reduceIte]
            omega

/-! ### Theorem 3a: Universal Palindromic Winning Strategy for F₁(ω; a, b) when a < b -/

def f1PathIdx (w a : Nat) (v : Nat) : Nat :=
  if v ≤ a + 1 then v
  else if v = a + w then a + 2
  else v - (w - 2)

def f1PathVert (w a b : Nat) (hw : 3 ≤ w) (j : Nat) (_hj : j ≤ a + 2) : Fin (f1N w a b) :=
  if h : j ≤ a + 1 then ⟨j, by unfold f1N; omega⟩
  else ⟨a + w, by unfold f1N; omega⟩

theorem f1PathIdx_f1PathVert (w a b j : Nat) (hw : 3 ≤ w) (hj : j ≤ a + 2) :
    f1PathIdx w a (f1PathVert w a b hw j hj).val = j := by
  unfold f1PathVert f1PathIdx
  by_cases h : j ≤ a + 1
  · simp [h]
  · simp only [h]
    have h1 : ¬ a + w ≤ a + 1 := by omega
    simp [h1]; omega

theorem f1PathIdx_spec {w a : Nat} (hw : 3 ≤ w) {x : Nat}
    (hxNotB : ¬ (a + 2 ≤ x ∧ x ≤ a + w - 1)) :
    (x ≤ a + 1 ∧ f1PathIdx w a x = x) ∨
    (x = a + w ∧ f1PathIdx w a x = a + 2) ∨
    (a + w + 1 ≤ x ∧ f1PathIdx w a x = x - (w - 2)) := by
  unfold f1PathIdx
  by_cases h1 : x ≤ a + 1
  · left; simp [h1]
  · by_cases h2 : x = a + w
    · right; left; simp [h2]; omega
    · right; right; simp [h1, h2]; omega

theorem f1_path_step {w a b : Nat} (hw : 3 ≤ w)
    {u v : Fin (f1N w a b)} (hadj : (F1 w a b).adj u v = true)
    (huNotB : ¬ (a + 2 ≤ u.val ∧ u.val ≤ a + w - 1)) :
    (v.val ≤ a + w + 1 + b → ¬ (a + 2 ≤ v.val ∧ v.val ≤ a + w - 1) →
      ((u.val ≤ a + w + 1 + b ∧
          (f1PathIdx w a u.val + 1 = f1PathIdx w a v.val ∨
           f1PathIdx w a v.val + 1 = f1PathIdx w a u.val)) ∨
       (a + w + 1 + b < u.val ∧ v.val = a + w + 1 + b))) ∧
    (a + w + 1 + b < v.val → a + w + 1 + b ≤ u.val) := by
  simp only [F1, f1AdjBool, decide_eq_true_eq] at hadj
  have huLt := u.isLt; have hvLt := v.isLt; unfold f1N at huLt hvLt
  constructor
  · intro hvC hvNotB
    by_cases huC : u.val ≤ a + w + 1 + b
    · left; refine ⟨huC, ?_⟩
      have huI := f1PathIdx_spec hw huNotB
      have hvI := f1PathIdx_spec hw hvNotB
      by_cases hlt : u.val < v.val
      · left; omega
      · right; omega
    · right; omega
  · intro hvK; omega

def f1ShotB (w a b : Nat) (hw : 3 ≤ w) (x : Fin (f1N w a b)) : List (Fin (f1N w a b)) :=
  x :: finRangeFrom (f1N w a b) (a + 2) (w - 2) (by unfold f1N; omega)

theorem f1ShotB_len (w a b : Nat) (hw : 3 ≤ w) (x : Fin (f1N w a b)) :
    (f1ShotB w a b hw x).length ≤ w - 1 := by
  simp [f1ShotB, length_finRangeFrom]; omega

theorem mem_f1ShotB_self (w a b : Nat) (hw : 3 ≤ w) (x : Fin (f1N w a b)) :
    x ∈ f1ShotB w a b hw x := List.Mem.head _

theorem mem_f1ShotB_of_B {w a b : Nat} (hw : 3 ≤ w) (x u : Fin (f1N w a b))
    (huB : a + 2 ≤ u.val ∧ u.val ≤ a + w - 1) :
    u ∈ f1ShotB w a b hw x := by
  apply List.Mem.tail
  exact (mem_finRangeFrom_iff (h := by unfold f1N; omega)).mpr (by omega)

def f1SweepLeft (w a b : Nat) (hw : 3 ≤ w) : (k : Nat) → k ≤ b → List (List (Fin (f1N w a b)))
  | 0, _ => []
  | k + 1, hk =>
    [⟨a + w + 1 + k, by unfold f1N; omega⟩, ⟨a + w + 1 + k + 1, by unfold f1N; omega⟩] ::
      f1SweepLeft w a b hw k (by omega)

theorem f1SweepLeft_len (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (k : Nat) (hk : k ≤ b) (S : List (Fin (f1N w a b))),
      S ∈ f1SweepLeft w a b hw k hk → S.length ≤ w - 1 := by
  intro k
  induction k with
  | zero => intro _ S hS; cases hS
  | succ k ih =>
    intro hk S hS
    rcases List.mem_cons.mp hS with rfl | hrest
    · simp; omega
    · exact ih (by omega) S hrest

theorem f1SweepLeft_run (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (k : Nat) (hk : k ≤ b) (Z : Fin (f1N w a b) → Prop),
      (∀ v, Z v → v.val ≤ a + w + 1 + k) →
      ∀ v, run (F1 w a b) Z (f1SweepLeft w a b hw k hk) v → v.val ≤ a + w + 1 := by
  intro k
  induction k with
  | zero => intro _ Z hZ v hv; exact hZ v hv
  | succ k ih =>
    intro hk Z hZ v hv
    apply ih (by omega) (step (F1 w a b) Z _) _ v hv
    rintro u ⟨u0, hu0Z, hu0S, hadj⟩
    have hu0le := hZ u0 hu0Z
    have hne1 : u0.val ≠ a + w + 1 + k := fun h =>
      hu0S (List.Mem.head _ |> fun hm => (show ⟨a + w + 1 + k, by unfold f1N; omega⟩ = u0 from Fin.ext h.symm) ▸ hm)
    have hne2 : u0.val ≠ a + w + 1 + k + 1 := fun h =>
      hu0S (List.Mem.tail _ (List.Mem.head _) |> fun hm =>
        (show ⟨a + w + 1 + k + 1, by unfold f1N; omega⟩ = u0 from Fin.ext h.symm) ▸ hm)
    simp only [F1, f1AdjBool, decide_eq_true_eq] at hadj
    omega

def f1SweepRight (w a b : Nat) (hw : 3 ≤ w) : (k : Nat) → k ≤ b → List (List (Fin (f1N w a b)))
  | 0, _ => []
  | k + 1, hk =>
    f1SweepRight w a b hw k (by omega) ++
      [[⟨a + w + 1 + k, by unfold f1N; omega⟩, ⟨a + w + 1 + k + 1, by unfold f1N; omega⟩]]

theorem f1SweepRight_len (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (k : Nat) (hk : k ≤ b) (S : List (Fin (f1N w a b))),
      S ∈ f1SweepRight w a b hw k hk → S.length ≤ w - 1 := by
  intro k
  induction k with
  | zero => intro _ S hS; cases hS
  | succ k ih =>
    intro hk S hS
    rcases List.mem_append.mp hS with h1 | h2
    · exact ih (by omega) S h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      subst h2; simp; omega

theorem f1SweepRight_run (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (k : Nat) (hk : k ≤ b) (Z : Fin (f1N w a b) → Prop),
      (∀ v, Z v → a + w + 1 ≤ v.val) →
      ∀ v, run (F1 w a b) Z (f1SweepRight w a b hw k hk) v → a + w + 1 + k ≤ v.val := by
  intro k
  induction k with
  | zero => intro _ Z hZ v hv; exact hZ v hv
  | succ k ih =>
    intro hk Z hZ v hv
    simp only [f1SweepRight, run_append, run] at hv
    rcases hv with ⟨u0, hu0Z, hu0S, hadj⟩
    have hu0ge := ih (by omega) Z hZ u0 hu0Z
    have hne1 : u0.val ≠ a + w + 1 + k := fun h =>
      hu0S (List.Mem.head _ |> fun hm => (show ⟨a + w + 1 + k, by unfold f1N; omega⟩ = u0 from Fin.ext h.symm) ▸ hm)
    have hne2 : u0.val ≠ a + w + 1 + k + 1 := fun h =>
      hu0S (List.Mem.tail _ (List.Mem.head _) |> fun hm =>
        (show ⟨a + w + 1 + k + 1, by unfold f1N; omega⟩ = u0 from Fin.ext h.symm) ▸ hm)
    simp only [F1, f1AdjBool, decide_eq_true_eq] at hadj
    omega

def f1Descent (w a b : Nat) (hw : 3 ≤ w) : (t : Nat) → t ≤ a + 2 → List (List (Fin (f1N w a b)))
  | 0, _ => []
  | t + 1, ht =>
    f1Descent w a b hw t (by omega) ++
      [f1ShotB w a b hw (f1PathVert w a b hw (a + 2 - t) (by omega))]

theorem f1Descent_len (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (t : Nat) (ht : t ≤ a + 2) (S : List (Fin (f1N w a b))),
      S ∈ f1Descent w a b hw t ht → S.length ≤ w - 1 := by
  intro t
  induction t with
  | zero => intro _ S hS; cases hS
  | succ t ih =>
    intro ht S hS
    rcases List.mem_append.mp hS with h1 | h2
    · exact ih (by omega) S h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      subst h2; exact f1ShotB_len w a b hw _

def DescentInv (w a b t : Nat) (Z : Fin (f1N w a b) → Prop) : Prop :=
  (∀ v : Fin (f1N w a b), v.val ≤ a + w + 1 + b → ¬ (a + 2 ≤ v.val ∧ v.val ≤ a + w - 1) →
    Z v →
    f1PathIdx w a v.val < a + 3 - t ∨
    ((f1PathIdx w a v.val + t) % 2 = (a + 3) % 2 ∧ f1PathIdx w a v.val ≤ a + 3 + t) ∨
    (b + 2 ≤ t ∧ a + 3 + 2 * b + 2 ≤ f1PathIdx w a v.val + t)) ∧
  (∀ v : Fin (f1N w a b), a + w + 1 + b < v.val → Z v → b + 1 ≤ t)

theorem f1Descent_run (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (t : Nat) (ht : t ≤ a + 2) (Z : Fin (f1N w a b) → Prop),
      DescentInv w a b 0 Z →
      DescentInv w a b t (run (F1 w a b) Z (f1Descent w a b hw t ht)) := by
  intro t
  induction t with
  | zero => intro _ Z hZ; exact hZ
  | succ t ih =>
    intro ht Z hZ
    have hprev := ih (by omega) Z hZ
    simp only [f1Descent, run_append, run]
    let Zt := run (F1 w a b) Z (f1Descent w a b hw t (by omega))
    let xt := f1PathVert w a b hw (a + 2 - t) (by omega)
    have hxtIdx : f1PathIdx w a xt.val = a + 2 - t := f1PathIdx_f1PathVert w a b _ hw (by omega)
    constructor
    · intro v hvC hvNotB ⟨u, huZ, huS, hadj⟩
      have huNotB : ¬ (a + 2 ≤ u.val ∧ u.val ≤ a + w - 1) :=
        fun hB => huS (mem_f1ShotB_of_B hw xt u hB)
      have hneXt : u ≠ xt := fun h => huS (h ▸ mem_f1ShotB_self w a b hw xt)
      have hstep := (f1_path_step hw hadj huNotB).1 hvC hvNotB
      rcases hstep with ⟨huC, hdist⟩ | ⟨huK, hvEqC⟩
      · have hneIdx : f1PathIdx w a u.val ≠ a + 2 - t := by
          intro heq
          apply hneXt
          apply Fin.ext
          have huI := f1PathIdx_spec hw huNotB
          unfold xt f1PathVert
          by_cases h1 : a + 2 - t ≤ a + 1
          · simp [h1]; omega
          · simp [h1]; omega
        rcases hprev.1 u huC huNotB huZ with hlt | ⟨hpar, hub⟩ | ⟨htb, href⟩
        · by_cases hvlt : f1PathIdx w a v.val < a + 3 - (t + 1)
          · exact Or.inl hvlt
          · right; left; omega
        · right; left; omega
        · right; right; omega
      · have htb := hprev.2 u huK huZ
        right; right
        have hvIdx : f1PathIdx w a v.val = a + 3 + b := by
          unfold f1PathIdx; rw [hvEqC]
          have h1 : ¬ a + w + 1 + b ≤ a + 1 := by omega
          have h2 : ¬ a + w + 1 + b = a + w := by omega
          simp [h1, h2]; omega
        omega
    · intro v hvK ⟨u, huZ, huS, hadj⟩
      have huNotB : ¬ (a + 2 ≤ u.val ∧ u.val ≤ a + w - 1) :=
        fun hB => huS (mem_f1ShotB_of_B hw xt u hB)
      have huGeC := (f1_path_step hw hadj huNotB).2 hvK
      by_cases huK : a + w + 1 + b < u.val
      · have := hprev.2 u huK huZ; omega
      · have huEqC : u.val = a + w + 1 + b := by omega
        have huIdx : f1PathIdx w a u.val = a + 3 + b := by
          unfold f1PathIdx; rw [huEqC]
          have h1 : ¬ a + w + 1 + b ≤ a + 1 := by omega
          have h2 : ¬ a + w + 1 + b = a + w := by omega
          simp [h1, h2]; omega
        rcases hprev.1 u (by omega) huNotB huZ with hlt | ⟨_, hub⟩ | ⟨htb, _⟩ <;> omega

def f1Ascent (w a b : Nat) (hw : 3 ≤ w) : (k : Nat) → k ≤ a + 2 → List (List (Fin (f1N w a b)))
  | 0, _ => []
  | k + 1, hk =>
    f1Ascent w a b hw k (by omega) ++
      [f1ShotB w a b hw (f1PathVert w a b hw (k + 1) (by omega))]

theorem f1Ascent_len (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (k : Nat) (hk : k ≤ a + 2) (S : List (Fin (f1N w a b))),
      S ∈ f1Ascent w a b hw k hk → S.length ≤ w - 1 := by
  intro k
  induction k with
  | zero => intro _ S hS; cases hS
  | succ k ih =>
    intro hk S hS
    rcases List.mem_append.mp hS with h1 | h2
    · exact ih (by omega) S h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      subst h2; exact f1ShotB_len w a b hw _

def AscentInv (w a b k : Nat) (Z : Fin (f1N w a b) → Prop) : Prop :=
  (∀ v : Fin (f1N w a b), v.val ≤ a + w + 1 + b → ¬ (a + 2 ≤ v.val ∧ v.val ≤ a + w - 1) →
    Z v →
    (k ≤ f1PathIdx w a v.val ∧
      (f1PathIdx w a v.val + (a + 2 + k)) % 2 = (a + 3) % 2 ∧
      f1PathIdx w a v.val ≤ a + 3 + (a + 2 + k)) ∨
    (b + 2 ≤ a + 2 + k ∧ a + 3 + 2 * b + 2 ≤ f1PathIdx w a v.val + (a + 2 + k))) ∧
  (∀ v : Fin (f1N w a b), a + w + 1 + b < v.val → Z v → b + 1 ≤ a + 2 + k)

theorem f1Ascent_run (w a b : Nat) (hw : 3 ≤ w) :
    ∀ (k : Nat) (hk : k ≤ a + 2) (Z : Fin (f1N w a b) → Prop),
      AscentInv w a b 0 Z →
      AscentInv w a b k (run (F1 w a b) Z (f1Ascent w a b hw k hk)) := by
  intro k
  induction k with
  | zero => intro _ Z hZ; exact hZ
  | succ k ih =>
    intro hk Z hZ
    have hprev := ih (by omega) Z hZ
    simp only [f1Ascent, run_append, run]
    let xk := f1PathVert w a b hw (k + 1) (by omega)
    constructor
    · intro v hvC hvNotB ⟨u, huZ, huS, hadj⟩
      have huNotB : ¬ (a + 2 ≤ u.val ∧ u.val ≤ a + w - 1) :=
        fun hB => huS (mem_f1ShotB_of_B hw xk u hB)
      have hneXk : u ≠ xk := fun h => huS (h ▸ mem_f1ShotB_self w a b hw xk)
      have hstep := (f1_path_step hw hadj huNotB).1 hvC hvNotB
      rcases hstep with ⟨huC, hdist⟩ | ⟨huK, hvEqC⟩
      · have hneIdx : f1PathIdx w a u.val ≠ k + 1 := by
          intro heq
          apply hneXk
          apply Fin.ext
          have huI := f1PathIdx_spec hw huNotB
          unfold xk f1PathVert
          by_cases h1 : k + 1 ≤ a + 1
          · simp [h1]; omega
          · simp [h1]; omega
        rcases hprev.1 u huC huNotB huZ with ⟨hge, hpar, hub⟩ | ⟨htb, href⟩
        · left; omega
        · right; omega
      · have htb := hprev.2 u huK huZ
        right
        have hvIdx : f1PathIdx w a v.val = a + 3 + b := by
          unfold f1PathIdx; rw [hvEqC]
          have h1 : ¬ a + w + 1 + b ≤ a + 1 := by omega
          have h2 : ¬ a + w + 1 + b = a + w := by omega
          simp [h1, h2]; omega
        omega
    · intro v hvK ⟨u, huZ, huS, hadj⟩
      have huNotB : ¬ (a + 2 ≤ u.val ∧ u.val ≤ a + w - 1) :=
        fun hB => huS (mem_f1ShotB_of_B hw xk u hB)
      have huGeC := (f1_path_step hw hadj huNotB).2 hvK
      by_cases huK : a + w + 1 + b < u.val
      · have := hprev.2 u huK huZ; omega
      · have huEqC : u.val = a + w + 1 + b := by omega
        have huIdx : f1PathIdx w a u.val = a + 3 + b := by
          unfold f1PathIdx; rw [huEqC]
          have h1 : ¬ a + w + 1 + b ≤ a + 1 := by omega
          have h2 : ¬ a + w + 1 + b = a + w := by omega
          simp [h1, h2]; omega
        rcases hprev.1 u (by omega) huNotB huZ with ⟨_, _, hub⟩ | ⟨htb, _⟩ <;> omega

/-- **Theorem 3a**: For all `ω ≥ 3` and all `0 ≤ a < b`, `F₁(ω; a, b)` is won by `ω - 1` hunters
    via the exact `2a + 2b + 8`-round palindromic V-sweep strategy. -/
theorem F1_wins_of_lt (w a b : Nat) (hw : 3 ≤ w) (hab : a < b) :
    Wins (F1 w a b) (w - 1) := by
  let Sk := finRangeFrom (f1N w a b) (a + w + 1 + b) (w - 1) (by unfold f1N; omega)
  let p1 := [Sk, Sk] ++ f1SweepLeft w a b hw b (Nat.le_refl b)
  let p2 := f1Descent w a b hw (a + 2) (Nat.le_refl _) ++
            f1Ascent w a b hw (a + 2) (Nat.le_refl _)
  let p3 := f1SweepRight w a b hw b (Nat.le_refl b) ++ [Sk, Sk]
  refine ⟨p1 ++ p2 ++ p3, ?_, ?_⟩
  · intro S hS
    have hSkLen : Sk.length ≤ w - 1 := by simp [Sk, length_finRangeFrom]
    rcases List.mem_append.mp hS with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_append.mp h1 with hsk | hsl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsk
          rcases hsk with rfl | rfl <;> exact hSkLen
        · exact f1SweepLeft_len w a b hw b (Nat.le_refl b) S hsl
      · rcases List.mem_append.mp h2 with hd | ha
        · exact f1Descent_len w a b hw (a + 2) (Nat.le_refl _) S hd
        · exact f1Ascent_len w a b hw (a + 2) (Nat.le_refl _) S ha
    · rcases List.mem_append.mp h3 with hsr | hsk
      · exact f1SweepRight_len w a b hw b (Nat.le_refl b) S hsr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsk
        rcases hsk with rfl | rfl <;> exact hSkLen
  · -- Execute Phase 1 -> Phase 2 -> Phase 3
    rw [run_append, run_append]
    -- Phase 1 postcondition: Z1 ⊆ [0 .. r0]
    have hP1 : ∀ v, run (F1 w a b) (fun _ => True) p1 v → v.val ≤ a + w + 1 := by
      simp only [p1, run_append, run]
      apply f1SweepLeft_run w a b hw b (Nat.le_refl b)
      intro v ⟨u1, hu1, hu1S, hadj1⟩
      rcases hu1 with ⟨u0, _, hu0S, hadj0⟩
      have hu0Lt : u0.val < f1N w a b := u0.isLt
      have hu1Lt : u1.val < f1N w a b := u1.isLt
      unfold f1N at hu0Lt hu1Lt
      have hu0NotSk : ¬ (a + w + 1 + b ≤ u0.val ∧ u0.val < a + w + 1 + b + (w - 1)) :=
        fun h => hu0S ((mem_finRangeFrom_iff (h := by unfold f1N; omega)).mpr h)
      have hu1NotSk : ¬ (a + w + 1 + b ≤ u1.val ∧ u1.val < a + w + 1 + b + (w - 1)) :=
        fun h => hu1S ((mem_finRangeFrom_iff (h := by unfold f1N; omega)).mpr h)
      simp only [F1, f1AdjBool, decide_eq_true_eq] at hadj0 hadj1
      omega
    -- Phase 1 output satisfies DescentInv 0
    have hD0 : DescentInv w a b 0 (run (F1 w a b) (fun _ => True) p1) := by
      constructor
      · intro v hvC hvNotB hv
        have hvle := hP1 v hv
        have hvI := f1PathIdx_spec hw hvNotB
        by_cases hlt : f1PathIdx w a v.val < a + 3
        · left; omega
        · right; left; omega
      · intro v hvK hv; have := hP1 v hv; omega
    -- Descent to t = a + 2
    let ZD := run (F1 w a b) (run (F1 w a b) (fun _ => True) p1) (f1Descent w a b hw (a + 2) (Nat.le_refl _))
    have hD : DescentInv w a b (a + 2) ZD := f1Descent_run w a b hw (a + 2) (Nat.le_refl _) _ hD0
    -- Vertex 0 cannot belong to ZD because its only neighbor 1 = f1PathVert 1 was shot in round a + 2!
    have hZ0not : ∀ v : Fin (f1N w a b), v.val = 0 → ¬ ZD v := by
      intro v hv0 hvZ
      dsimp only [ZD] at hvZ
      have hrew : f1Descent w a b hw (a + 2) (Nat.le_refl _) =
          f1Descent w a b hw (a + 1) (by omega) ++
            [f1ShotB w a b hw (f1PathVert w a b hw 1 (by omega))] := by
        simp [f1Descent]
      rw [hrew, run_append, run] at hvZ
      rcases hvZ with ⟨u, _, huS, hadj⟩
      simp only [F1, f1AdjBool, decide_eq_true_eq] at hadj
      by_cases hu1 : u.val = 1
      · apply huS
        have hEq : u = f1PathVert w a b hw 1 (by omega) := by
          apply Fin.ext; unfold f1PathVert; simp [hu1]
        rw [hEq]; exact mem_f1ShotB_self w a b hw _
      · apply huS
        exact mem_f1ShotB_of_B hw _ u (by omega)
    -- Therefore ZD satisfies AscentInv 0
    have hA0 : AscentInv w a b 0 ZD := by
      constructor
      · intro v hvC hvNotB hvZ
        rcases hD.1 v hvC hvNotB hvZ with hlt | hmain | href
        · exfalso
          have hv0 : v.val = 0 := by
            have hvI := f1PathIdx_spec hw hvNotB
            omega
          exact hZ0not v hv0 hvZ
        · exact Or.inl ⟨Nat.zero_le _, by simpa using hmain.1, by simpa using hmain.2⟩
        · exact Or.inr (by simpa using href)
      · intro v hvK hvZ; simpa using hD.2 v hvK hvZ
    -- Ascent to k = a + 1, then final shot B ∪ {a + w} yields Z2 ⊆ [r0 .. n - 1]
    have hP2 : ∀ v, run (F1 w a b) (run (F1 w a b) (fun _ => True) p1) p2 v → a + w + 1 ≤ v.val := by
      intro v hv
      dsimp only [p2] at hv
      rw [run_append] at hv
      have hrew : f1Ascent w a b hw (a + 2) (Nat.le_refl _) =
          f1Ascent w a b hw (a + 1) (by omega) ++
            [f1ShotB w a b hw (f1PathVert w a b hw (a + 2) (by omega))] := by
        simp [f1Ascent]
      rw [hrew, run_append, run] at hv
      have hA1 : AscentInv w a b (a + 1) (run (F1 w a b) ZD (f1Ascent w a b hw (a + 1) (by omega))) :=
        f1Ascent_run w a b hw (a + 1) (by omega) ZD hA0
      rcases hv with ⟨u, huZ, huS, hadj⟩
      have huNotB : ¬ (a + 2 ≤ u.val ∧ u.val ≤ a + w - 1) :=
        fun hB => huS (mem_f1ShotB_of_B hw _ u hB)
      have huNeAw : u.val ≠ a + w := by
        intro heq; apply huS
        have hEq : u = f1PathVert w a b hw (a + 2) (by omega) := by
          apply Fin.ext; unfold f1PathVert
          have h1 : ¬ a + 2 ≤ a + 1 := by omega
          simp [h1, heq]
        rw [hEq]; exact mem_f1ShotB_self w a b hw _
      have huGeR01 : a + w + 2 ≤ u.val := by
        by_cases huC : u.val ≤ a + w + 1 + b
        · have hidx : a + 4 ≤ f1PathIdx w a u.val := by
            rcases hA1.1 u huC huNotB huZ with ⟨hge, hpar, _⟩ | ⟨_, href⟩
            · have hne2 : f1PathIdx w a u.val ≠ a + 2 := by
                unfold f1PathIdx; (repeat split) <;> omega
              omega
            · omega
          unfold f1PathIdx at hidx
          (repeat split at hidx) <;> omega
        · omega
      simp only [F1, f1AdjBool, decide_eq_true_eq] at hadj
      omega
    -- Phase 3 clears [r0 .. n - 1] to ∅!
    intro v hv
    rw [run_append] at hv
    simp only [run] at hv
    rcases hv with ⟨u1, hu1, hu1S, hadj1⟩
    rcases hu1 with ⟨u0, hu0, hu0S, hadj0⟩
    have hu0ge := f1SweepRight_run w a b hw b (Nat.le_refl b) _ hP2 u0 hu0
    have hu0Lt : u0.val < f1N w a b := u0.isLt
    have hu1Lt : u1.val < f1N w a b := u1.isLt
    unfold f1N at hu0Lt hu1Lt
    have hu0NotSk : ¬ (a + w + 1 + b ≤ u0.val ∧ u0.val < a + w + 1 + b + (w - 1)) :=
      fun h => hu0S ((mem_finRangeFrom_iff (h := by unfold f1N; omega)).mpr h)
    have hu1NotSk : ¬ (a + w + 1 + b ≤ u1.val ∧ u1.val < a + w + 1 + b + (w - 1)) :=
      fun h => hu1S ((mem_finRangeFrom_iff (h := by unfold f1N; omega)).mpr h)
    simp only [F1, f1AdjBool, decide_eq_true_eq] at hadj0 hadj1
    omega

/-! ### Theorem 3b: Exact 3-Clause Closed Rabbit Invariant for F₁(ω; 0, 0) (All ω ≥ 3) -/

/-- **Theorem 3b**: For all `ω ≥ 3`, `¬ Wins (F1 ω 0 0) (ω - 1)` (proving `h(F₁(ω; 0, 0)) = ω`). -/
theorem F1_zero_not_wins (w : Nat) (hw : 3 ≤ w) :
    ¬ Wins (F1 w 0 0) (w - 1) := by
  let n := f1N w 0 0
  let P : (Fin n → Prop) → Prop := fun Z =>
    (∀ v : Fin n, 1 ≤ v.val → v.val ≤ w + 1 → Z v) ∨
    ((∃ miss : Nat, ∀ v : Fin n, 1 ≤ v.val → v.val ≤ w + 1 → v.val ≠ miss → Z v) ∧
      (∃ k : Fin n, w + 2 ≤ k.val ∧ Z k)) ∨
    ((∀ v : Fin n, v.val ≤ w → v.val ≠ 1 → Z v) ∧
      (∃ k1 k2 : Fin n, w + 2 ≤ k1.val ∧ w + 2 ≤ k2.val ∧ k1 ≠ k2 ∧ Z k1 ∧ Z k2))
  apply not_wins_of_invariant (F1 w 0 0) (w - 1) P
  · exact Or.inl (fun _ _ _ => trivial)
  · intro Z S hZ hS
    -- Helper: two surviving distinct vertices x, y ∈ MR = {1 .. w + 1} yield Clause 1 or Clause 3!
    have hTwoMR : ∀ x y : Fin n,
        Z x → Z y → x ∉ S → y ∉ S → x ≠ y →
        1 ≤ x.val → x.val ≤ w + 1 → 1 ≤ y.val → y.val ≤ w + 1 →
        P (step (F1 w 0 0) Z S) := by
      intro x y hZx hZy hxS hyS hxy hx1 hx2 hy1 hy2
      have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      have hit_from : ∀ a b : Fin n, Z a → a ∉ S → (F1 w 0 0).adj a b = true →
          step (F1 w 0 0) Z S b := fun a b hZa haS hadj => ⟨a, hZa, haS, hadj⟩
      by_cases hxR : x.val = w + 1
      · by_cases hy1eq : y.val = 1
        · -- {1, w+1} survive -> Clause 3!
          right; right; constructor
          · intro v hv1 hv2
            refine hit_from y v hZy hyS ?_
            simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
          · refine ⟨⟨w + 2, by unfold n f1N; omega⟩, ⟨w + 3, by unfold n f1N; omega⟩,
              by dsimp; omega, by dsimp; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩
            · refine hit_from x _ hZx hxS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
            · refine hit_from x _ hZx hxS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
        · -- {y ∈ 2..w, w+1} survive -> Clause 1!
          left; intro v hv1 hv2
          by_cases hvy : v.val = y.val
          · refine hit_from x v hZx hxS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
          · refine hit_from y v hZy hyS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
      · by_cases hyR : y.val = w + 1
        · by_cases hx1eq : x.val = 1
          · right; right; constructor
            · intro v hv1 hv2
              refine hit_from x v hZx hxS ?_
              simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
            · refine ⟨⟨w + 2, by unfold n f1N; omega⟩, ⟨w + 3, by unfold n f1N; omega⟩,
                by dsimp; omega, by dsimp; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩
              · refine hit_from y _ hZy hyS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
              · refine hit_from y _ hZy hyS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
          · left; intro v hv1 hv2
            by_cases hvx : v.val = x.val
            · refine hit_from y v hZy hyS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
            · refine hit_from x v hZx hxS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
        · -- Both x, y ∈ {1..w}, distinct -> Clause 1!
          left; intro v hv1 hv2
          by_cases hvR : v.val = w + 1
          · by_cases hx1eq : x.val = 1
            · refine hit_from y v hZy hyS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
            · refine hit_from x v hZx hxS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
          · by_cases hvx : v.val = x.val
            · refine hit_from y v hZy hyS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
            · refine hit_from x v hZx hxS ?_; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
    -- Helper: one surviving x ∈ MR and one surviving k ∈ K° yield Clause 2!
    have hOneMR_OneK : ∀ x k : Fin n,
        Z x → Z k → x ∉ S → k ∉ S →
        1 ≤ x.val → x.val ≤ w + 1 → w + 2 ≤ k.val →
        P (step (F1 w 0 0) Z S) := by
      intro x k hZx hZk hxS hkS hx1 hx2 hk1
      have hkLt : k.val < n := k.isLt; unfold n f1N at hkLt
      -- Pick k' ∈ K° \ {k}
      have hk' : ∃ k' : Fin n, w + 2 ≤ k'.val ∧ step (F1 w 0 0) Z S k' := by
        by_cases hkEq : k.val = w + 2
        · refine ⟨⟨w + 3, by unfold n f1N; omega⟩, by dsimp; omega, k, hZk, hkS, ?_⟩
          simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
        · refine ⟨⟨w + 2, by unfold n f1N; omega⟩, by dsimp; omega, k, hZk, hkS, ?_⟩
          simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
      right; left; refine ⟨?_, hk'⟩
      by_cases hxR : x.val = w + 1
      · refine ⟨1, fun v hv1 hv2 hvne => ?_⟩
        by_cases hvR : v.val = w + 1
        · refine ⟨k, hZk, hkS, ?_⟩; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
        · refine ⟨x, hZx, hxS, ?_⟩; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
      · refine ⟨x.val, fun v hv1 hv2 hvne => ?_⟩
        by_cases hvR : v.val = w + 1
        · refine ⟨k, hZk, hkS, ?_⟩; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
        · refine ⟨x, hZx, hxS, ?_⟩; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
    -- Now dispatch on the 3 clauses of P Z
    rcases hZ with hC1 | ⟨⟨miss, hMR⟩, ⟨k, hk1, hZk⟩⟩ | ⟨hC3, ⟨k1, k2, hk1, hk2, hk12, hZk1, hZk2⟩⟩
    · -- Clause 1: MR = {1..w+1} has w + 1 vertices, |S| ≤ w - 1 -> ≥ 2 survive
      let L := finRangeFrom n 1 (w + 1) (by unfold n f1N; omega)
      have hndL : Nodup L := nodup_finRangeFrom _ _ _ _
      let F := L.filter (fun x => !decide (x ∈ S))
      have hFnd : Nodup F := nodup_filter _ hndL
      have hFlen : 2 ≤ F.length := by
        have hlen : L.length ≤ F.length + S.length :=
          filter_not_mem_length_ge_of_iff L S hndL _ (by intro x; simp)
        have hLlen : L.length = w + 1 := length_finRangeFrom _ _ _ _
        omega
      rcases exists_two_of_nodup_length_ge_two hFnd hFlen with ⟨x, y, hx, hy, hxy⟩
      have hx' := List.mem_filter.mp hx; have hy' := List.mem_filter.mp hy
      have hxR := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hx'.1
      have hyR := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hy'.1
      exact hTwoMR x y (hC1 x (by omega) (by omega)) (hC1 y (by omega) (by omega))
        (fun hm => by simp [hm] at hx') (fun hm => by simp [hm] at hy') hxy
        (by omega) (by omega) (by omega) (by omega)
    · -- Clause 2: (MR \ {miss}) ∪ {k} has ≥ w + 1 vertices, |S| ≤ w - 1 -> ≥ 2 survive
      let MRl := (finRangeFrom n 1 (w + 1) (by unfold n f1N; omega)).filter (fun x => decide (x.val ≠ miss))
      have hMRlen : w ≤ MRl.length := by
        have hsum := filter_compl_sum (fun x : Fin n => decide (x.val ≠ miss))
          (finRangeFrom n 1 (w + 1) (by unfold n f1N; omega))
        rw [length_finRangeFrom] at hsum
        have hbad : ((finRangeFrom n 1 (w + 1) (by unfold n f1N; omega)).filter
            (fun x => !decide (x.val ≠ miss))).length ≤ 1 := by
          have hndB : Nodup ((finRangeFrom n 1 (w + 1) (by unfold n f1N; omega)).filter
              (fun x => !decide (x.val ≠ miss))) :=
            nodup_filter _ (nodup_finRangeFrom _ _ _ _)
          exact Classical.byContradiction (fun hgt => by
            have h2 : 2 ≤ ((finRangeFrom n 1 (w + 1) (by unfold n f1N; omega)).filter
                (fun x => !decide (x.val ≠ miss))).length := by omega
            rcases exists_two_of_nodup_length_ge_two hndB h2 with ⟨a, b, ha, hb, hab⟩
            have ha' := (List.mem_filter.mp ha).2
            have hb' := (List.mem_filter.mp hb).2
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at ha' hb'
            exact hab (Fin.ext (by omega)))
        dsimp only [MRl]; omega
      let L := k :: MRl
      have hndL : Nodup L := by
        refine ⟨?_, nodup_filter _ (nodup_finRangeFrom _ _ _ _)⟩
        intro hm
        have h1 := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp (List.mem_filter.mp hm).1
        omega
      let F := L.filter (fun x => !decide (x ∈ S))
      have hFnd : Nodup F := nodup_filter _ hndL
      have hFlen : 2 ≤ F.length := by
        have hlen : L.length ≤ F.length + S.length :=
          filter_not_mem_length_ge_of_iff L S hndL _ (by intro x; simp)
        have hLlen : L.length = MRl.length + 1 := List.length_cons
        omega
      rcases exists_two_of_nodup_length_ge_two hFnd hFlen with ⟨x, y, hx, hy, hxy⟩
      have hx' := List.mem_filter.mp hx; have hy' := List.mem_filter.mp hy
      have hxS : x ∉ S := fun hm => by simp [hm] at hx'
      have hyS : y ∉ S := fun hm => by simp [hm] at hy'
      rcases List.mem_cons.mp hx'.1 with rfl | hxM
      · rcases List.mem_cons.mp hy'.1 with rfl | hyM
        · exact absurd rfl hxy
        · have hyP := List.mem_filter.mp hyM
          have hyR := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hyP.1
          have hyNe : y.val ≠ miss := of_decide_eq_true hyP.2
          exact hOneMR_OneK y x (hMR y (by omega) (by omega) hyNe) hZk hyS hxS (by omega) (by omega) hk1
      · have hxP := List.mem_filter.mp hxM
        have hxR := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hxP.1
        have hxNe : x.val ≠ miss := of_decide_eq_true hxP.2
        rcases List.mem_cons.mp hy'.1 with rfl | hyM
        · exact hOneMR_OneK x y (hMR x (by omega) (by omega) hxNe) hZk hxS hyS (by omega) (by omega) hk1
        · have hyP := List.mem_filter.mp hyM
          have hyR := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hyP.1
          have hyNe : y.val ≠ miss := of_decide_eq_true hyP.2
          exact hTwoMR x y (hMR x (by omega) (by omega) hxNe) (hMR y (by omega) (by omega) hyNe)
            hxS hyS hxy (by omega) (by omega) (by omega) (by omega)
    · -- Clause 3: {0, 2..w, k1, k2} has w + 2 vertices, |S| ≤ w - 1 -> ≥ 3 survive!
      let L := k1 :: k2 :: ⟨0, by unfold n f1N; omega⟩ :: finRangeFrom n 2 (w - 1) (by unfold n f1N; omega)
      have hndL : Nodup L := by
        refine ⟨?_, ?_, ?_, nodup_finRangeFrom _ _ _ _⟩
        · intro hm
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hk12 h1
          · rcases List.mem_cons.mp h2 with h0 | hr
            · have := congrArg Fin.val h0; dsimp at this; omega
            · have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hr; omega
        · intro hm
          rcases List.mem_cons.mp hm with h0 | hr
          · have := congrArg Fin.val h0; dsimp at this; omega
          · have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hr; omega
        · intro hm
          have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hm; dsimp at this; omega
      let F := L.filter (fun x => !decide (x ∈ S))
      have hFnd : Nodup F := nodup_filter _ hndL
      have hFlen : 3 ≤ F.length := by
        have hlen : L.length ≤ F.length + S.length :=
          filter_not_mem_length_ge_of_iff L S hndL _ (by intro x; simp)
        have hLlen : L.length = w + 2 := by
          dsimp only [L]; simp only [List.length_cons, length_finRangeFrom]; omega
        omega
      rcases exists_three_of_nodup_length_ge_three hFnd hFlen with ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
      have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb; have hc' := List.mem_filter.mp hc
      have haS : a ∉ S := fun hm => by simp [hm] at ha'
      have hbS : b ∉ S := fun hm => by simp [hm] at hb'
      have hcS : c ∉ S := fun hm => by simp [hm] at hc'
      have memL_Z : ∀ u ∈ L, Z u := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | h2
        · exact hZk1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hZk2
          · rcases List.mem_cons.mp h3 with rfl | hr
            · exact hC3 _ (by dsimp; omega) (by dsimp; omega)
            · have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hr
              exact hC3 u (by omega) (by omega)
      have memL_case : ∀ u ∈ L, (w + 2 ≤ u.val) ∨ (u.val = 0) ∨ (2 ≤ u.val ∧ u.val ≤ w) := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | h2
        · exact Or.inl hk1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Or.inl hk2
          · rcases List.mem_cons.mp h3 with rfl | hr
            · exact Or.inr (Or.inl rfl)
            · have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hr
              exact Or.inr (Or.inr (by omega))
      have hZa := memL_Z a ha'.1; have hZb := memL_Z b hb'.1; have hZc := memL_Z c hc'.1
      have h0KK : ∀ u k1' k2' : Fin n,
          Z u → Z k1' → Z k2' → u ∉ S → k1' ∉ S → k2' ∉ S →
          u.val = 0 → w + 2 ≤ k1'.val → w + 2 ≤ k2'.val →
          P (step (F1 w 0 0) Z S) := by
        intro u k1' _ hZu hZk1' _ huS hk1'S _ hu0 hk1' _
        have hk1'Lt : k1'.val < n := k1'.isLt; unfold n f1N at hk1'Lt
        right; left; constructor
        · refine ⟨w, fun v hv1 hv2 hvne => ?_⟩
          by_cases hvR : v.val = w + 1
          · refine ⟨k1', hZk1', hk1'S, ?_⟩; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
          · refine ⟨u, hZu, huS, ?_⟩; simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
        · by_cases hkEq : k1'.val = w + 2
          · refine ⟨⟨w + 3, by unfold n f1N; omega⟩, by dsimp; omega, k1', hZk1', hk1'S, ?_⟩
            simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
          · refine ⟨⟨w + 2, by unfold n f1N; omega⟩, by dsimp; omega, k1', hZk1', hk1'S, ?_⟩
            simp only [F1, f1AdjBool, decide_eq_true_eq]; omega
      rcases memL_case a ha'.1 with haK | ha0 | haM <;>
      rcases memL_case b hb'.1 with hbK | hb0 | hbM <;>
      rcases memL_case c hc'.1 with hcK | hc0 | hcM
      · -- all 3 in K° impossible since only k1, k2 are in L ∩ K°
        have ha12 : a = k1 ∨ a = k2 := by
          rcases List.mem_cons.mp ha'.1 with rfl | h2
          · exact Or.inl rfl
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inr rfl
            · rcases List.mem_cons.mp h3 with rfl | hr
              · dsimp at haK; omega
              · have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hr; omega
        have hb12 : b = k1 ∨ b = k2 := by
          rcases List.mem_cons.mp hb'.1 with rfl | h2
          · exact Or.inl rfl
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inr rfl
            · rcases List.mem_cons.mp h3 with rfl | hr
              · dsimp at hbK; omega
              · have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hr; omega
        have hc12 : c = k1 ∨ c = k2 := by
          rcases List.mem_cons.mp hc'.1 with rfl | h2
          · exact Or.inl rfl
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact Or.inr rfl
            · rcases List.mem_cons.mp h3 with rfl | hr
              · dsimp at hcK; omega
              · have := (mem_finRangeFrom_iff (h := by unfold n f1N; omega)).mp hr; omega
        rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl <;> rcases hc12 with rfl | rfl <;>
          first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
      · exact h0KK c a b hZc hZa hZb hcS haS hbS hc0 haK hbK
      · exact hOneMR_OneK c a hZc hZa hcS haS (by omega) (by omega) haK
      · exact h0KK b a c hZb hZa hZc hbS haS hcS hb0 haK hcK
      · exact absurd (Fin.ext (by omega)) hbc
      · exact hOneMR_OneK c a hZc hZa hcS haS (by omega) (by omega) haK
      · exact hOneMR_OneK b a hZb hZa hbS haS (by omega) (by omega) haK
      · exact hOneMR_OneK b a hZb hZa hbS haS (by omega) (by omega) haK
      · exact hOneMR_OneK b a hZb hZa hbS haS (by omega) (by omega) haK
      · exact h0KK a b c hZa hZb hZc haS hbS hcS ha0 hbK hcK
      · exact absurd (Fin.ext (by omega)) hac
      · exact hOneMR_OneK c b hZc hZb hcS hbS (by omega) (by omega) hbK
      · exact absurd (Fin.ext (by omega)) hab
      · exact absurd (Fin.ext (by omega)) hab
      · exact absurd (Fin.ext (by omega)) hab
      · exact hOneMR_OneK b c hZb hZc hbS hcS (by omega) (by omega) hcK
      · exact absurd (Fin.ext (by omega)) hac
      · exact hTwoMR b c hZb hZc hbS hcS hbc (by omega) (by omega) (by omega) (by omega)
      · exact hOneMR_OneK a b hZa hZb haS hbS (by omega) (by omega) hbK
      · exact hOneMR_OneK a b hZa hZb haS hbS (by omega) (by omega) hbK
      · exact hOneMR_OneK a b hZa hZb haS hbS (by omega) (by omega) hbK
      · exact hOneMR_OneK a c hZa hZc haS hcS (by omega) (by omega) hcK
      · exact absurd (Fin.ext (by omega)) hbc
      · exact hTwoMR a c hZa hZc haS hcS hac (by omega) (by omega) (by omega) (by omega)
      · exact hOneMR_OneK a c hZa hZc haS hcS (by omega) (by omega) hcK
      · exact hTwoMR a b hZa hZb haS hbS hab (by omega) (by omega) (by omega) (by omega)
      · exact hTwoMR a b hZa hZb haS hbS hab (by omega) (by omega) (by omega) (by omega)
  · intro Z hZ
    rcases hZ with hC1 | ⟨⟨miss, hMR⟩, ⟨k, _, hZk⟩⟩ | ⟨_, ⟨k1, _, _, _, _, hZk1, _⟩⟩
    · exact ⟨⟨1, by show 1 < f1N w 0 0; unfold f1N; omega⟩, hC1 _ (by dsimp; omega) (by dsimp; omega)⟩
    · exact ⟨k, hZk⟩
    · exact ⟨k1, hZk1⟩


/-! ## Section 5: General-`a` Diagonal Invariant for `F₁(ω; a, a)` (All `ω ≥ 3`, `a ≥ 1`) -/

namespace F1Diag

/-! ### Unfolded Double-Cover Line `A` of `F₁(ω; a, a) \ B` -/

/-- Index `i ∈ [0 .. 4a + 9]` on the unfolded double-cover line `A` of `F₁(ω; a, a) \ B`. -/
def inB (w a : Nat) (v : Fin (f1N w a a)) : Prop :=
  a + 2 ≤ v.val ∧ v.val ≤ a + w - 1

def inC4 (w a : Nat) (v : Fin (f1N w a a)) : Prop :=
  v.val = a ∨ v.val = a + 1 ∨ v.val = a + w ∨ v.val = a + w + 1

def inCore (w a : Nat) (v : Fin (f1N w a a)) : Prop :=
  a ≤ v.val ∧ v.val ≤ a + w + 1

def inK0 (w a : Nat) (v : Fin (f1N w a a)) : Prop :=
  2 * a + w + 2 ≤ v.val

/-- Map a reduced path index `j ∈ [0 .. 2a + 3]` to its vertex in `F₁(ω; a, a) \ B`. -/
def pathToF1 (w a : Nat) (hw : 3 ≤ w) (j : Nat) (hj : j ≤ 2 * a + 3) : Fin (f1N w a a) :=
  if j ≤ a + 1 then ⟨j, by unfold f1N; omega⟩
  else ⟨j + (w - 2), by unfold f1N; omega⟩

/-- Unfolded double-cover predicate `A(Z, i)` for `0 ≤ i ≤ 4a + 9`. -/
def inA (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop) (i : Nat) : Prop :=
  if h1 : i ≤ 2 * a + 3 then
    Z (pathToF1 w a hw i h1)
  else if h2 : i ≤ 2 * a + 5 then
    ∃ k : Fin (f1N w a a), inK0 w a k ∧ Z k
  else if h3 : i ≤ 4 * a + 9 then
    Z (pathToF1 w a hw (4 * a + 9 - i) (by omega))
  else
    False

/-- `kcnt2 Z` means at least two distinct vertices of `K°` belong to `Z`. -/
def kcnt2 (w a : Nat) (Z : Fin (f1N w a a) → Prop) : Prop :=
  ∃ k₁ k₂ : Fin (f1N w a a), inK0 w a k₁ ∧ inK0 w a k₂ ∧ k₁ ≠ k₂ ∧ Z k₁ ∧ Z k₂

/-- Solid parity-preserving block `[L, R]` in `A(Z, ·)`. -/
def HasBlk (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop) (L R : Nat) : Prop :=
  ∀ i, L ≤ i → i ≤ R → i % 2 = L % 2 → inA w a hw Z i

def ValidA (a p L R : Nat) : Prop :=
  p < 2 ∧ L % 2 = p ∧ R % 2 = p ∧ R ≤ 4 * a + 9 ∧ L + 2 * a + 4 ≤ R

def ValidB (a p L1 R1 L2 R2 : Nat) : Prop :=
  let N := 4 * a + 9
  p < 2 ∧
  L1 % 2 = p ∧ R1 % 2 = p ∧ L2 % 2 = p ∧ R2 % 2 = p ∧
  L1 ≤ R1 ∧ R1 + 2 ≤ L2 ∧ L2 ≤ R2 ∧ R2 ≤ N ∧
  (R1 = L1 → L1 ≤ 1) ∧
  (R2 = L2 → N - 1 ≤ R2) ∧
  L2 ≤ R1 + 2 * a + 4 ∧
  L1 + 2 * a + 6 ≤ R2 ∧
  (N + 1 ≤ R1 + R2 ∨ N - 1 ≤ R2) ∧
  (L1 + L2 ≤ N - 1 ∨ L1 ≤ 1) ∧
  (L2 + 2 * a + 4 ≤ L1 + R1 + R2 ∨ N - 1 ≤ R2) ∧
  (L2 + R2 + L1 + 2 * a + 4 ≤ 2 * N + R1 ∨ L1 ≤ 1)

def Pred2Blk (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop) (p : Nat) : Prop :=
  (∃ L R, ValidA a p L R ∧ HasBlk w a hw Z L R ∧
    ((L = 2 * a + 5 ∨ R = 2 * a + 4) → kcnt2 w a Z)) ∨
  (∃ L1 R1 L2 R2, ValidB a p L1 R1 L2 R2 ∧
    HasBlk w a hw Z L1 R1 ∧ HasBlk w a hw Z L2 R2 ∧
    ((L1 = 2 * a + 5 ∨ R1 = 2 * a + 4 ∨ L2 = 2 * a + 5 ∨ R2 = 2 * a + 4) → kcnt2 w a Z))

/-! ### Basic Adjacency Helpers on `F₁(ω; a, a)` -/

theorem pathToF1_val (w a : Nat) (hw : 3 ≤ w) (j : Nat) (hj : j ≤ 2 * a + 3) :
    (pathToF1 w a hw j hj).val = if j ≤ a + 1 then j else j + (w - 2) := by
  unfold pathToF1
  split <;> rfl

theorem pathToF1_adj_succ (w a : Nat) (hw : 3 ≤ w) (j : Nat) (hj : j + 1 ≤ 2 * a + 3) :
    (F1 w a a).adj (pathToF1 w a hw j (by omega)) (pathToF1 w a hw (j + 1) hj) = true := by
  simp only [F1, f1AdjBool, pathToF1_val, decide_eq_true_eq]
  by_cases h1 : j ≤ a
  · have h1a : j ≤ a + 1 := by omega
    have h1b : j + 1 ≤ a + 1 := by omega
    simp only [h1a, h1b, ↓reduceIte]
    by_cases h0 : j < a
    · exact ⟨by omega, Or.inl ⟨by omega, by omega, Or.inl True.intro⟩⟩
    · exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩
  · by_cases h2 : j = a + 1
    · have h2a : j ≤ a + 1 := by omega
      have h2b : ¬ j + 1 ≤ a + 1 := by omega
      simp only [h2a, h2b, ↓reduceIte]
      exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩
    · have h3a : ¬ j ≤ a + 1 := by omega
      have h3b : ¬ j + 1 ≤ a + 1 := by omega
      simp only [h3a, h3b, ↓reduceIte]
      by_cases h3 : j = a + 2
      · exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩))⟩

theorem c_adj_K0 (w a : Nat) (hw : 3 ≤ w) (k : Fin (f1N w a a)) (hk : inK0 w a k) :
    (F1 w a a).adj (pathToF1 w a hw (2 * a + 3) (by omega)) k = true := by
  simp only [F1, f1AdjBool, pathToF1_val, inK0, decide_eq_true_eq] at hk ⊢
  have hn : ¬ (2 * a + 3 ≤ a + 1) := by omega
  simp only [hn, ↓reduceIte]
  exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩

theorem K0_adj_K0 (w a : Nat) (k₁ k₂ : Fin (f1N w a a))
    (hk₁ : inK0 w a k₁) (hk₂ : inK0 w a k₂) (hne : k₁ ≠ k₂) :
    (F1 w a a).adj k₁ k₂ = true := by
  simp only [F1, f1AdjBool, inK0, decide_eq_true_eq] at hk₁ hk₂ ⊢
  exact ⟨fun h => hne (Fin.ext h), Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩

theorem B_adj_core (w a : Nat) (hw : 3 ≤ w) (b v : Fin (f1N w a a))
    (hb : inB w a b) (hv : inCore w a v) (hne : b ≠ v) :
    (F1 w a a).adj b v = true := by
  simp only [F1, f1AdjBool, inB, inCore, decide_eq_true_eq] at hb hv ⊢
  exact ⟨fun h => hne (Fin.ext h), Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩

/-! ### Lemma 0: Full `c4 ⊆ Z` implies `Pred2Blk w a Z 0` -/

theorem lemma0_c4_pred2blk (w a : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop)
    (hc4 : ∀ v : Fin (f1N w a a), inC4 w a v → Z v) :
    Pred2Blk w a hw Z 0 := by
  right
  by_cases ha : a % 2 = 0
  · refine ⟨a, a + 2, 3 * a + 6, 3 * a + 8, ?_, ?_, ?_, ?_⟩
    · simp only [ValidB]; omega
    · intro i hi1 hi2 hp
      have hhi : i = a ∨ i = a + 2 := by omega
      simp only [inA]
      have h1 : i ≤ 2 * a + 3 := by omega
      simp only [h1, ↓reduceDIte]
      apply hc4
      rcases hhi with rfl | rfl
      · simp only [inC4, pathToF1_val]; split <;> omega
      · simp only [inC4, pathToF1_val]; split <;> omega
    · intro i hi1 hi2 hp
      have hhi : i = 3 * a + 6 ∨ i = 3 * a + 8 := by omega
      simp only [inA]
      have h1 : ¬ i ≤ 2 * a + 3 := by omega
      have h2 : ¬ i ≤ 2 * a + 5 := by omega
      have h3 : i ≤ 4 * a + 9 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      apply hc4
      rcases hhi with rfl | rfl
      · simp only [inC4, pathToF1_val]; split <;> omega
      · simp only [inC4, pathToF1_val]; split <;> omega
    · intro hbad; omega
  · refine ⟨a + 1, a + 3, 3 * a + 7, 3 * a + 9, ?_, ?_, ?_, ?_⟩
    · simp only [ValidB]; omega
    · intro i hi1 hi2 hp
      have hhi : i = a + 1 ∨ i = a + 3 := by omega
      simp only [inA]
      have h1 : i ≤ 2 * a + 3 := by omega
      simp only [h1, ↓reduceDIte]
      apply hc4
      rcases hhi with rfl | rfl
      · simp only [inC4, pathToF1_val]; split <;> omega
      · simp only [inC4, pathToF1_val]; split <;> omega
    · intro i hi1 hi2 hp
      have hhi : i = 3 * a + 7 ∨ i = 3 * a + 9 := by omega
      simp only [inA]
      have h1 : ¬ i ≤ 2 * a + 3 := by omega
      have h2 : ¬ i ≤ 2 * a + 5 := by omega
      have h3 : i ≤ 4 * a + 9 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      apply hc4
      rcases hhi with rfl | rfl
      · simp only [inC4, pathToF1_val]; split <;> omega
      · simp only [inC4, pathToF1_val]; split <;> omega
    · intro hbad; omega

/-! ### Lemma 1: `Pred2Blk` implies at least 2 distinct vertices of `c4` belong to `Z` -/

def HasTwoC4 (w a : Nat) (Z : Fin (f1N w a a) → Prop) : Prop :=
  ∃ u v : Fin (f1N w a a), inC4 w a u ∧ inC4 w a v ∧ u ≠ v ∧ Z u ∧ Z v

/-- Mapping the 4 parity-`p` dots of `T_p` injectively into `c4` vertices of `F₁(ω; a, a)`. -/
theorem inA_Tp_gives_c4 (w a p : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop)
    (i j : Nat) (hij : i < j)
    (hiT : (p = a % 2 ∧ (i = a ∨ i = a + 2 ∨ i = 3 * a + 6 ∨ i = 3 * a + 8)) ∨
           (p ≠ a % 2 ∧ (i = a + 1 ∨ i = a + 3 ∨ i = 3 * a + 7 ∨ i = 3 * a + 9)))
    (hjT : (p = a % 2 ∧ (j = a ∨ j = a + 2 ∨ j = 3 * a + 6 ∨ j = 3 * a + 8)) ∨
           (p ≠ a % 2 ∧ (j = a + 1 ∨ j = a + 3 ∨ j = 3 * a + 7 ∨ j = 3 * a + 9)))
    (hiZ : inA w a hw Z i) (hjZ : inA w a hw Z j) :
    HasTwoC4 w a Z := by
  let idxV : Nat → Fin (f1N w a a) := fun k =>
    if h1 : k ≤ 2 * a + 3 then pathToF1 w a hw k h1
    else if h2 : k ≤ 2 * a + 5 then ⟨0, by unfold f1N; omega⟩
    else pathToF1 w a hw (4 * a + 9 - k) (by omega)
  have hZ : ∀ k, ((p = a % 2 ∧ (k = a ∨ k = a + 2 ∨ k = 3 * a + 6 ∨ k = 3 * a + 8)) ∨
      (p ≠ a % 2 ∧ (k = a + 1 ∨ k = a + 3 ∨ k = 3 * a + 7 ∨ k = 3 * a + 9))) →
      inA w a hw Z k → inC4 w a (idxV k) ∧ Z (idxV k) := by
    intro k hk hA
    simp only [idxV]
    by_cases h1 : k ≤ 2 * a + 3
    · simp only [h1, ↓reduceDIte]
      simp only [inA, h1, ↓reduceDIte] at hA
      refine ⟨?_, hA⟩
      simp only [inC4, pathToF1_val]
      split <;> omega
    · have h2 : ¬ k ≤ 2 * a + 5 := by omega
      have h3 : k ≤ 4 * a + 9 := by omega
      simp only [h1, h2, ↓reduceDIte]
      simp only [inA, h1, h2, h3, ↓reduceDIte] at hA
      refine ⟨?_, hA⟩
      simp only [inC4, pathToF1_val]
      split <;> omega
  rcases hZ i hiT hiZ with ⟨hiC, hiZv⟩
  rcases hZ j hjT hjZ with ⟨hjC, hjZv⟩
  refine ⟨idxV i, idxV j, hiC, hjC, ?_, hiZv, hjZv⟩
  intro heq
  have hval : (idxV i).val = (idxV j).val := congrArg Fin.val heq
  simp only [idxV] at hval
  rcases hiT with ⟨hpa, hi4⟩ | ⟨hpa, hi4⟩ <;> rcases hjT with ⟨hpb, hj4⟩ | ⟨hpb, hj4⟩
  · rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
      (try omega) <;>
      (split at hval <;> try split at hval <;> try split at hval <;> try split at hval) <;>
      simp only [pathToF1_val] at hval <;> (try split at hval) <;> (try split at hval) <;> omega
  · omega
  · omega
  · rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
      (try omega) <;>
      (split at hval <;> try split at hval <;> try split at hval <;> try split at hval) <;>
      simp only [pathToF1_val] at hval <;> (try split at hval) <;> (try split at hval) <;> omega

/-- Pure-Nat helper: any `ValidB` covers at least two of `{t0, t0+2, t1, t1+2}`. -/
private theorem validB_not_miss_three (a p L1 R1 L2 R2 t0 t1 x y z : Nat)
    (hVB : ValidB a p L1 R1 L2 R2)
    (ht0 : t0 = a ∨ t0 = a + 1)
    (ht1 : t1 = t0 + 2 * a + 6)
    (hpx : x % 2 = p) (hpy : y % 2 = p) (hpz : z % 2 = p)
    (hxyz : (x = t0 ∧ y = t0 + 2 ∧ z = t1) ∨
            (x = t0 ∧ y = t0 + 2 ∧ z = t1 + 2) ∨
            (x = t0 ∧ y = t1 ∧ z = t1 + 2) ∨
            (x = t0 + 2 ∧ y = t1 ∧ z = t1 + 2))
    (hx : x < L1 ∨ (R1 < x ∧ x < L2) ∨ R2 < x)
    (hy : y < L1 ∨ (R1 < y ∧ y < L2) ∨ R2 < y)
    (hz : z < L1 ∨ (R1 < z ∧ z < L2) ∨ R2 < z) : False := by
  rcases hVB with ⟨hp, hL1p, hR1p, hL2p, hR2p, hLR1, hGapLo, hLR2, hR2N, hS1, hS2, hGapHi, hSpan, hRR, hLL, _, _⟩
  have hStep : ∀ u v, u % 2 = p → v % 2 = p → u < v → u + 2 ≤ v := fun _ _ hu hv h => by omega
  have hx' : x + 2 ≤ L1 ∨ (R1 + 2 ≤ x ∧ x + 2 ≤ L2) ∨ R2 + 2 ≤ x := by
    rcases hx with h | ⟨h1, h2⟩ | h
    · exact Or.inl (hStep x L1 hpx hL1p h)
    · exact Or.inr (Or.inl ⟨hStep R1 x hR1p hpx h1, hStep x L2 hpx hL2p h2⟩)
    · exact Or.inr (Or.inr (hStep R2 x hR2p hpx h))
  have hy' : y + 2 ≤ L1 ∨ (R1 + 2 ≤ y ∧ y + 2 ≤ L2) ∨ R2 + 2 ≤ y := by
    rcases hy with h | ⟨h1, h2⟩ | h
    · exact Or.inl (hStep y L1 hpy hL1p h)
    · exact Or.inr (Or.inl ⟨hStep R1 y hR1p hpy h1, hStep y L2 hpy hL2p h2⟩)
    · exact Or.inr (Or.inr (hStep R2 y hR2p hpy h))
  have hz' : z + 2 ≤ L1 ∨ (R1 + 2 ≤ z ∧ z + 2 ≤ L2) ∨ R2 + 2 ≤ z := by
    rcases hz with h | ⟨h1, h2⟩ | h
    · exact Or.inl (hStep z L1 hpz hL1p h)
    · exact Or.inr (Or.inl ⟨hStep R1 z hR1p hpz h1, hStep z L2 hpz hL2p h2⟩)
    · exact Or.inr (Or.inr (hStep R2 z hR2p hpz h))
  clear hStep hp hL1p hR1p hL2p hR2p hpx hpy hpz hx hy hz hS1 hS2
  have ht0lo : a ≤ t0 := by rcases ht0 with rfl | rfl <;> omega
  have ht0hi : t0 ≤ a + 1 := by rcases ht0 with rfl | rfl <;> omega
  clear ht0
  rcases hxyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hy' with hy1 | ⟨hy2a, hy2b⟩ | hy3 <;>
  rcases hx' with hx1 | ⟨hx2a, hx2b⟩ | hx3 <;>
  rcases hz' with hz1 | ⟨hz2a, hz2b⟩ | hz3 <;>
  (try omega) <;>
  (rcases hRR with hRR | hRR <;> rcases hLL with hLL | hLL <;> omega)

theorem lemma1_pred2blk_c4_two (w a p : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (hP : Pred2Blk w a hw Z p) :
    HasTwoC4 w a Z := by
  have hCore : ∀ (t0 t1 : Nat),
      t0 % 2 = p → t1 % 2 = p →
      ((p = a % 2 ∧ t0 = a ∧ t1 = 3 * a + 6) ∨ (p ≠ a % 2 ∧ t0 = a + 1 ∧ t1 = 3 * a + 7)) →
      HasTwoC4 w a Z := by
    intro t0 t1 ht0p ht1p hts
    have hTmem : ∀ k, (k = t0 ∨ k = t0 + 2 ∨ k = t1 ∨ k = t1 + 2) →
        (p = a % 2 ∧ (k = a ∨ k = a + 2 ∨ k = 3 * a + 6 ∨ k = 3 * a + 8)) ∨
        (p ≠ a % 2 ∧ (k = a + 1 ∨ k = a + 3 ∨ k = 3 * a + 7 ∨ k = 3 * a + 9)) := by
      intro k hk
      rcases hts with ⟨hpa, rfl, rfl⟩ | ⟨hpa, rfl, rfl⟩
      · left; exact ⟨hpa, by omega⟩
      · right; exact ⟨hpa, by omega⟩
    have hpair : ∀ (i j : Nat), i < j →
        (i = t0 ∨ i = t0 + 2 ∨ i = t1 ∨ i = t1 + 2) →
        (j = t0 ∨ j = t0 + 2 ∨ j = t1 ∨ j = t1 + 2) →
        inA w a hw Z i → inA w a hw Z j → HasTwoC4 w a Z := fun i j hij hi hj hAi hAj =>
      inA_Tp_gives_c4 w a p hw Z i j hij (hTmem i hi) (hTmem j hj) hAi hAj
    rcases hP with ⟨L, R, hVA, hBlk, _⟩ | ⟨L1, R1, L2, R2, hVB, hB1, hB2, _⟩
    · rcases hVA with ⟨hp, hLp, hRp, hRN, hLen⟩
      by_cases h1 : L ≤ t0
      · exact hpair t0 (t0 + 2) (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (hBlk t0 h1 (by omega) (by omega))
          (hBlk (t0 + 2) (by omega) (by omega) (by omega))
      · by_cases h2 : L ≤ t0 + 2
        · exact hpair (t0 + 2) t1 (by omega)
            (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
            (hBlk (t0 + 2) h2 (by omega) (by omega))
            (hBlk t1 (by omega) (by omega) (by omega))
        · exact hpair t1 (t1 + 2) (by omega)
            (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
            (hBlk t1 (by omega) (by omega) (by omega))
            (hBlk (t1 + 2) (by omega) (by omega) (by omega))
    · have hL1p : L1 % 2 = p := hVB.2.1
      have hL2p : L2 % 2 = p := hVB.2.2.2.1
      have hMem : ∀ k, k % 2 = p → ((L1 ≤ k ∧ k ≤ R1) ∨ (L2 ≤ k ∧ k ≤ R2)) → inA w a hw Z k := by
        intro k hkp h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hB1 k h1 h2 (by omega)
        · exact hB2 k h1 h2 (by omega)
      let inW (k : Nat) : Prop := (L1 ≤ k ∧ k ≤ R1) ∨ (L2 ≤ k ∧ k ≤ R2)
      have hNotInW : ∀ k, ¬ inW k → k < L1 ∨ (R1 < k ∧ k < L2) ∨ R2 < k := by
        intro k hk
        simp only [inW] at hk
        by_cases h1 : k < L1
        · exact Or.inl h1
        · by_cases h2 : k ≤ R1
          · exact False.elim (hk (Or.inl ⟨by omega, h2⟩))
          · by_cases h3 : k < L2
            · exact Or.inr (Or.inl ⟨by omega, h3⟩)
            · by_cases h4 : k ≤ R2
              · exact False.elim (hk (Or.inr ⟨by omega, h4⟩))
              · exact Or.inr (Or.inr (by omega))
      have ht0v : t0 = a ∨ t0 = a + 1 := by
        rcases hts with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      have ht1v : t1 = t0 + 2 * a + 6 := by rcases hts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega
      have hTwo : ∀ (x y z : Nat),
          ((x = t0 ∧ y = t0 + 2 ∧ z = t1) ∨
           (x = t0 ∧ y = t0 + 2 ∧ z = t1 + 2) ∨
           (x = t0 ∧ y = t1 ∧ z = t1 + 2) ∨
           (x = t0 + 2 ∧ y = t1 ∧ z = t1 + 2)) →
          ¬ (¬ inW x ∧ ¬ inW y ∧ ¬ inW z) := by
        intro x y z hxyz ⟨hx, hy, hz⟩
        have hpx : x % 2 = p := by rcases hxyz with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
        have hpy : y % 2 = p := by rcases hxyz with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        have hpz : z % 2 = p := by rcases hxyz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
        exact validB_not_miss_three a p L1 R1 L2 R2 t0 t1 x y z hVB ht0v ht1v hpx hpy hpz hxyz
          (hNotInW x hx) (hNotInW y hy) (hNotInW z hz)
      have hPair4 : (inW t0 ∧ inW (t0 + 2)) ∨ (inW t0 ∧ inW t1) ∨ (inW t0 ∧ inW (t1 + 2)) ∨
          (inW (t0 + 2) ∧ inW t1) ∨ (inW (t0 + 2) ∧ inW (t1 + 2)) ∨ (inW t1 ∧ inW (t1 + 2)) := by
        by_cases c0 : inW t0
        · by_cases c1 : inW (t0 + 2)
          · exact Or.inl ⟨c0, c1⟩
          · by_cases c2 : inW t1
            · exact Or.inr (Or.inl ⟨c0, c2⟩)
            · by_cases c3 : inW (t1 + 2)
              · exact Or.inr (Or.inr (Or.inl ⟨c0, c3⟩))
              · exact False.elim (hTwo (t0 + 2) t1 (t1 + 2) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) ⟨c1, c2, c3⟩)
        · by_cases c1 : inW (t0 + 2)
          · by_cases c2 : inW t1
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2⟩)))
            · by_cases c3 : inW (t1 + 2)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c3⟩))))
              · exact False.elim (hTwo t0 t1 (t1 + 2) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) ⟨c0, c2, c3⟩)
          · by_cases c2 : inW t1
            · by_cases c3 : inW (t1 + 2)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c2, c3⟩))))
              · exact False.elim (hTwo t0 (t0 + 2) (t1 + 2) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) ⟨c0, c1, c3⟩)
            · exact False.elim (hTwo t0 (t0 + 2) t1 (Or.inl ⟨rfl, rfl, rfl⟩) ⟨c0, c1, c2⟩)
      rcases hPair4 with ⟨c0, c1⟩ | ⟨c0, c2⟩ | ⟨c0, c3⟩ | ⟨c1, c2⟩ | ⟨c1, c3⟩ | ⟨c2, c3⟩
      · exact hpair t0 (t0 + 2) (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (hMem t0 ht0p c0) (hMem (t0 + 2) (by omega) c1)
      · exact hpair t0 t1 (by rcases hts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega)
          (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
          (hMem t0 ht0p c0) (hMem t1 ht1p c2)
      · exact hpair t0 (t1 + 2) (by rcases hts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega)
          (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
          (hMem t0 ht0p c0) (hMem (t1 + 2) (by omega) c3)
      · exact hpair (t0 + 2) t1 (by rcases hts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega)
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
          (hMem (t0 + 2) (by omega) c1) (hMem t1 ht1p c2)
      · exact hpair (t0 + 2) (t1 + 2) (by rcases hts with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega)
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))
          (hMem (t0 + 2) (by omega) c1) (hMem (t1 + 2) (by omega) c3)
      · exact hpair t1 (t1 + 2) (by omega) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
          (hMem t1 ht1p c2) (hMem (t1 + 2) (by omega) c3)
  have hp : p < 2 := by
    rcases hP with ⟨_, _, hVA, _, _⟩ | ⟨_, _, _, _, hVB, _, _, _⟩
    · exact hVA.1
    · exact hVB.1
  by_cases hpa : p = a % 2
  · exact hCore a (3 * a + 6) (by omega) (by omega) (Or.inl ⟨hpa, rfl, rfl⟩)
  · exact hCore (a + 1) (3 * a + 7) (by omega) (by omega) (Or.inr ⟨hpa, rfl, rfl⟩)

/-! ### Lemma 2: Exact 1-Shot Closure of `Pred2Blk` -/

/-- Unique parity-`p` index on the double-cover line `[0 .. 4a + 9]` corresponding to a
vertex `s0 ∉ B` (returns `none` when `s0 ∈ B`). -/
def vToIdx (w a p : Nat) (s0 : Fin (f1N w a a)) : Option Nat :=
  if s0.val ≤ a + 1 then
    some (if s0.val % 2 = p then s0.val else 4 * a + 9 - s0.val)
  else if s0.val ≤ a + w - 1 then
    none
  else if s0.val ≤ 2 * a + w + 1 then
    let j := s0.val - (w - 2)
    some (if j % 2 = p then j else 4 * a + 9 - j)
  else
    some (if p = 0 then 2 * a + 4 else 2 * a + 5)

theorem vToIdx_pathToF1 (w a p : Nat) (hw : 3 ≤ w) (hp : p < 2)
    (i : Nat) (hi : i ≤ 4 * a + 9) (hip : i % 2 = p)
    (s0 : Fin (f1N w a a)) :
    (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 = s0 → vToIdx w a p s0 = some i) ∧
    (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → inK0 w a s0 → vToIdx w a p s0 = some i) ∧
    (∀ h1 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) = s0 →
      vToIdx w a p s0 = some i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 heq
    have hval : s0.val = (pathToF1 w a hw i h1).val := congrArg Fin.val heq.symm
    rw [pathToF1_val] at hval
    simp only [vToIdx]
    by_cases hle : i ≤ a + 1
    · simp only [hle, ↓reduceIte] at hval
      have h1' : s0.val ≤ a + 1 := by omega
      simp only [h1', ↓reduceIte]
      congr 1; split <;> omega
    · simp only [hle, ↓reduceIte] at hval
      have h1' : ¬ s0.val ≤ a + 1 := by omega
      have h2' : ¬ s0.val ≤ a + w - 1 := by omega
      have h3' : s0.val ≤ 2 * a + w + 1 := by omega
      simp only [h1', h2', h3', ↓reduceIte]
      congr 1; split <;> omega
  · intro hlo hhi hk
    simp only [inK0] at hk
    simp only [vToIdx]
    have h1' : ¬ s0.val ≤ a + 1 := by omega
    have h2' : ¬ s0.val ≤ a + w - 1 := by omega
    have h3' : ¬ s0.val ≤ 2 * a + w + 1 := by omega
    simp only [h1', h2', h3', ↓reduceIte]
    congr 1; split <;> omega
  · intro h1 heq
    have hval : s0.val = (pathToF1 w a hw (4 * a + 9 - i) (by omega)).val := congrArg Fin.val heq.symm
    rw [pathToF1_val] at hval
    simp only [vToIdx]
    by_cases hle : 4 * a + 9 - i ≤ a + 1
    · simp only [hle, ↓reduceIte] at hval
      have h1' : s0.val ≤ a + 1 := by omega
      simp only [h1', ↓reduceIte]
      congr 1; split <;> omega
    · simp only [hle, ↓reduceIte] at hval
      have h1' : ¬ s0.val ≤ a + 1 := by omega
      have h2' : ¬ s0.val ≤ a + w - 1 := by omega
      have h3' : s0.val ≤ 2 * a + w + 1 := by omega
      simp only [h1', h2', h3', ↓reduceIte]
      congr 1; split <;> omega

/-- Effective killed index on parity `p` of the double-cover line under at most one shot `s0 ∉ B`. -/
noncomputable def effKill (w a p : Nat) (Z : Fin (f1N w a a) → Prop) (s0 : Fin (f1N w a a)) : Option Nat :=
  @ite _ (inK0 w a s0 ∧ kcnt2 w a Z) (Classical.propDecidable _) none (vToIdx w a p s0)

/-- Pointwise propagation on the unfolded double-cover line `A`: any surviving index `i`
expands to `i - 1` (if `i > 0`) and `i + 1` (if `i < 4a + 9`), and `i ∈ {2a+3, 2a+6}` seeds `kcnt2`. -/
theorem inA_step_point (w a p : Nat) (hw : 3 ≤ w) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (s0 : Fin (f1N w a a)) (hS : ∀ v, ¬ inB w a v → v ∈ S → v = s0)
    (i : Nat) (hi : i ≤ 4 * a + 9) (hip : i % 2 = p)
    (hAi : inA w a hw Z i) (hAlive : some i ≠ effKill w a p Z s0) :
    (0 < i → inA w a hw (step (F1 w a a) Z S) (i - 1)) ∧
    (i < 4 * a + 9 → inA w a hw (step (F1 w a a) Z S) (i + 1)) ∧
    ((i = 2 * a + 3 ∨ i = 2 * a + 6) → kcnt2 w a (step (F1 w a a) Z S)) := by
  have hK0_pair : ∀ u : Fin (f1N w a a), Z u → u ∉ S →
      (∀ k, inK0 w a k → (F1 w a a).adj u k = true) →
      kcnt2 w a (step (F1 w a a) Z S) := by
    intro u hZu huS hadj
    let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
    let k2 : Fin (f1N w a a) := ⟨2 * a + w + 3, by unfold f1N; omega⟩
    refine ⟨k1, k2, by simp [inK0, k1], by simp [inK0, k2], ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; simp [k1, k2] at this
    · exact ⟨u, hZu, huS, hadj k1 (by simp [inK0, k1])⟩
    · exact ⟨u, hZu, huS, hadj k2 (by simp [inK0, k2])⟩
  have hPathNotB : ∀ (j : Nat) (hj : j ≤ 2 * a + 3), ¬ inB w a (pathToF1 w a hw j hj) := by
    intro j hj hB
    simp only [inB, pathToF1_val] at hB
    split at hB <;> omega
  have hK0NotB : ∀ k : Fin (f1N w a a), inK0 w a k → ¬ inB w a k := by
    intro k hk hB; simp only [inK0, inB] at hk hB; omega
  have hMap := vToIdx_pathToF1 w a p hw hp i hi hip s0
  by_cases h1 : i ≤ 2 * a + 3
  · simp only [inA, h1, ↓reduceDIte] at hAi
    have huS : pathToF1 w a hw i h1 ∉ S := by
      intro hmem
      have heq := hS _ (hPathNotB i h1) hmem
      have hv := hMap.1 h1 heq
      apply hAlive
      simp only [effKill]
      have hnK : ¬ inK0 w a s0 := by
        have hval : s0.val = (pathToF1 w a hw i h1).val := congrArg Fin.val heq.symm
        rw [pathToF1_val] at hval; simp only [inK0]; split at hval <;> omega
      rw [ite_eq_right (fun h => False.elim (hnK h.1)), hv]
    refine ⟨?_, ?_, ?_⟩
    · intro hpos
      have h1' : i - 1 ≤ 2 * a + 3 := by omega
      simp only [inA, h1', ↓reduceDIte]
      refine ⟨pathToF1 w a hw i h1, hAi, huS, ?_⟩
      rw [(F1 w a a).symm]
      have hEq : pathToF1 w a hw (i - 1 + 1) (by omega) = pathToF1 w a hw i h1 := by
        apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
      rw [← hEq]
      exact pathToF1_adj_succ w a hw (i - 1) (by omega)
    · intro _
      by_cases hlt : i < 2 * a + 3
      · have h1' : i + 1 ≤ 2 * a + 3 := by omega
        simp only [inA, h1', ↓reduceDIte]
        exact ⟨pathToF1 w a hw i h1, hAi, huS, pathToF1_adj_succ w a hw i h1'⟩
      · have hiEq : i = 2 * a + 3 := by omega
        have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
        have h2' : i + 1 ≤ 2 * a + 5 := by omega
        simp only [inA, h1', h2', ↓reduceDIte]
        let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
        refine ⟨k1, by simp [inK0, k1], pathToF1 w a hw i h1, hAi, huS, ?_⟩
        have hEq : pathToF1 w a hw i h1 = pathToF1 w a hw (2 * a + 3) (by omega) := by
          apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
        rw [hEq]
        exact c_adj_K0 w a hw k1 (by simp [inK0, k1])
    · intro hiC
      have hiEq : i = 2 * a + 3 := by omega
      apply hK0_pair (pathToF1 w a hw i h1) hAi huS
      intro k hk
      have hEq : pathToF1 w a hw i h1 = pathToF1 w a hw (2 * a + 3) (by omega) := by
        apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
      rw [hEq]; exact c_adj_K0 w a hw k hk
  · by_cases h2 : i ≤ 2 * a + 5
    · simp only [inA, h1, h2, ↓reduceDIte] at hAi
      have hSurv : ∃ k : Fin (f1N w a a), inK0 w a k ∧ Z k ∧ k ∉ S := by
        by_cases hk2 : kcnt2 w a Z
        · rcases hk2 with ⟨k1, k2, hk1, hk2', hne, hZk1, hZk2⟩
          by_cases h1S : k1 ∈ S
          · refine ⟨k2, hk2', hZk2, ?_⟩
            intro h2S
            have e1 := hS k1 (hK0NotB k1 hk1) h1S
            have e2 := hS k2 (hK0NotB k2 hk2') h2S
            exact hne (e1.trans e2.symm)
          · exact ⟨k1, hk1, hZk1, h1S⟩
        · rcases hAi with ⟨k, hk, hZk⟩
          refine ⟨k, hk, hZk, ?_⟩
          intro hkS
          have heq := hS k (hK0NotB k hk) hkS
          have hv := hMap.2.1 (by omega) h2 (heq ▸ hk)
          apply hAlive
          simp only [effKill]
          rw [ite_eq_right (fun h => False.elim (hk2 h.2)), hv]
      rcases hSurv with ⟨k, hk, hZk, hkS⟩
      have hHitK : ∃ k' : Fin (f1N w a a), inK0 w a k' ∧ step (F1 w a a) Z S k' := by
        let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
        let k2 : Fin (f1N w a a) := ⟨2 * a + w + 3, by unfold f1N; omega⟩
        by_cases heq : k = k1
        · exact ⟨k2, by simp [inK0, k2], k, hZk, hkS, K0_adj_K0 w a k k2 hk (by simp [inK0, k2]) (by rw [heq]; intro h; have := congrArg Fin.val h; simp [k1, k2] at this)⟩
        · exact ⟨k1, by simp [inK0, k1], k, hZk, hkS, K0_adj_K0 w a k k1 hk (by simp [inK0, k1]) heq⟩
      have hHitC : step (F1 w a a) Z S (pathToF1 w a hw (2 * a + 3) (by omega)) := by
        refine ⟨k, hZk, hkS, ?_⟩
        rw [(F1 w a a).symm]
        exact c_adj_K0 w a hw k hk
      refine ⟨?_, ?_, ?_⟩
      · intro _
        by_cases hi4 : i = 2 * a + 4
        · have h1' : i - 1 ≤ 2 * a + 3 := by omega
          simp only [inA, h1', ↓reduceDIte]
          have hEq : pathToF1 w a hw (i - 1) h1' = pathToF1 w a hw (2 * a + 3) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]; exact hHitC
        · have h1' : ¬ i - 1 ≤ 2 * a + 3 := by omega
          have h2' : i - 1 ≤ 2 * a + 5 := by omega
          simp only [inA, h1', h2', ↓reduceDIte]
          exact hHitK
      · intro _
        by_cases hi4 : i = 2 * a + 4
        · have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
          have h2' : i + 1 ≤ 2 * a + 5 := by omega
          simp only [inA, h1', h2', ↓reduceDIte]
          exact hHitK
        · have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
          have h2' : ¬ i + 1 ≤ 2 * a + 5 := by omega
          have h3' : i + 1 ≤ 4 * a + 9 := by omega
          simp only [inA, h1', h2', h3', ↓reduceDIte]
          have hEq : pathToF1 w a hw (4 * a + 9 - (i + 1)) (by omega) = pathToF1 w a hw (2 * a + 3) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]; exact hHitC
      · intro hiC; omega
    · simp only [inA, h1, h2, hi, ↓reduceDIte] at hAi
      have huS : pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S := by
        intro hmem
        have heq := hS _ (hPathNotB _ (by omega)) hmem
        have hv := hMap.2.2 (by omega) heq
        apply hAlive
        simp only [effKill]
        have hnK : ¬ inK0 w a s0 := by
          have hval : s0.val = (pathToF1 w a hw (4 * a + 9 - i) (by omega)).val := congrArg Fin.val heq.symm
          rw [pathToF1_val] at hval; simp only [inK0]; split at hval <;> omega
        rw [ite_eq_right (fun h => False.elim (hnK h.1)), hv]
      refine ⟨?_, ?_, ?_⟩
      · intro _
        by_cases hi6 : i = 2 * a + 6
        · have h1' : ¬ i - 1 ≤ 2 * a + 3 := by omega
          have h2' : i - 1 ≤ 2 * a + 5 := by omega
          simp only [inA, h1', h2', ↓reduceDIte]
          let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
          refine ⟨k1, by simp [inK0, k1], pathToF1 w a hw (4 * a + 9 - i) (by omega), hAi, huS, ?_⟩
          have hEq : pathToF1 w a hw (4 * a + 9 - i) (by omega) = pathToF1 w a hw (2 * a + 3) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]; exact c_adj_K0 w a hw k1 (by simp [inK0, k1])
        · have h1' : ¬ i - 1 ≤ 2 * a + 3 := by omega
          have h2' : ¬ i - 1 ≤ 2 * a + 5 := by omega
          have h3' : i - 1 ≤ 4 * a + 9 := by omega
          simp only [inA, h1', h2', h3', ↓reduceDIte]
          refine ⟨pathToF1 w a hw (4 * a + 9 - i) (by omega), hAi, huS, ?_⟩
          have hEq : pathToF1 w a hw (4 * a + 9 - (i - 1)) (by omega) =
              pathToF1 w a hw (4 * a + 9 - i + 1) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]
          exact pathToF1_adj_succ w a hw (4 * a + 9 - i) (by omega)
      · intro hlt
        have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
        have h2' : ¬ i + 1 ≤ 2 * a + 5 := by omega
        have h3' : i + 1 ≤ 4 * a + 9 := by omega
        simp only [inA, h1', h2', h3', ↓reduceDIte]
        refine ⟨pathToF1 w a hw (4 * a + 9 - i) (by omega), hAi, huS, ?_⟩
        rw [(F1 w a a).symm]
        have hEq : pathToF1 w a hw (4 * a + 9 - (i + 1) + 1) (by omega) =
            pathToF1 w a hw (4 * a + 9 - i) (by omega) := by
          apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
        rw [← hEq]
        exact pathToF1_adj_succ w a hw (4 * a + 9 - (i + 1)) (by omega)
      · intro hiC
        have hiEq : i = 2 * a + 6 := by omega
        apply hK0_pair (pathToF1 w a hw (4 * a + 9 - i) (by omega)) hAi huS
        intro k hk
        have hEq : pathToF1 w a hw (4 * a + 9 - i) (by omega) = pathToF1 w a hw (2 * a + 3) (by omega) := by
          apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
        rw [hEq]; exact c_adj_K0 w a hw k hk

/-- Block propagation under 1 shot: `[L, R]` minus at most one killed index `x` expands to `[nL, nR]`,
and automatically supplies `kcnt2` whenever `nL = 2a + 5` or `nR = 2a + 4`. -/
theorem hasBlk_step1 (w a p : Nat) (hw : 3 ≤ w) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (s0 : Fin (f1N w a a)) (hS : ∀ v, ¬ inB w a v → v ∈ S → v = s0)
    (L R : Nat) (hLp : L % 2 = p) (hRp : R % 2 = p) (hLR : L ≤ R) (hRN : R ≤ 4 * a + 9)
    (hBlk : HasBlk w a hw Z L R) :
    let x := effKill w a p Z s0
    let aL := if x = some L then L + 2 else L
    let aR := if x = some R then R - 2 else R
    let nL := if aL = 0 then 1 else aL - 1
    let nR := if aR = 4 * a + 9 then 4 * a + 8 else aR + 1
    aL ≤ aR →
      HasBlk w a hw (step (F1 w a a) Z S) nL nR ∧
      ((nL = 2 * a + 5 ∨ nR = 2 * a + 4) → kcnt2 w a (step (F1 w a a) Z S)) := by
  intro x aL aR nL nR haLR
  have hR_ge2 : x = some R → 2 ≤ R := by
    intro hxR
    by_cases hlt : 2 ≤ R
    · exact hlt
    · exfalso
      have hEqLR : L = R := by omega
      have hxL : x = some L := by rw [hxR, hEqLR]
      dsimp only [aL, aR] at haLR
      simp only [eq_true hxL, eq_true hxR, ↓reduceIte] at haLR
      omega
  have haL_ge : L ≤ aL := by dsimp [aL]; split <;> omega
  have haR_le : aR ≤ R := by dsimp [aR]; split <;> omega
  have haL_ne : some aL ≠ x := by
    dsimp [aL]; split
    · rename_i h; rw [h]; intro heq; injection heq with heq'; omega
    · rename_i h; exact fun heq => h heq.symm
  have haR_ne : some aR ≠ x := by
    dsimp [aR]; split
    · rename_i h; have := hR_ge2 h; rw [h]; intro heq; injection heq with heq'; omega
    · rename_i h; exact fun heq => h heq.symm
  have haLp : aL % 2 = p := by dsimp [aL]; split <;> omega
  have haRp : aR % 2 = p := by
    dsimp [aR]; split
    · rename_i h; have := hR_ge2 h; omega
    · omega
  have hnLp : nL % 2 = 1 - p := by dsimp [nL]; split <;> omega
  have hnL_ge : aL ≤ nL + 1 := by dsimp [nL]; split <;> omega
  have hnR_le : nR ≤ aR + 1 := by dsimp [nR]; split <;> omega
  have hnR_bd : nR ≤ 4 * a + 9 := by dsimp [nR]; split <;> omega
  refine ⟨?_, ?_⟩
  · intro j hj1 hj2 hjp
    have hjp' : j % 2 = 1 - p := by omega
    by_cases hLeft : aL ≤ j - 1 ∧ 0 < j ∧ some (j - 1) ≠ x
    · have hjm1_le : j - 1 ≤ aR := by
        dsimp [nR] at hj2; split at hj2 <;> omega
      have hPt := inA_step_point w a p hw hp Z S s0 hS (j - 1) (by omega) (by omega)
        (hBlk (j - 1) (by omega) (by omega) (by omega)) hLeft.2.2
      have hStep := hPt.2.1 (by omega)
      have hEq : j - 1 + 1 = j := by omega
      rwa [hEq] at hStep
    · have hRight_le : j + 1 ≤ aR := by
        dsimp [nL, nR] at hj1 hj2
        by_cases hA : aL = 0 <;> by_cases hB : aR = 4 * a + 9
        · simp only [hA, hB, ↓reduceIte] at hj1 hj2
          by_cases hje : j = 1
          · omega
          · by_cases hxeq : some (j - 1) = x
            · have : j - 1 ≠ aR := fun heq => haR_ne (heq ▸ hxeq)
              omega
            · exfalso; exact hLeft ⟨by omega, by omega, hxeq⟩
        · simp only [hA, hB, ↓reduceIte] at hj1 hj2
          by_cases hje : j = 1
          · by_cases hxeq : some 0 = x
            · exfalso; exact haL_ne (hA.symm ▸ hxeq)
            · exfalso; exact hLeft ⟨by omega, by omega, by simpa [hje] using hxeq⟩
          · by_cases hxeq : some (j - 1) = x
            · have : j - 1 ≠ aR := fun heq => haR_ne (heq ▸ hxeq)
              omega
            · exfalso; exact hLeft ⟨by omega, by omega, hxeq⟩
        · simp only [hA, hB, ↓reduceIte] at hj1 hj2
          by_cases hje : j + 1 = aL
          · omega
          · by_cases hxeq : some (j - 1) = x
            · have : j - 1 ≠ aR := fun heq => haR_ne (heq ▸ hxeq)
              omega
            · exfalso; exact hLeft ⟨by omega, by omega, hxeq⟩
        · simp only [hA, hB, ↓reduceIte] at hj1 hj2
          by_cases hje : j + 1 = aL
          · omega
          · by_cases hxeq : some (j - 1) = x
            · have : j - 1 ≠ aR := fun heq => haR_ne (heq ▸ hxeq)
              omega
            · exfalso; exact hLeft ⟨by omega, by omega, hxeq⟩
      have hRight_ne : some (j + 1) ≠ x := by
        intro heq
        apply hLeft
        have hneL : j + 1 ≠ aL := fun h => haL_ne (h ▸ heq)
        have hge : aL ≤ j - 1 := by dsimp [nL] at hj1; split at hj1 <;> omega
        refine ⟨hge, by omega, ?_⟩
        intro heq'
        have hEq := heq.trans heq'.symm
        injection hEq with hEq'
        omega
      have hPt := inA_step_point w a p hw hp Z S s0 hS (j + 1) (by omega) (by omega)
        (hBlk (j + 1) (by omega) (by omega) (by omega)) hRight_ne
      have hStep := hPt.1 (by omega)
      have hEq : j + 1 - 1 = j := by omega
      rwa [hEq] at hStep
  · intro hEnd
    rcases hEnd with hL5 | hR4
    · have haL6 : aL = 2 * a + 6 := by dsimp [nL] at hL5; split at hL5 <;> omega
      have hPt := inA_step_point w a p hw hp Z S s0 hS aL (by omega) haLp
        (hBlk aL haL_ge (by omega) (by omega)) haL_ne
      exact hPt.2.2 (Or.inr haL6)
    · have haR3 : aR = 2 * a + 3 := by dsimp [nR] at hR4; split at hR4 <;> omega
      have hPt := inA_step_point w a p hw hp Z S s0 hS aR (by omega) haRp
        (hBlk aR (by omega) haR_le (by omega)) haR_ne
      exact hPt.2.2 (Or.inl haR3)

/-- Helper: merging two adjacent or overlapping blocks `[L1, R1]` and `[L2, R2]` of the same parity. -/
theorem hasBlk_merge (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop)
    (L1 R1 L2 R2 : Nat) (hP : L1 % 2 = L2 % 2) (hR1p : R1 % 2 = L1 % 2)
    (hAdj : L2 ≤ R1 + 2) (hB1 : HasBlk w a hw Z L1 R1) (hB2 : HasBlk w a hw Z L2 R2) :
    HasBlk w a hw Z L1 R2 := by
  intro i hi1 hi2 hip
  by_cases hle : i ≤ R1
  · exact hB1 i hi1 hle hip
  · exact hB2 i (by omega) hi2 (by omega)

/-- When `kcnt2 w a Z` holds, `effKill` can never equal the `K°` indices `2a + 4` or `2a + 5`. -/
theorem effKill_ne_K0 (w a p : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (s0 : Fin (f1N w a a))
    (hk2 : kcnt2 w a Z) :
    effKill w a p Z s0 ≠ some (2 * a + 4) ∧ effKill w a p Z s0 ≠ some (2 * a + 5) := by
  by_cases hK : inK0 w a s0
  · have hEq : effKill w a p Z s0 = none := by
      simp only [effKill, eq_true (And.intro hK hk2), ↓reduceIte]
    rw [hEq]; exact ⟨by intro h; injection h, by intro h; injection h⟩
  · have hEq : effKill w a p Z s0 = vToIdx w a p s0 := by
      simp only [effKill]; exact ite_eq_right (fun h => False.elim (hK h.1))
    rw [hEq]
    simp only [inK0] at hK
    simp only [vToIdx]
    by_cases h1 : s0.val ≤ a + 1
    · simp only [h1, ↓reduceIte]
      constructor <;> (intro h; injection h with h'; split at h' <;> omega)
    · by_cases h2 : s0.val ≤ a + w - 1
      · simp only [h1, h2, ↓reduceIte]; exact ⟨by intro h; injection h, by intro h; injection h⟩
      · have h3 : s0.val ≤ 2 * a + w + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte]
        constructor <;> (intro h; injection h with h'; split at h' <;> omega)

/-- Pure-Nat arithmetic closure of `ValidA` under 1-shot block stepping. -/
private theorem validA_step1_arith (a p L R : Nat) (x : Option Nat)
    (hVA : ValidA a p L R)
    (hK : (L = 2 * a + 5 ∨ R = 2 * a + 4) → x ≠ some (2 * a + 4) ∧ x ≠ some (2 * a + 5)) :
    let aL := if x = some L then L + 2 else L
    let aR := if x = some R then R - 2 else R
    let nL := if aL = 0 then 1 else aL - 1
    let nR := if aR = 4 * a + 9 then 4 * a + 8 else aR + 1
    aL ≤ aR ∧ ValidA a (1 - p) nL nR := by
  rcases hVA with ⟨hp, hLp, hRp, hRN, hLen⟩
  dsimp only [ValidA]
  by_cases hxL : x = some L <;> by_cases hxR : x = some R
  · have hEq := hxL.symm.trans hxR; injection hEq with hLR; omega
  · have hLne : L ≠ 2 * a + 5 := fun h => (hK (Or.inl h)).2 (h ▸ hxL)
    simp only [eq_true hxL, eq_false hxR, ↓reduceIte]
    have hZ : ¬ L + 2 = 0 := by omega
    simp only [hZ, ↓reduceIte]
    by_cases hR : R = 4 * a + 9 <;> simp only [hR, ↓reduceIte] <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hRne : R ≠ 2 * a + 4 := fun h => (hK (Or.inr h)).1 (h ▸ hxR)
    simp only [eq_false hxL, eq_true hxR, ↓reduceIte]
    have hR : ¬ R - 2 = 4 * a + 9 := by omega
    simp only [hR, ↓reduceIte]
    by_cases hL : L = 0 <;> simp only [hL, ↓reduceIte] <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [eq_false hxL, eq_false hxR, ↓reduceIte]
    by_cases hL : L = 0 <;> by_cases hR : R = 4 * a + 9 <;> simp only [hL, hR, ↓reduceIte] <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Pure-Nat arithmetic closure of `ValidB` under 1-shot block stepping. -/
private theorem validB_step1_arith (a p L1 R1 L2 R2 : Nat) (x : Option Nat)
    (hVB : ValidB a p L1 R1 L2 R2)
    (hK : (L1 = 2 * a + 5 ∨ R1 = 2 * a + 4 ∨ L2 = 2 * a + 5 ∨ R2 = 2 * a + 4) →
      x ≠ some (2 * a + 4) ∧ x ≠ some (2 * a + 5)) :
    let aL1 := if x = some L1 then L1 + 2 else L1
    let aR1 := if x = some R1 then R1 - 2 else R1
    let aL2 := if x = some L2 then L2 + 2 else L2
    let aR2 := if x = some R2 then R2 - 2 else R2
    let nL1 := if aL1 = 0 then 1 else aL1 - 1
    let nR1 := if aR1 = 4 * a + 9 then 4 * a + 8 else aR1 + 1
    let nL2 := if aL2 = 0 then 1 else aL2 - 1
    let nR2 := if aR2 = 4 * a + 9 then 4 * a + 8 else aR2 + 1
    (¬ aL1 ≤ aR1 ∧ aL2 ≤ aR2 ∧ ValidA a (1 - p) nL2 nR2) ∨
    (¬ aL2 ≤ aR2 ∧ aL1 ≤ aR1 ∧ ValidA a (1 - p) nL1 nR1) ∨
    (aL1 ≤ aR1 ∧ aL2 ≤ aR2 ∧ nL2 ≤ nR1 + 2 ∧ ValidA a (1 - p) nL1 nR2) ∨
    (aL1 ≤ aR1 ∧ aL2 ≤ aR2 ∧ ValidA a (1 - p) nL1 nR1) ∨
    (aL1 ≤ aR1 ∧ aL2 ≤ aR2 ∧ ValidA a (1 - p) nL2 nR2) ∨
    (aL1 ≤ aR1 ∧ aL2 ≤ aR2 ∧ ValidB a (1 - p) nL1 nR1 nL2 nR2) := by
  rcases hVB with ⟨hp, hL1p, hR1p, hL2p, hR2p, hLR1, hGapLo, hLR2, hR2N, hS1, hS2, hGapHi, hSpan, hRR, hLL, hProtL, hProtR⟩
  -- Only one of the 4 endpoints L1, R1, L2, R2 can equal x (with L1=R1 or L2=R2 possible)
  intro aL1 aR1 aL2 aR2 nL1 nR1 nL2 nR2
  have hModL1 : nL1 % 2 = 1 - p := by dsimp [nL1, aL1]; split <;> split <;> omega
  have hModR1 : (x = some R1 → 2 ≤ R1) → nR1 % 2 = 1 - p := by
    intro h2; dsimp [nR1, aR1]; split
    · rename_i h; have := h2 h; split <;> omega
    · split <;> omega
  have hModL2 : nL2 % 2 = 1 - p := by dsimp [nL2, aL2]; split <;> split <;> omega
  have hModR2 : (x = some R2 → 2 ≤ R2) → nR2 % 2 = 1 - p := by
    intro h2; dsimp [nR2, aR2]; split
    · rename_i h; have := h2 h; split <;> omega
    · split <;> omega
  have hCases :
      (x = some L1 ∧ x = some R1 ∧ x ≠ some L2 ∧ x ≠ some R2) ∨
      (x = some L1 ∧ x ≠ some R1 ∧ x ≠ some L2 ∧ x ≠ some R2) ∨
      (x ≠ some L1 ∧ x = some R1 ∧ x ≠ some L2 ∧ x ≠ some R2) ∨
      (x ≠ some L1 ∧ x ≠ some R1 ∧ x = some L2 ∧ x = some R2) ∨
      (x ≠ some L1 ∧ x ≠ some R1 ∧ x = some L2 ∧ x ≠ some R2) ∨
      (x ≠ some L1 ∧ x ≠ some R1 ∧ x ≠ some L2 ∧ x = some R2) ∨
      (x ≠ some L1 ∧ x ≠ some R1 ∧ x ≠ some L2 ∧ x ≠ some R2) := by
    by_cases h1 : x = some L1
    · have h3 : x ≠ some L2 := fun h => by have e := h1.symm.trans h; injection e with e'; omega
      have h4 : x ≠ some R2 := fun h => by have e := h1.symm.trans h; injection e with e'; omega
      by_cases h2 : x = some R1
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
    · by_cases h2 : x = some R1
      · have h3 : x ≠ some L2 := fun h => by have e := h2.symm.trans h; injection e with e'; omega
        have h4 : x ≠ some R2 := fun h => by have e := h2.symm.trans h; injection e with e'; omega
        exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))
      · by_cases h3 : x = some L2
        · by_cases h4 : x = some R2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))))
        · by_cases h4 : x = some R2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)))))
  have h1s : L1 < R1 → L1 + 2 ≤ R1 := fun h => by omega
  have h2s : L2 < R2 → L2 + 2 ≤ R2 := fun h => by omega
  rcases hCases with ⟨hx1, hx2, hx3, hx4⟩ | ⟨hx1, hx2, hx3, hx4⟩ | ⟨hx1, hx2, hx3, hx4⟩ |
                     ⟨hx1, hx2, hx3, hx4⟩ | ⟨hx1, hx2, hx3, hx4⟩ | ⟨hx1, hx2, hx3, hx4⟩ |
                     ⟨hx1, hx2, hx3, hx4⟩
  · -- Case 1: x = L1 = R1 (block 1 vanishes!) -> ValidA on blk2!
    have hEq1 : L1 = R1 := by have e := hx1.symm.trans hx2; injection e
    have hL1_le1 : L1 ≤ 1 := hS1 hEq1.symm
    have hMR2 := hModR2 (fun h => False.elim (hx4 h))
    left
    refine ⟨?_, ?_, by omega, hModL2, hMR2, ?_, ?_⟩
    · dsimp [aL1, aR1]; simp only [eq_true hx1, eq_true hx2, ↓reduceIte]; omega
    · dsimp [aL2, aR2]; simp only [eq_false hx3, eq_false hx4, ↓reduceIte]; omega
    · dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
    · dsimp [nL2, nR2, aL2, aR2]; simp only [eq_false hx3, eq_false hx4, ↓reduceIte]
      have hZ : ¬ L2 = 0 := by omega
      simp only [hZ, ↓reduceIte]
      split <;> (rcases hProtL with hPL | hPL <;> omega)
  · -- Case 2: x = L1 < R1
    have hL1lt : L1 + 2 ≤ R1 := h1s (by
      by_cases h : L1 < R1
      · exact h
      · exfalso; apply hx2; rw [hx1]; congr 1; omega)
    have hMR1 := hModR1 (fun h => False.elim (hx2 h))
    have hMR2 := hModR2 (fun h => False.elim (hx4 h))
    have ha1 : aL1 ≤ aR1 := by dsimp [aL1, aR1]; simp only [eq_true hx1, eq_false hx2, ↓reduceIte]; omega
    have ha2 : aL2 ≤ aR2 := by dsimp [aL2, aR2]; simp only [eq_false hx3, eq_false hx4, ↓reduceIte]; omega
    by_cases hM : nL2 ≤ nR1 + 2
    · right; right; left
      refine ⟨ha1, ha2, hM, by omega, hModL1, hMR2, ?_, ?_⟩
      · dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
      · dsimp [nL1, nR2, aL1, aR2]; simp only [eq_true hx1, eq_false hx4, ↓reduceIte]; split <;> split <;> omega
    · by_cases hA1 : nL1 + 2 * a + 4 ≤ nR1
      · right; right; right; left
        refine ⟨ha1, ha2, by omega, hModL1, hMR1, ?_, hA1⟩
        dsimp [nR1, aR1]; simp only [eq_false hx2, ↓reduceIte]; split <;> omega
      · by_cases hA2 : nL2 + 2 * a + 4 ≤ nR2
        · right; right; right; right; left
          refine ⟨ha1, ha2, by omega, hModL2, hMR2, ?_, hA2⟩
          dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
        · right; right; right; right; right
          refine ⟨ha1, ha2, by omega, hModL1, hMR1, hModL2, hMR2, ?_⟩
          have hL1ne : L1 ≠ 2 * a + 5 := fun h => (hK (Or.inl h)).2 (h ▸ hx1)
          have hP2 : L1 = 1 → L2 = 4 * a + 9 ∨ L2 ≤ 4 * a + 7 := fun h => by omega
          dsimp [nL1, nR1, nL2, nR2, aL1, aR1, aL2, aR2] at hM hA1 hA2 ⊢
          simp only [eq_true hx1, eq_false hx2, eq_false hx3, eq_false hx4, ↓reduceIte] at hM hA1 hA2 ⊢
          clear hModL1 hMR1 hModL2 hMR2 ha1 ha2 h1s h2s hK hL1p hR1p hL2p hR2p hx1 hx2 hx3 hx4
          have hZ1 : ¬ L1 + 2 = 0 := by omega
          have hZ2 : ¬ R1 = 4 * a + 9 := by omega
          have hZ3 : ¬ L2 = 0 := by omega
          simp only [hZ1, hZ2, hZ3, ↓reduceIte] at hM hA1 hA2 ⊢
          by_cases hRN2 : R2 = 4 * a + 9 <;> simp only [hRN2, ↓reduceIte] at hM hA1 hA2 ⊢ <;>
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by rcases hRR with h | h <;> omega,
            by rcases hLL with h | h
               · omega
               · by_cases h0 : L1 = 0
                 · omega
                 · have := hP2 (by omega); rcases this with h2 | h2 <;> omega,
            by rcases hProtL with h | h <;> omega,
            by rcases hProtR with h | h <;> omega⟩
  · -- Case 3: x = R1 > L1
    have hL1lt : L1 + 2 ≤ R1 := h1s (by
      by_cases h : L1 < R1
      · exact h
      · exfalso; apply hx1; rw [hx2]; congr 1; omega)
    have hMR1 := hModR1 (fun _ => by omega)
    have hMR2 := hModR2 (fun h => False.elim (hx4 h))
    have ha1 : aL1 ≤ aR1 := by dsimp [aL1, aR1]; simp only [eq_false hx1, eq_true hx2, ↓reduceIte]; omega
    have ha2 : aL2 ≤ aR2 := by dsimp [aL2, aR2]; simp only [eq_false hx3, eq_false hx4, ↓reduceIte]; omega
    by_cases hM : nL2 ≤ nR1 + 2
    · right; right; left
      refine ⟨ha1, ha2, hM, by omega, hModL1, hMR2, ?_, ?_⟩
      · dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
      · dsimp [nL1, nR2, aL1, aR2]; simp only [eq_false hx1, eq_false hx4, ↓reduceIte]; split <;> split <;> omega
    · by_cases hA1 : nL1 + 2 * a + 4 ≤ nR1
      · right; right; right; left
        refine ⟨ha1, ha2, by omega, hModL1, hMR1, ?_, hA1⟩
        dsimp [nR1, aR1]; simp only [eq_true hx2, ↓reduceIte]; split <;> omega
      · by_cases hA2 : nL2 + 2 * a + 4 ≤ nR2
        · right; right; right; right; left
          refine ⟨ha1, ha2, by omega, hModL2, hMR2, ?_, hA2⟩
          dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
        · right; right; right; right; right
          refine ⟨ha1, ha2, by omega, hModL1, hMR1, hModL2, hMR2, ?_⟩
          have hR1ne : R1 ≠ 2 * a + 4 := fun h => (hK (Or.inr (Or.inl h))).1 (h ▸ hx2)
          dsimp [nL1, nR1, nL2, nR2, aL1, aR1, aL2, aR2] at hM hA1 hA2 ⊢
          simp only [eq_false hx1, eq_true hx2, eq_false hx3, eq_false hx4, ↓reduceIte] at hM hA1 hA2 ⊢
          clear hModL1 hMR1 hModL2 hMR2 ha1 ha2 h1s h2s hK hL1p hR1p hL2p hR2p hx1 hx2 hx3 hx4
          have hZ2 : ¬ R1 - 2 = 4 * a + 9 := by omega
          have hZ3 : ¬ L2 = 0 := by omega
          simp only [hZ2, hZ3, ↓reduceIte] at hM hA1 hA2 ⊢
          by_cases hL1Z : L1 = 0 <;> by_cases hRN2 : R2 = 4 * a + 9 <;>
          simp only [hL1Z, hRN2, ↓reduceIte] at hM hA1 hA2 ⊢ <;>
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by rcases hRR with h | h <;> omega,
            by rcases hLL with h | h <;> omega,
            by rcases hProtL with h | h <;> omega,
            by rcases hProtR with h | h <;> omega⟩
  · -- Case 4: x = L2 = R2 (block 2 vanishes!) -> ValidA on blk1!
    have hEq2 : L2 = R2 := by have e := hx3.symm.trans hx4; injection e
    have hR2_hi : 4 * a + 9 - 1 ≤ R2 := hS2 hEq2.symm
    have hMR1 := hModR1 (fun h => False.elim (hx2 h))
    right; left
    refine ⟨?_, ?_, by omega, hModL1, hMR1, ?_, ?_⟩
    · dsimp [aL2, aR2]; simp only [eq_true hx3, eq_true hx4, ↓reduceIte]; omega
    · dsimp [aL1, aR1]; simp only [eq_false hx1, eq_false hx2, ↓reduceIte]; omega
    · dsimp [nR1, aR1]; simp only [eq_false hx2, ↓reduceIte]; split <;> omega
    · dsimp [nL1, nR1, aL1, aR1]; simp only [eq_false hx1, eq_false hx2, ↓reduceIte]
      have hZ : ¬ R1 = 4 * a + 9 := by omega
      simp only [hZ, ↓reduceIte]
      split <;> (rcases hProtR with hPR | hPR <;> omega)
  · -- Case 5: x = L2 < R2
    have hL2lt : L2 + 2 ≤ R2 := h2s (by
      by_cases h : L2 < R2
      · exact h
      · exfalso; apply hx4; rw [hx3]; congr 1; omega)
    have hMR1 := hModR1 (fun h => False.elim (hx2 h))
    have hMR2 := hModR2 (fun h => False.elim (hx4 h))
    have ha1 : aL1 ≤ aR1 := by dsimp [aL1, aR1]; simp only [eq_false hx1, eq_false hx2, ↓reduceIte]; omega
    have ha2 : aL2 ≤ aR2 := by dsimp [aL2, aR2]; simp only [eq_true hx3, eq_false hx4, ↓reduceIte]; omega
    by_cases hM : nL2 ≤ nR1 + 2
    · right; right; left
      refine ⟨ha1, ha2, hM, by omega, hModL1, hMR2, ?_, ?_⟩
      · dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
      · dsimp [nL1, nR2, aL1, aR2]; simp only [eq_false hx1, eq_false hx4, ↓reduceIte]; split <;> split <;> omega
    · by_cases hA1 : nL1 + 2 * a + 4 ≤ nR1
      · right; right; right; left
        refine ⟨ha1, ha2, by omega, hModL1, hMR1, ?_, hA1⟩
        dsimp [nR1, aR1]; simp only [eq_false hx2, ↓reduceIte]; split <;> omega
      · by_cases hA2 : nL2 + 2 * a + 4 ≤ nR2
        · right; right; right; right; left
          refine ⟨ha1, ha2, by omega, hModL2, hMR2, ?_, hA2⟩
          dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
        · right; right; right; right; right
          refine ⟨ha1, ha2, by omega, hModL1, hMR1, hModL2, hMR2, ?_⟩
          have hL2ne : L2 ≠ 2 * a + 5 := fun h => (hK (Or.inr (Or.inr (Or.inl h)))).2 (h ▸ hx3)
          dsimp [nL1, nR1, nL2, nR2, aL1, aR1, aL2, aR2] at hM hA1 hA2 ⊢
          simp only [eq_false hx1, eq_false hx2, eq_true hx3, eq_false hx4, ↓reduceIte] at hM hA1 hA2 ⊢
          clear hModL1 hMR1 hModL2 hMR2 ha1 ha2 h1s h2s hK hL1p hR1p hL2p hR2p hx1 hx2 hx3 hx4
          have hZ2 : ¬ R1 = 4 * a + 9 := by omega
          have hZ3 : ¬ L2 + 2 = 0 := by omega
          simp only [hZ2, hZ3, ↓reduceIte] at hM hA1 hA2 ⊢
          by_cases hL1Z : L1 = 0 <;> by_cases hRN2 : R2 = 4 * a + 9 <;>
          simp only [hL1Z, hRN2, ↓reduceIte] at hM hA1 hA2 ⊢ <;>
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by rcases hRR with h | h <;> omega,
            by rcases hLL with h | h <;> omega,
            by rcases hProtL with h | h <;> omega,
            by rcases hProtR with h | h <;> omega⟩
  · -- Case 6: x = R2 > L2
    have hL2lt : L2 + 2 ≤ R2 := h2s (by
      by_cases h : L2 < R2
      · exact h
      · exfalso; apply hx3; rw [hx4]; congr 1; omega)
    have hMR1 := hModR1 (fun h => False.elim (hx2 h))
    have hMR2 := hModR2 (fun _ => by omega)
    have ha1 : aL1 ≤ aR1 := by dsimp [aL1, aR1]; simp only [eq_false hx1, eq_false hx2, ↓reduceIte]; omega
    have ha2 : aL2 ≤ aR2 := by dsimp [aL2, aR2]; simp only [eq_false hx3, eq_true hx4, ↓reduceIte]; omega
    by_cases hM : nL2 ≤ nR1 + 2
    · right; right; left
      refine ⟨ha1, ha2, hM, by omega, hModL1, hMR2, ?_, ?_⟩
      · dsimp [nR2, aR2]; simp only [eq_true hx4, ↓reduceIte]; split <;> omega
      · dsimp [nL1, nR2, aL1, aR2]; simp only [eq_false hx1, eq_true hx4, ↓reduceIte]; split <;> split <;> omega
    · by_cases hA1 : nL1 + 2 * a + 4 ≤ nR1
      · right; right; right; left
        refine ⟨ha1, ha2, by omega, hModL1, hMR1, ?_, hA1⟩
        dsimp [nR1, aR1]; simp only [eq_false hx2, ↓reduceIte]; split <;> omega
      · by_cases hA2 : nL2 + 2 * a + 4 ≤ nR2
        · right; right; right; right; left
          refine ⟨ha1, ha2, by omega, hModL2, hMR2, ?_, hA2⟩
          dsimp [nR2, aR2]; simp only [eq_true hx4, ↓reduceIte]; split <;> omega
        · right; right; right; right; right
          refine ⟨ha1, ha2, by omega, hModL1, hMR1, hModL2, hMR2, ?_⟩
          have hR2ne : R2 ≠ 2 * a + 4 := fun h => (hK (Or.inr (Or.inr (Or.inr h)))).1 (h ▸ hx4)
          have hP6 : R2 = 4 * a + 8 → R1 = 0 ∨ 2 ≤ R1 := fun h => by omega
          dsimp [nL1, nR1, nL2, nR2, aL1, aR1, aL2, aR2] at hM hA1 hA2 ⊢
          simp only [eq_false hx1, eq_false hx2, eq_false hx3, eq_true hx4, ↓reduceIte] at hM hA1 hA2 ⊢
          clear hModL1 hMR1 hModL2 hMR2 ha1 ha2 h1s h2s hK hL1p hR1p hL2p hR2p hx1 hx2 hx3 hx4
          have hZ2 : ¬ R1 = 4 * a + 9 := by omega
          have hZ3 : ¬ L2 = 0 := by omega
          have hZ4 : ¬ R2 - 2 = 4 * a + 9 := by omega
          simp only [hZ2, hZ3, hZ4, ↓reduceIte] at hM hA1 hA2 ⊢
          by_cases hL1Z : L1 = 0 <;> simp only [hL1Z, ↓reduceIte] at hM hA1 hA2 ⊢ <;>
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by rcases hRR with h | h
               · omega
               · by_cases h9 : R2 = 4 * a + 9
                 · omega
                 · have := hP6 (by omega); rcases this with h2 | h2 <;> omega,
            by rcases hLL with h | h <;> omega,
            by rcases hProtL with h | h <;> omega,
            by rcases hProtR with h | h <;> omega⟩
  · -- Case 7: x hits NO endpoints!
    have hMR1 := hModR1 (fun h => False.elim (hx2 h))
    have hMR2 := hModR2 (fun h => False.elim (hx4 h))
    have ha1 : aL1 ≤ aR1 := by dsimp [aL1, aR1]; simp only [eq_false hx1, eq_false hx2, ↓reduceIte]; omega
    have ha2 : aL2 ≤ aR2 := by dsimp [aL2, aR2]; simp only [eq_false hx3, eq_false hx4, ↓reduceIte]; omega
    by_cases hM : nL2 ≤ nR1 + 2
    · right; right; left
      refine ⟨ha1, ha2, hM, by omega, hModL1, hMR2, ?_, ?_⟩
      · dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
      · dsimp [nL1, nR2, aL1, aR2]; simp only [eq_false hx1, eq_false hx4, ↓reduceIte]; split <;> split <;> omega
    · by_cases hA1 : nL1 + 2 * a + 4 ≤ nR1
      · right; right; right; left
        refine ⟨ha1, ha2, by omega, hModL1, hMR1, ?_, hA1⟩
        dsimp [nR1, aR1]; simp only [eq_false hx2, ↓reduceIte]; split <;> omega
      · by_cases hA2 : nL2 + 2 * a + 4 ≤ nR2
        · right; right; right; right; left
          refine ⟨ha1, ha2, by omega, hModL2, hMR2, ?_, hA2⟩
          dsimp [nR2, aR2]; simp only [eq_false hx4, ↓reduceIte]; split <;> omega
        · right; right; right; right; right
          refine ⟨ha1, ha2, by omega, hModL1, hMR1, hModL2, hMR2, ?_⟩
          dsimp [nL1, nR1, nL2, nR2, aL1, aR1, aL2, aR2] at hM hA1 hA2 ⊢
          simp only [eq_false hx1, eq_false hx2, eq_false hx3, eq_false hx4, ↓reduceIte] at hM hA1 hA2 ⊢
          clear hModL1 hMR1 hModL2 hMR2 ha1 ha2 h1s h2s hK hL1p hR1p hL2p hR2p hx1 hx2 hx3 hx4
          have hZ2 : ¬ R1 = 4 * a + 9 := by omega
          have hZ3 : ¬ L2 = 0 := by omega
          simp only [hZ2, hZ3, ↓reduceIte] at hM hA1 hA2 ⊢
          by_cases hL1Z : L1 = 0 <;> by_cases hRN2 : R2 = 4 * a + 9 <;>
          simp only [hL1Z, hRN2, ↓reduceIte] at hM hA1 hA2 ⊢ <;>
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by rcases hRR with h | h <;> omega,
            by rcases hLL with h | h <;> omega,
            by rcases hProtL with h | h <;> omega,
            by rcases hProtR with h | h <;> omega⟩

/-- **Lemma 2:** `Pred2Blk` is closed under any shot list `S` containing at most 1 shot outside `B`. -/
theorem lemma2_pred2blk_step1 (w a p : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (s0 : Fin (f1N w a a)) (hS : ∀ v, ¬ inB w a v → v ∈ S → v = s0)
    (hP : Pred2Blk w a hw Z p) :
    Pred2Blk w a hw (step (F1 w a a) Z S) (1 - p) := by
  rcases hP with ⟨L, R, hVA, hBlk, hK2⟩ | ⟨L1, R1, L2, R2, hVB, hB1, hB2, hK2⟩
  · have hA := validA_step1_arith a p L R (effKill w a p Z s0) hVA
      (fun h => effKill_ne_K0 w a p hw Z s0 (hK2 h))
    have hLR : L ≤ R := by have := hVA.2.2.2.2; omega
    have hSt := hasBlk_step1 w a p hw hVA.1 Z S s0 hS L R hVA.2.1 hVA.2.2.1 hLR hVA.2.2.2.1 hBlk hA.1
    exact Or.inl ⟨_, _, hA.2, hSt.1, hSt.2⟩
  · have hB := validB_step1_arith a p L1 R1 L2 R2 (effKill w a p Z s0) hVB
      (fun h => effKill_ne_K0 w a p hw Z s0 (hK2 h))
    have hR1N : R1 ≤ 4 * a + 9 := by
      have h1 := hVB.2.2.2.2.2.2.1
      have h2 := hVB.2.2.2.2.2.2.2.1
      have h3 := hVB.2.2.2.2.2.2.2.2.1
      omega
    rcases hB with ⟨_, ha2, hVA2⟩ | ⟨_, ha1, hVA1⟩ | ⟨ha1, ha2, hM, hVAM⟩ |
                   ⟨ha1, ha2, hVA1⟩ | ⟨ha1, ha2, hVA2⟩ | ⟨ha1, ha2, hVB'⟩
    · have hSt2 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L2 R2 hVB.2.2.2.1 hVB.2.2.2.2.1 hVB.2.2.2.2.2.2.2.1 hVB.2.2.2.2.2.2.2.2.1 hB2 ha2
      exact Or.inl ⟨_, _, hVA2, hSt2.1, hSt2.2⟩
    · have hSt1 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L1 R1 hVB.2.1 hVB.2.2.1 hVB.2.2.2.2.2.1 hR1N hB1 ha1
      exact Or.inl ⟨_, _, hVA1, hSt1.1, hSt1.2⟩
    · have hSt1 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L1 R1 hVB.2.1 hVB.2.2.1 hVB.2.2.2.2.2.1 hR1N hB1 ha1
      have hSt2 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L2 R2 hVB.2.2.2.1 hVB.2.2.2.2.1 hVB.2.2.2.2.2.2.2.1 hVB.2.2.2.2.2.2.2.2.1 hB2 ha2
      have hP1 : (if (if effKill w a p Z s0 = some L1 then L1 + 2 else L1) = 0 then 1 else (if effKill w a p Z s0 = some L1 then L1 + 2 else L1) - 1) % 2 = 1 - p := hVAM.2.1
      have hP2 : (if (if effKill w a p Z s0 = some L2 then L2 + 2 else L2) = 0 then 1 else (if effKill w a p Z s0 = some L2 then L2 + 2 else L2) - 1) % 2 = 1 - p := by
        have := hVB.1; have := hVB.2.2.2.1; split <;> split <;> omega
      have hPR1 : (if (if effKill w a p Z s0 = some R1 then R1 - 2 else R1) = 4 * a + 9 then 4 * a + 8 else (if effKill w a p Z s0 = some R1 then R1 - 2 else R1) + 1) % 2 = 1 - p := by
        have hhp := hVB.1; have hhr1 := hVB.2.2.1; have hhl1 := hVB.2.1; have hlr1 := hVB.2.2.2.2.2.1
        by_cases hxR1 : effKill w a p Z s0 = some R1
        · have hR1ge2 : 2 ≤ R1 := by
            by_cases hlt : 2 ≤ R1
            · exact hlt
            · exfalso
              have hEq : L1 = R1 := by omega
              have hxL1 : effKill w a p Z s0 = some L1 := by rw [hxR1, hEq]
              simp only [eq_true hxL1, eq_true hxR1, ↓reduceIte] at ha1; omega
          simp only [hxR1, ↓reduceIte]; split <;> omega
        · simp only [hxR1, ↓reduceIte]; split <;> omega
      have hMerged := hasBlk_merge w a hw (step (F1 w a a) Z S) _ _ _ _
        (by omega) (by omega) hM hSt1.1 hSt2.1
      refine Or.inl ⟨_, _, hVAM, hMerged, ?_⟩
      intro hEnd
      rcases hEnd with hL | hR
      · exact hSt1.2 (Or.inl hL)
      · exact hSt2.2 (Or.inr hR)
    · have hSt1 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L1 R1 hVB.2.1 hVB.2.2.1 hVB.2.2.2.2.2.1 hR1N hB1 ha1
      exact Or.inl ⟨_, _, hVA1, hSt1.1, hSt1.2⟩
    · have hSt2 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L2 R2 hVB.2.2.2.1 hVB.2.2.2.2.1 hVB.2.2.2.2.2.2.2.1 hVB.2.2.2.2.2.2.2.2.1 hB2 ha2
      exact Or.inl ⟨_, _, hVA2, hSt2.1, hSt2.2⟩
    · have hSt1 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L1 R1 hVB.2.1 hVB.2.2.1 hVB.2.2.2.2.2.1 hR1N hB1 ha1
      have hSt2 := hasBlk_step1 w a p hw hVB.1 Z S s0 hS L2 R2 hVB.2.2.2.1 hVB.2.2.2.2.1 hVB.2.2.2.2.2.2.2.1 hVB.2.2.2.2.2.2.2.2.1 hB2 ha2
      refine Or.inr ⟨_, _, _, _, hVB', hSt1.1, hSt2.1, ?_⟩
      intro hEnd
      rcases hEnd with h1 | h2 | h3 | h4
      · exact hSt1.2 (Or.inl h1)
      · exact hSt1.2 (Or.inr h2)
      · exact hSt2.2 (Or.inl h3)
      · exact hSt2.2 (Or.inr h4)

/-! ### Reflection Symmetry `i ↦ 4a + 9 - i` -/

theorem inA_reflect (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop)
    (i : Nat) (hi : i ≤ 4 * a + 9) :
    inA w a hw Z (4 * a + 9 - i) ↔ inA w a hw Z i := by
  simp only [inA]
  by_cases h1 : i ≤ 2 * a + 3
  · have hr1 : ¬ (4 * a + 9 - i ≤ 2 * a + 3) := by omega
    have hr2 : ¬ (4 * a + 9 - i ≤ 2 * a + 5) := by omega
    have hr3 : 4 * a + 9 - i ≤ 4 * a + 9 := by omega
    simp only [h1, hr1, hr2, hr3, ↓reduceDIte]
    have heq : 4 * a + 9 - (4 * a + 9 - i) = i := by omega
    have hp : pathToF1 w a hw (4 * a + 9 - (4 * a + 9 - i)) (by omega) = pathToF1 w a hw i h1 := by
      apply Fin.ext; simp only [pathToF1_val, heq]
    rw [hp]
  · by_cases h2 : i ≤ 2 * a + 5
    · have hr1 : ¬ (4 * a + 9 - i ≤ 2 * a + 3) := by omega
      have hr2 : 4 * a + 9 - i ≤ 2 * a + 5 := by omega
      simp only [h1, h2, hr1, hr2, ↓reduceDIte]
    · have hr1 : 4 * a + 9 - i ≤ 2 * a + 3 := by omega
      simp only [h1, h2, hi, hr1, ↓reduceDIte]

theorem hasBlk_reflect (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop)
    (L R : Nat) (hLR : L ≤ R) (hR : R ≤ 4 * a + 9) (hLP : L % 2 = R % 2)
    (hB : HasBlk w a hw Z L R) :
    HasBlk w a hw Z (4 * a + 9 - R) (4 * a + 9 - L) := by
  intro i hi1 hi2 hmod
  have hle : i ≤ 4 * a + 9 := by omega
  rw [← inA_reflect w a hw Z i hle]
  apply hB (4 * a + 9 - i) (by omega) (by omega) (by omega)

theorem validA_reflect (a p L R : Nat) (hV : ValidA a p L R) :
    ValidA a (1 - p) (4 * a + 9 - R) (4 * a + 9 - L) := by
  rcases hV with ⟨hp, hL, hR, hRN, hlen⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem validB_reflect (a p L1 R1 L2 R2 : Nat) (hV : ValidB a p L1 R1 L2 R2) :
    ValidB a (1 - p) (4 * a + 9 - R2) (4 * a + 9 - L2) (4 * a + 9 - R1) (4 * a + 9 - L1) := by
  rcases hV with ⟨hp, hL1, hR1, hL2, hR2, h1, h2, h3, h4, hS1, hS2, hG, hSp, hRR, hLL, hPL, hPR⟩
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega,
    fun h => by have := hS2 (by omega); omega,
    fun h => by have := hS1 (by omega); omega,
    by omega, by omega,
    by rcases hLL with h | h <;> omega,
    by rcases hRR with h | h <;> omega,
    by rcases hPR with h | h <;> omega,
    by rcases hPL with h | h <;> omega⟩

theorem pred2Blk_reflect (w a p : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop)
    (hP : Pred2Blk w a hw Z p) :
    Pred2Blk w a hw Z (1 - p) := by
  rcases hP with ⟨L, R, hVA, hBlk, hK2⟩ | ⟨L1, R1, L2, R2, hVB, hB1, hB2, hK2⟩
  · left
    refine ⟨4 * a + 9 - R, 4 * a + 9 - L, validA_reflect a p L R hVA,
      hasBlk_reflect w a hw Z L R (by have := hVA.2.2.2.2; omega) hVA.2.2.2.1 (by have := hVA.2.1; have := hVA.2.2.1; omega) hBlk, ?_⟩
    intro hEnd
    have hRN := hVA.2.2.2.1
    have hLR : L ≤ R := by have := hVA.2.2.2.2; omega
    apply hK2
    rcases hEnd with h | h <;> omega
  · right
    have hR2N := hVB.2.2.2.2.2.2.2.2.1
    have hR1N : R1 ≤ 4 * a + 9 := by
      have := hVB.2.2.2.2.2.2.1; have := hVB.2.2.2.2.2.2.2.1; omega
    have hL1p := hVB.2.1; have hR1p := hVB.2.2.1; have hL2p := hVB.2.2.2.1; have hR2p := hVB.2.2.2.2.1
    refine ⟨4 * a + 9 - R2, 4 * a + 9 - L2, 4 * a + 9 - R1, 4 * a + 9 - L1,
      validB_reflect a p L1 R1 L2 R2 hVB,
      hasBlk_reflect w a hw Z L2 R2 hVB.2.2.2.2.2.2.2.1 hR2N (by omega) hB2,
      hasBlk_reflect w a hw Z L1 R1 hVB.2.2.2.2.2.1 hR1N (by omega) hB1, ?_⟩
    intro hEnd
    have h1 := hVB.2.2.2.2.2.1; have h2 := hVB.2.2.2.2.2.2.1; have h3 := hVB.2.2.2.2.2.2.2.1
    apply hK2
    rcases hEnd with h | h | h | h <;> omega

/-! ### Core / List-Counting Infrastructure & 3-State Invariant Transitions -/

def CoreB (w a : Nat) (Z : Fin (f1N w a a) → Prop) : Prop :=
  ∀ b : Fin (f1N w a a), inB w a b → Z b

def HasThreeC4 (w a : Nat) (Z : Fin (f1N w a a) → Prop) : Prop :=
  ∃ u₁ u₂ u₃ : Fin (f1N w a a),
    inC4 w a u₁ ∧ inC4 w a u₂ ∧ inC4 w a u₃ ∧
    u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧ Z u₁ ∧ Z u₂ ∧ Z u₃

def Pred1Step (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop) (p : Nat) : Prop :=
  ∀ (S : List (Fin (f1N w a a))) (s0 : Fin (f1N w a a)),
    (∀ v, ¬ inB w a v → v ∈ S → v = s0) →
    Pred2Blk w a hw (step (F1 w a a) Z S) (1 - p)

private theorem length_erase_lt {α : Type} [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.erase]
    by_cases h : y == x
    · simp only [h, List.length_cons]
    · simp only [h, List.length_cons]
      have hne : x ≠ y := fun hxy => h (by simp [hxy])
      have hmem : x ∈ ys := by
        cases hx with
        | head => exact False.elim (hne rfl)
        | tail _ hm => exact hm
      have := ih hmem
      omega

private theorem diag_mem_erase_of_ne {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hne : y ≠ x) (hy : y ∈ l) : y ∈ l.erase x := by
  induction l with
  | nil => cases hy
  | cons z zs ih =>
    simp only [List.erase]
    by_cases h : z == x
    · have hzx : z = x := by simpa using h
      simp only [h]
      cases hy with
      | head => exact False.elim (hne hzx)
      | tail _ hm => exact hm
    · simp only [h]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (ih hm)

private theorem nodup_subset_filter_length {α : Type} [DecidableEq α]
    (L S : List α) (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S) :
    L.length + (S.filter (fun x => !decide (x ∈ L))).length ≤ S.length := by
  induction L generalizing S with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.not_mem_nil, decide_false, Bool.not_false]
    have hf : S.filter (fun _ => true) = S := by
      induction S with
      | nil => rfl
      | cons a as iha => simp [List.filter, iha]
    rw [hf]
    exact Nat.le_refl _
  | cons a L ih =>
    have haS : a ∈ S := hsub a (List.Mem.head L)
    have hndL : L.Nodup := (List.nodup_cons.mp hnd).2
    have haL : a ∉ L := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ L, x ∈ S.erase a := fun x hx =>
      diag_mem_erase_of_ne (fun hxa => haL (hxa ▸ hx)) (hsub x (List.Mem.tail a hx))
    have hih := ih (S.erase a) hndL hsub'
    have her := length_erase_lt S a haS
    have hfilt : (S.filter (fun x => !decide (x ∈ a :: L))).length ≤
        ((S.erase a).filter (fun x => !decide (x ∈ L))).length := by
      have hsub_f : ∀ (T : List α),
          (T.filter (fun x => !decide (x ∈ a :: L))).length ≤
          ((T.erase a).filter (fun x => !decide (x ∈ L))).length := by
        intro T
        induction T with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.erase]
          by_cases hya : y == a
          · have hyeq : y = a := by simpa using hya
            simp only [hya, List.filter]
            have hmem : y ∈ a :: L := hyeq ▸ List.Mem.head L
            simp only [hmem, decide_true, Bool.not_true]
            have hmono : ∀ (U : List α),
                (U.filter (fun x => !decide (x ∈ a :: L))).length ≤
                (U.filter (fun x => !decide (x ∈ L))).length := by
              intro U
              induction U with
              | nil => simp
              | cons u us ihu =>
                simp only [List.filter]
                by_cases huL : u ∈ L
                · have huAL : u ∈ a :: L := List.Mem.tail a huL
                  simp only [huL, huAL, decide_true, Bool.not_true]
                  exact ihu
                · by_cases huAL : u ∈ a :: L
                  · simp only [huL, huAL, decide_true, decide_false, Bool.not_true, Bool.not_false, List.length_cons]
                    omega
                  · simp only [huL, huAL, decide_false, Bool.not_false, List.length_cons]
                    omega
            exact hmono ys
          · have hyne : y ≠ a := fun h => hya (by simp [h])
            simp only [hya, List.filter]
            have hiff : (y ∈ a :: L) ↔ (y ∈ L) := by
              constructor
              · intro h; cases h with | head => exact False.elim (hyne rfl) | tail _ hm => exact hm
              · intro h; exact List.Mem.tail a h
            by_cases hyL : y ∈ L
            · have hyAL : y ∈ a :: L := hiff.mpr hyL
              simp only [hyL, hyAL, decide_true, Bool.not_true]
              exact ihy
            · have hyAL : y ∉ a :: L := fun h => hyL (hiff.mp h)
              simp only [hyL, hyAL, decide_false, Bool.not_false, List.length_cons]
              omega
      exact hsub_f S
    simp only [List.length_cons]
    omega

private def listB (w a : Nat) (hw : 3 ≤ w) : List (Fin (f1N w a a)) :=
  (List.finRange (w - 2)).map (fun i => ⟨a + 2 + i.val, by unfold f1N; omega⟩)

private theorem listB_length (w a : Nat) (hw : 3 ≤ w) :
    (listB w a hw).length = w - 2 := by
  simp [listB]

private theorem mem_listB_iff (w a : Nat) (hw : 3 ≤ w) (v : Fin (f1N w a a)) :
    v ∈ listB w a hw ↔ inB w a v := by
  simp only [listB, List.mem_map, List.mem_finRange, true_and, inB]
  constructor
  · rintro ⟨i, rfl⟩; dsimp; omega
  · intro ⟨h1, h2⟩
    refine ⟨⟨v.val - (a + 2), by omega⟩, Fin.ext (by dsimp; omega)⟩

private theorem listB_nodup (w a : Nat) (hw : 3 ≤ w) : (listB w a hw).Nodup := by
  simp only [listB]
  exact List.Pairwise.map _ (fun i j hne heq => hne (Fin.ext (by
    have hv := congrArg Fin.val heq; dsimp at hv; omega))) (List.nodup_finRange (w - 2))

private theorem list_filter_le_two {α : Type} [Inhabited α] (l : List α) (hl : l.length ≤ 2) :
    ∃ x1 x2 : α, ∀ x ∈ l, x = x1 ∨ x = x2 := by
  cases l with
  | nil => exact ⟨default, default, fun _ h => nomatch h⟩
  | cons a rest =>
    cases rest with
    | nil => exact ⟨a, a, fun x hx => Or.inl (by simpa using hx)⟩
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        refine ⟨a, b, fun x hx => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        exact hx
      | cons _ _ => simp at hl

/-- If `B ⊆ S` and `|S| ≤ w - 1`, then `S` contains at most one vertex outside `B`. -/
theorem subset_B_le_one_outside (w a : Nat) (hw : 3 ≤ w)
    (S : List (Fin (f1N w a a))) (hS : S.length ≤ w - 1)
    (hB : ∀ b : Fin (f1N w a a), inB w a b → b ∈ S) :
    ∃ s0 : Fin (f1N w a a), ∀ v, ¬ inB w a v → v ∈ S → v = s0 := by
  have hsub : ∀ x ∈ listB w a hw, x ∈ S := fun x hx => hB x ((mem_listB_iff w a hw x).mp hx)
  have hlen := nodup_subset_filter_length (listB w a hw) S (listB_nodup w a hw) hsub
  rw [listB_length] at hlen
  have hf : (S.filter (fun x => !decide (x ∈ listB w a hw))).length ≤ 1 := by omega
  cases hfl : S.filter (fun x => !decide (x ∈ listB w a hw)) with
  | nil =>
    refine ⟨⟨0, by unfold f1N; omega⟩, fun v hv hvS => ?_⟩
    exfalso
    have hmem : v ∈ S.filter (fun x => !decide (x ∈ listB w a hw)) := by
      rw [List.mem_filter]
      refine ⟨hvS, ?_⟩
      have hnb : v ∉ listB w a hw := fun h => hv ((mem_listB_iff w a hw v).mp h)
      simp [hnb]
    rw [hfl] at hmem; cases hmem
  | cons s0 rest =>
    cases rest with
    | nil =>
      refine ⟨s0, fun v hv hvS => ?_⟩
      have hmem : v ∈ S.filter (fun x => !decide (x ∈ listB w a hw)) := by
        rw [List.mem_filter]
        refine ⟨hvS, ?_⟩
        have hnb : v ∉ listB w a hw := fun h => hv ((mem_listB_iff w a hw v).mp h)
        simp [hnb]
      rw [hfl] at hmem
      simpa using hmem
    | cons _ _ => rw [hfl] at hf; simp at hf

/-- If `B \ {b0} ⊆ S` and `|S| ≤ w - 1`, then `S` contains at most two vertices outside `B`. -/
theorem subset_B_minus_one_le_two_outside (w a : Nat) (hw : 3 ≤ w)
    (b0 : Fin (f1N w a a)) (hb0 : inB w a b0)
    (S : List (Fin (f1N w a a))) (hS : S.length ≤ w - 1)
    (hB : ∀ b : Fin (f1N w a a), inB w a b → b ≠ b0 → b ∈ S) :
    ∃ s1 s2 : Fin (f1N w a a), ∀ v, ¬ inB w a v → v ∈ S → v = s1 ∨ v = s2 := by
  let L := (listB w a hw).erase b0
  have hmem0 : b0 ∈ listB w a hw := (mem_listB_iff w a hw b0).mpr hb0
  have hLlen : L.length = w - 3 := by
    have h1 := length_erase_lt (listB w a hw) b0 hmem0
    rw [listB_length] at h1; dsimp [L]; omega
  have hLnd : L.Nodup := List.Nodup.erase b0 (listB_nodup w a hw)
  have hsub : ∀ x ∈ L, x ∈ S := by
    intro x hx
    have hne : x ≠ b0 := by
      intro heq; subst heq
      have := List.Nodup.not_mem_erase (listB_nodup w a hw) (a := x)
      exact this hx
    have hxB : x ∈ listB w a hw := List.mem_of_mem_erase hx
    exact hB x ((mem_listB_iff w a hw x).mp hxB) hne
  have hlen := nodup_subset_filter_length L S hLnd hsub
  rw [hLlen] at hlen
  have hf : (S.filter (fun x => !decide (x ∈ L))).length ≤ 2 := by omega
  haveI : Inhabited (Fin (f1N w a a)) := ⟨⟨0, by unfold f1N; omega⟩⟩
  rcases list_filter_le_two (S.filter (fun x => !decide (x ∈ L))) hf with ⟨s1, s2, hs⟩
  refine ⟨s1, s2, fun v hv hvS => ?_⟩
  apply hs v
  rw [List.mem_filter]
  refine ⟨hvS, ?_⟩
  have hnL : v ∉ L := fun h => hv ((mem_listB_iff w a hw v).mp (List.mem_of_mem_erase h))
  simp [hnL]

/-- If `B \ {b0} ⊆ S`, `u₁, u₂, u₃ ∈ C₄` distinct, and `|S| ≤ w - 1`, at least one of `{u₁, u₂, u₃}` is not in `S`. -/
theorem exists_not_mem_of_B_minus_one_and_threeC4 (w a : Nat) (hw : 3 ≤ w)
    (b0 : Fin (f1N w a a)) (hb0 : inB w a b0)
    (u₁ u₂ u₃ : Fin (f1N w a a))
    (hu₁ : inC4 w a u₁) (hu₂ : inC4 w a u₂) (hu₃ : inC4 w a u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (S : List (Fin (f1N w a a))) (hS : S.length ≤ w - 1)
    (hB : ∀ b : Fin (f1N w a a), inB w a b → b ≠ b0 → b ∈ S) :
    u₁ ∉ S ∨ u₂ ∉ S ∨ u₃ ∉ S := by
  by_cases h1 : u₁ ∈ S
  · by_cases h2 : u₂ ∈ S
    · by_cases h3 : u₃ ∈ S
      · exfalso
        let L0 := (listB w a hw).erase b0
        let L := u₁ :: u₂ :: u₃ :: L0
        have hnotB : ∀ u, inC4 w a u → u ∉ L0 := fun u hu hmem => by
          have hb := (mem_listB_iff w a hw u).mp (List.mem_of_mem_erase hmem)
          simp only [inB, inC4] at hb hu; omega
        have hLnd : L.Nodup := by
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hnotB u₃ hu₃,
            List.Nodup.erase b0 (listB_nodup w a hw)⟩⟩⟩
          · intro h; simp only [List.mem_cons] at h
            rcases h with rfl | rfl | hm
            · exact h12 rfl
            · exact h13 rfl
            · exact hnotB u₁ hu₁ hm
          · intro h; simp only [List.mem_cons] at h
            rcases h with rfl | hm
            · exact h23 rfl
            · exact hnotB u₂ hu₂ hm
        have hsub : ∀ x ∈ L, x ∈ S := by
          intro x hx; simp only [L, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | hm
          · exact h1
          · exact h2
          · exact h3
          · have hne : x ≠ b0 := fun heq => List.Nodup.not_mem_erase (listB_nodup w a hw) (heq ▸ hm)
            exact hB x ((mem_listB_iff w a hw x).mp (List.mem_of_mem_erase hm)) hne
        have hlen := nodup_subset_filter_length L S hLnd hsub
        have hL0 : L0.length = w - 3 := by
          have h := length_erase_lt (listB w a hw) b0 ((mem_listB_iff w a hw b0).mpr hb0)
          rw [listB_length] at h; dsimp [L0]; omega
        have hLL : L.length = w := by simp only [L, List.length_cons]; omega
        omega
      · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

/-- From `State1` (`B \ {b0} ⊆ Z₁` and `C₄ ⊆ Z₁`), `CoreB (step Z₁ S)` ALWAYS holds for `|S| ≤ w - 1`! -/
theorem coreB_step_from_state1 (w a : Nat) (hw : 3 ≤ w)
    (b0 : Fin (f1N w a a)) (hb0 : inB w a b0)
    (Z₁ : Fin (f1N w a a) → Prop)
    (hB₁ : ∀ b, inB w a b → b ≠ b0 → Z₁ b)
    (hC4₁ : ∀ c, inC4 w a c → Z₁ c)
    (S : List (Fin (f1N w a a))) (hS : S.length ≤ w - 1) :
    CoreB w a (step (F1 w a a) Z₁ S) := by
  intro b hb
  by_cases hbb0 : b = b0
  · subst hbb0
    by_cases hBall : ∀ b', inB w a b' → b' ≠ b → b' ∈ S
    · let u₁ : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
      let u₂ : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
      let u₃ : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
      have hu₁ : inC4 w a u₁ := Or.inl rfl
      have hu₂ : inC4 w a u₂ := Or.inr (Or.inl rfl)
      have hu₃ : inC4 w a u₃ := Or.inr (Or.inr (Or.inl rfl))
      have hne := exists_not_mem_of_B_minus_one_and_threeC4 w a hw b hb u₁ u₂ u₃
        hu₁ hu₂ hu₃ (by intro h; have := congrArg Fin.val h; dsimp [u₁, u₂] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [u₁, u₃] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [u₂, u₃] at this; omega) S hS hBall
      rcases hne with h1 | h2 | h3
      · refine ⟨u₁, hC4₁ u₁ hu₁, h1, ?_⟩
        rw [(F1 w a a).symm]; exact B_adj_core w a hw b u₁ hb (by simp only [inCore, u₁]; omega)
          (by intro h; have := congrArg Fin.val h; simp only [inB] at hb; dsimp [u₁] at this; omega)
      · refine ⟨u₂, hC4₁ u₂ hu₂, h2, ?_⟩
        rw [(F1 w a a).symm]; exact B_adj_core w a hw b u₂ hb (by simp only [inCore, u₂]; omega)
          (by intro h; have := congrArg Fin.val h; simp only [inB] at hb; dsimp [u₂] at this; omega)
      · refine ⟨u₃, hC4₁ u₃ hu₃, h3, ?_⟩
        rw [(F1 w a a).symm]; exact B_adj_core w a hw b u₃ hb (by simp only [inCore, u₃]; omega)
          (by intro h; have := congrArg Fin.val h; simp only [inB] at hb; dsimp [u₃] at this; omega)
    · have hex : ∃ b', inB w a b' ∧ b' ≠ b ∧ b' ∉ S :=
        Classical.byContradiction fun h => hBall fun b' hb' hne =>
          Classical.byContradiction fun hns => h ⟨b', hb', hne, hns⟩
      rcases hex with ⟨b', hb', hne, hns⟩
      refine ⟨b', hB₁ b' hb' hne, hns, ?_⟩
      exact B_adj_core w a hw b' b hb' (by simp only [inB, inCore] at hb ⊢; omega) hne
  · by_cases hBall : ∀ b', inB w a b' → b' ≠ b0 → b' ≠ b → b' ∈ S
    · -- Even without `b0` and `b`, `(B \ {b0, b}) ∪ C4` has `(w - 4) + 4 = w > w - 1` elements!
      let L0 := ((listB w a hw).erase b0).erase b
      let c1 : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
      let c2 : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
      let c3 : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
      let c4 : Fin (f1N w a a) := ⟨a + w + 1, by unfold f1N; omega⟩
      by_cases hc : c1 ∉ S ∨ c2 ∉ S ∨ c3 ∉ S ∨ c4 ∉ S
      · rcases hc with h1 | h2 | h3 | h4
        · refine ⟨c1, hC4₁ c1 (Or.inl rfl), h1, ?_⟩
          rw [(F1 w a a).symm]; exact B_adj_core w a hw b c1 hb (by simp only [inCore, c1]; omega)
            (by intro h; have := congrArg Fin.val h; simp only [inB] at hb; dsimp [c1] at this; omega)
        · refine ⟨c2, hC4₁ c2 (Or.inr (Or.inl rfl)), h2, ?_⟩
          rw [(F1 w a a).symm]; exact B_adj_core w a hw b c2 hb (by simp only [inCore, c2]; omega)
            (by intro h; have := congrArg Fin.val h; simp only [inB] at hb; dsimp [c2] at this; omega)
        · refine ⟨c3, hC4₁ c3 (Or.inr (Or.inr (Or.inl rfl))), h3, ?_⟩
          rw [(F1 w a a).symm]; exact B_adj_core w a hw b c3 hb (by simp only [inCore, c3]; omega)
            (by intro h; have := congrArg Fin.val h; simp only [inB] at hb; dsimp [c3] at this; omega)
        · refine ⟨c4, hC4₁ c4 (Or.inr (Or.inr (Or.inr rfl))), h4, ?_⟩
          rw [(F1 w a a).symm]; exact B_adj_core w a hw b c4 hb (by simp only [inCore, c4]; omega)
            (by intro h; have := congrArg Fin.val h; simp only [inB] at hb; dsimp [c4] at this; omega)
      · exfalso
        have h1 : c1 ∈ S := Classical.byContradiction fun h => hc (Or.inl h)
        have h2 : c2 ∈ S := Classical.byContradiction fun h => hc (Or.inr (Or.inl h))
        have h3 : c3 ∈ S := Classical.byContradiction fun h => hc (Or.inr (Or.inr (Or.inl h)))
        have h4 : c4 ∈ S := Classical.byContradiction fun h => hc (Or.inr (Or.inr (Or.inr h)))
        let L := c1 :: c2 :: c3 :: c4 :: L0
        have hnotB : ∀ u, inC4 w a u → u ∉ L0 := fun u hu hmem => by
          have hb' := (mem_listB_iff w a hw u).mp (List.mem_of_mem_erase (List.mem_of_mem_erase hmem))
          simp only [inB, inC4] at hb' hu; omega
        have hL0nd : L0.Nodup := List.Nodup.erase b (List.Nodup.erase b0 (listB_nodup w a hw))
        have hLnd : L.Nodup := by
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
            List.nodup_cons.mpr ⟨hnotB c4 (Or.inr (Or.inr (Or.inr rfl))), hL0nd⟩⟩⟩⟩
          · intro h; simp only [List.mem_cons] at h
            rcases h with h | h | h | hm
            · have := congrArg Fin.val h; dsimp [c1, c2] at this; omega
            · have := congrArg Fin.val h; dsimp [c1, c3] at this; omega
            · have := congrArg Fin.val h; dsimp [c1, c4] at this; omega
            · exact hnotB c1 (Or.inl rfl) hm
          · intro h; simp only [List.mem_cons] at h
            rcases h with h | h | hm
            · have := congrArg Fin.val h; dsimp [c2, c3] at this; omega
            · have := congrArg Fin.val h; dsimp [c2, c4] at this; omega
            · exact hnotB c2 (Or.inr (Or.inl rfl)) hm
          · intro h; simp only [List.mem_cons] at h
            rcases h with h | hm
            · have := congrArg Fin.val h; dsimp [c3, c4] at this; omega
            · exact hnotB c3 (Or.inr (Or.inr (Or.inl rfl))) hm
        have hsub : ∀ x ∈ L, x ∈ S := by
          intro x hx; simp only [L, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hm
          · exact h1
          · exact h2
          · exact h3
          · exact h4
          · have hneb : x ≠ b := fun heq =>
              List.Nodup.not_mem_erase (List.Nodup.erase b0 (listB_nodup w a hw)) (heq ▸ hm)
            have hm1 := List.mem_of_mem_erase hm
            have hneb0 : x ≠ b0 := fun heq =>
              List.Nodup.not_mem_erase (listB_nodup w a hw) (heq ▸ hm1)
            exact hBall x ((mem_listB_iff w a hw x).mp (List.mem_of_mem_erase hm1)) hneb0 hneb
        have hlen := nodup_subset_filter_length L S hLnd hsub
        have hbmem1 : b ∈ (listB w a hw).erase b0 :=
          diag_mem_erase_of_ne hbb0 ((mem_listB_iff w a hw b).mpr hb)
        have hlen1 := length_erase_lt (listB w a hw) b0 ((mem_listB_iff w a hw b0).mpr hb0)
        have hlen2 := length_erase_lt ((listB w a hw).erase b0) b hbmem1
        rw [listB_length] at hlen1
        have hLL : L.length = w := by simp only [L, L0, List.length_cons]; omega
        omega
    · have hex : ∃ b', inB w a b' ∧ b' ≠ b0 ∧ b' ≠ b ∧ b' ∉ S :=
        Classical.byContradiction fun h => hBall fun b' hb' hne0 hneb =>
          Classical.byContradiction fun hns => h ⟨b', hb', hne0, hneb, hns⟩
      rcases hex with ⟨b', hb', hne0, hneb, hns⟩
      refine ⟨b', hB₁ b' hb' hne0, hns, ?_⟩
      exact B_adj_core w a hw b' b hb' (by simp only [inB, inCore] at hb ⊢; omega) hneb

/-! ### Layer 1: Monotonicity, Clean Subblock Step, One-Miss Reduction, Giant-Block Collapse & 1-Hole Bridge -/

theorem hasBlk_sub (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop)
    (L R L' R' : Nat) (h1 : L ≤ L') (h2 : R' ≤ R) (hp : L' % 2 = L % 2)
    (hB : HasBlk w a hw Z L R) :
    HasBlk w a hw Z L' R' := fun i hi1 hi2 him => hB i (by omega) (by omega) (by omega)

theorem pred2Blk_mono_parity (w a p : Nat) (hw : 3 ≤ w)
    (Z₁ Z₂ : Fin (f1N w a a) → Prop)
    (hA : ∀ i, i ≤ 4 * a + 9 → i % 2 = p → inA w a hw Z₁ i → inA w a hw Z₂ i)
    (hK : kcnt2 w a Z₁ → kcnt2 w a Z₂)
    (hP : Pred2Blk w a hw Z₁ p) :
    Pred2Blk w a hw Z₂ p := by
  rcases hP with ⟨L, R, hVA, hBlk, hK2⟩ | ⟨L1, R1, L2, R2, hVB, hB1, hB2, hK2⟩
  · refine Or.inl ⟨L, R, hVA, ?_, fun h => hK (hK2 h)⟩
    intro i hi1 hi2 hip
    exact hA i (by have := hVA.2.2.2.1; omega) (by have := hVA.2.1; omega) (hBlk i hi1 hi2 hip)
  · refine Or.inr ⟨L1, R1, L2, R2, hVB, ?_, ?_, fun h => hK (hK2 h)⟩
    · intro i hi1 hi2 hip
      have hR1N : R1 ≤ 4 * a + 9 := by
        have := hVB.2.2.2.2.2.2.1; have := hVB.2.2.2.2.2.2.2.1; have := hVB.2.2.2.2.2.2.2.2.1; omega
      exact hA i (by omega) (by have := hVB.2.1; omega) (hB1 i hi1 hi2 hip)
    · intro i hi1 hi2 hip
      exact hA i (by have := hVB.2.2.2.2.2.2.2.2.1; omega) (by have := hVB.2.2.2.1; omega) (hB2 i hi1 hi2 hip)

/-- Pointwise propagation on `A` for any shot list `S` when index `i` is unkilled. -/
theorem inA_step_point_unkilled (w a p : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (i : Nat) (hi : i ≤ 4 * a + 9)
    (hAi : inA w a hw Z i)
    (h1u : ∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S)
    (h2u : 2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k : Fin (f1N w a a), inK0 w a k ∧ Z k ∧ k ∉ S)
    (h3u : ∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S) :
    (0 < i → inA w a hw (step (F1 w a a) Z S) (i - 1)) ∧
    (i < 4 * a + 9 → inA w a hw (step (F1 w a a) Z S) (i + 1)) ∧
    ((i = 2 * a + 3 ∨ i = 2 * a + 6) → kcnt2 w a (step (F1 w a a) Z S)) := by
  have _ := p
  have hK0_pair : ∀ u : Fin (f1N w a a), Z u → u ∉ S →
      (∀ k, inK0 w a k → (F1 w a a).adj u k = true) →
      kcnt2 w a (step (F1 w a a) Z S) := by
    intro u hZu huS hadj
    let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
    let k2 : Fin (f1N w a a) := ⟨2 * a + w + 3, by unfold f1N; omega⟩
    refine ⟨k1, k2, by simp [inK0, k1], by simp [inK0, k2], ?_, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; simp [k1, k2] at this
    · exact ⟨u, hZu, huS, hadj k1 (by simp [inK0, k1])⟩
    · exact ⟨u, hZu, huS, hadj k2 (by simp [inK0, k2])⟩
  by_cases h1 : i ≤ 2 * a + 3
  · simp only [inA, h1, ↓reduceDIte] at hAi
    have huS := h1u h1
    refine ⟨?_, ?_, ?_⟩
    · intro hpos
      have h1' : i - 1 ≤ 2 * a + 3 := by omega
      simp only [inA, h1', ↓reduceDIte]
      refine ⟨pathToF1 w a hw i h1, hAi, huS, ?_⟩
      rw [(F1 w a a).symm]
      have hEq : pathToF1 w a hw (i - 1 + 1) (by omega) = pathToF1 w a hw i h1 := by
        apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
      rw [← hEq]; exact pathToF1_adj_succ w a hw (i - 1) (by omega)
    · intro _
      by_cases hlt : i < 2 * a + 3
      · have h1' : i + 1 ≤ 2 * a + 3 := by omega
        simp only [inA, h1', ↓reduceDIte]
        exact ⟨pathToF1 w a hw i h1, hAi, huS, pathToF1_adj_succ w a hw i h1'⟩
      · have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
        have h2' : i + 1 ≤ 2 * a + 5 := by omega
        simp only [inA, h1', h2', ↓reduceDIte]
        let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
        refine ⟨k1, by simp [inK0, k1], pathToF1 w a hw i h1, hAi, huS, ?_⟩
        have hEq : pathToF1 w a hw i h1 = pathToF1 w a hw (2 * a + 3) (by omega) := by
          apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
        rw [hEq]; exact c_adj_K0 w a hw k1 (by simp [inK0, k1])
    · intro hiC
      apply hK0_pair (pathToF1 w a hw i h1) hAi huS
      intro k hk
      have hEq : pathToF1 w a hw i h1 = pathToF1 w a hw (2 * a + 3) (by omega) := by
        apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
      rw [hEq]; exact c_adj_K0 w a hw k hk
  · by_cases h2 : i ≤ 2 * a + 5
    · rcases h2u (by omega) h2 with ⟨k, hk, hZk, hkS⟩
      have hHitK : ∃ k' : Fin (f1N w a a), inK0 w a k' ∧ step (F1 w a a) Z S k' := by
        let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
        let k2 : Fin (f1N w a a) := ⟨2 * a + w + 3, by unfold f1N; omega⟩
        by_cases heq : k = k1
        · exact ⟨k2, by simp [inK0, k2], k, hZk, hkS, K0_adj_K0 w a k k2 hk (by simp [inK0, k2]) (by rw [heq]; intro h; have := congrArg Fin.val h; simp [k1, k2] at this)⟩
        · exact ⟨k1, by simp [inK0, k1], k, hZk, hkS, K0_adj_K0 w a k k1 hk (by simp [inK0, k1]) heq⟩
      have hHitC : step (F1 w a a) Z S (pathToF1 w a hw (2 * a + 3) (by omega)) := by
        refine ⟨k, hZk, hkS, ?_⟩
        rw [(F1 w a a).symm]; exact c_adj_K0 w a hw k hk
      refine ⟨?_, ?_, ?_⟩
      · intro _
        by_cases hi4 : i = 2 * a + 4
        · have h1' : i - 1 ≤ 2 * a + 3 := by omega
          simp only [inA, h1', ↓reduceDIte]
          have hEq : pathToF1 w a hw (i - 1) h1' = pathToF1 w a hw (2 * a + 3) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]; exact hHitC
        · have h1' : ¬ i - 1 ≤ 2 * a + 3 := by omega
          have h2' : i - 1 ≤ 2 * a + 5 := by omega
          simp only [inA, h1', h2', ↓reduceDIte]; exact hHitK
      · intro _
        by_cases hi4 : i = 2 * a + 4
        · have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
          have h2' : i + 1 ≤ 2 * a + 5 := by omega
          simp only [inA, h1', h2', ↓reduceDIte]; exact hHitK
        · have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
          have h2' : ¬ i + 1 ≤ 2 * a + 5 := by omega
          have h3' : i + 1 ≤ 4 * a + 9 := by omega
          simp only [inA, h1', h2', h3', ↓reduceDIte]
          have hEq : pathToF1 w a hw (4 * a + 9 - (i + 1)) (by omega) = pathToF1 w a hw (2 * a + 3) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]; exact hHitC
      · intro hiC; omega
    · simp only [inA, h1, h2, hi, ↓reduceDIte] at hAi
      have huS := h3u (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro _
        by_cases hi6 : i = 2 * a + 6
        · have h1' : ¬ i - 1 ≤ 2 * a + 3 := by omega
          have h2' : i - 1 ≤ 2 * a + 5 := by omega
          simp only [inA, h1', h2', ↓reduceDIte]
          let k1 : Fin (f1N w a a) := ⟨2 * a + w + 2, by unfold f1N; omega⟩
          refine ⟨k1, by simp [inK0, k1], pathToF1 w a hw (4 * a + 9 - i) (by omega), hAi, huS, ?_⟩
          have hEq : pathToF1 w a hw (4 * a + 9 - i) (by omega) = pathToF1 w a hw (2 * a + 3) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]; exact c_adj_K0 w a hw k1 (by simp [inK0, k1])
        · have h1' : ¬ i - 1 ≤ 2 * a + 3 := by omega
          have h2' : ¬ i - 1 ≤ 2 * a + 5 := by omega
          have h3' : i - 1 ≤ 4 * a + 9 := by omega
          simp only [inA, h1', h2', h3', ↓reduceDIte]
          refine ⟨pathToF1 w a hw (4 * a + 9 - i) (by omega), hAi, huS, ?_⟩
          have hEq : pathToF1 w a hw (4 * a + 9 - (i - 1)) (by omega) =
              pathToF1 w a hw ((4 * a + 9 - i) + 1) (by omega) := by
            apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
          rw [hEq]; exact pathToF1_adj_succ w a hw (4 * a + 9 - i) (by omega)
      · intro hlt
        have h1' : ¬ i + 1 ≤ 2 * a + 3 := by omega
        have h2' : ¬ i + 1 ≤ 2 * a + 5 := by omega
        have h3' : i + 1 ≤ 4 * a + 9 := by omega
        simp only [inA, h1', h2', h3', ↓reduceDIte]
        refine ⟨pathToF1 w a hw (4 * a + 9 - i) (by omega), hAi, huS, ?_⟩
        rw [(F1 w a a).symm]
        have hEq : pathToF1 w a hw (4 * a + 9 - (i + 1) + 1) (by omega) =
            pathToF1 w a hw (4 * a + 9 - i) (by omega) := by
          apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
        rw [← hEq]; exact pathToF1_adj_succ w a hw (4 * a + 9 - (i + 1)) (by omega)
      · intro hiC
        apply hK0_pair (pathToF1 w a hw (4 * a + 9 - i) (by omega)) hAi huS
        intro k hk
        have hEq : pathToF1 w a hw (4 * a + 9 - i) (by omega) = pathToF1 w a hw (2 * a + 3) (by omega) := by
          apply Fin.ext; simp only [pathToF1_val]; split <;> split <;> omega
        rw [hEq]; exact c_adj_K0 w a hw k hk

/-- Unkilled subblock propagation: if every dot `i ∈ [U, V]` of `HasBlk Z U V` is unkilled by `S`,
then `[U, V]` expands cleanly to `[nL, nR]` AND automatically seeds `kcnt2` whenever `2a+3` or `2a+6`
lies in `[U, V]`. -/
theorem hasBlk_step_clean (w a p : Nat) (hw : 3 ≤ w) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (U V : Nat) (hUp : U % 2 = p) (hVp : V % 2 = p) (hUV : U ≤ V) (hVN : V ≤ 4 * a + 9)
    (hBlk : HasBlk w a hw Z U V)
    (hUnk : ∀ i, U ≤ i → i ≤ V → i % 2 = p →
      (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S) ∧
      (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k, inK0 w a k ∧ Z k ∧ k ∉ S) ∧
      (∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S)) :
    let nL := if U = 0 then 1 else U - 1
    let nR := if V = 4 * a + 9 then 4 * a + 8 else V + 1
    HasBlk w a hw (step (F1 w a a) Z S) nL nR ∧
    ((U ≤ 2 * a + 3 ∧ 2 * a + 3 ≤ V ∧ (2 * a + 3) % 2 = p) → kcnt2 w a (step (F1 w a a) Z S)) ∧
    ((U ≤ 2 * a + 6 ∧ 2 * a + 6 ≤ V ∧ (2 * a + 6) % 2 = p) → kcnt2 w a (step (F1 w a a) Z S)) := by
  intro nL nR
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hj2 hjp
    have hjp' : j % 2 = 1 - p := by dsimp [nL] at hjp; split at hjp <;> omega
    by_cases hLeft : U ≤ j - 1 ∧ 0 < j
    · have hleV : j - 1 ≤ V := by dsimp [nR] at hj2; split at hj2 <;> omega
      have hU := hUnk (j - 1) hLeft.1 hleV (by omega)
      have hPt := inA_step_point_unkilled w a p hw Z S (j - 1) (by omega)
        (hBlk (j - 1) hLeft.1 hleV (by omega)) hU.1 hU.2.1 hU.2.2
      have hS := hPt.2.1 (by dsimp [nR] at hj2; split at hj2 <;> omega)
      have heq : j - 1 + 1 = j := by omega
      rwa [heq] at hS
    · have hRight_ge : U ≤ j + 1 := by dsimp [nL] at hj1; split at hj1 <;> omega
      have hRight_le : j + 1 ≤ V := by
        dsimp [nL, nR] at hj1 hj2
        split at hj1 <;> split at hj2 <;> omega
      have hU := hUnk (j + 1) hRight_ge hRight_le (by omega)
      have hPt := inA_step_point_unkilled w a p hw Z S (j + 1) (by omega)
        (hBlk (j + 1) hRight_ge hRight_le (by omega)) hU.1 hU.2.1 hU.2.2
      have hS := hPt.1 (by omega)
      have heq : j + 1 - 1 = j := by omega
      rwa [heq] at hS
  · rintro ⟨h1, h2, h3⟩
    have hU := hUnk (2 * a + 3) h1 h2 h3
    exact (inA_step_point_unkilled w a p hw Z S (2 * a + 3) (by omega)
      (hBlk (2 * a + 3) h1 h2 (by omega)) hU.1 hU.2.1 hU.2.2).2.2 (Or.inl rfl)
  · rintro ⟨h1, h2, h3⟩
    have hU := hUnk (2 * a + 6) h1 h2 h3
    exact (inA_step_point_unkilled w a p hw Z S (2 * a + 6) (by omega)
      (hBlk (2 * a + 6) h1 h2 (by omega)) hU.1 hU.2.1 hU.2.2).2.2 (Or.inr rfl)

/-- If `S` has at most 2 shots `s0, s_miss` outside `B`, and `s_miss ∉ K⁰` does not hit any dot of
a `Pred2Blk Z p` witness (by using `Z_eff v := Z v ∧ v ≠ s_miss`), then `lemma2_pred2blk_step1`
applies directly! -/
theorem lemma2_pred2blk_step2_one_miss (w a p : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (s0 s_miss : Fin (f1N w a a))
    (hS : ∀ v, ¬ inB w a v → v ∈ S → v = s0 ∨ v = s_miss)
    (hMissK : ¬ inK0 w a s_miss)
    (hP_eff : Pred2Blk w a hw (fun v => Z v ∧ v ≠ s_miss) p) :
    Pred2Blk w a hw (step (F1 w a a) Z S) (1 - p) := by
  let Z_eff : Fin (f1N w a a) → Prop := fun v => Z v ∧ v ≠ s_miss
  let S_eff : List (Fin (f1N w a a)) := S.filter (fun v => decide (v ≠ s_miss))
  have hS_eff : ∀ v, ¬ inB w a v → v ∈ S_eff → v = s0 := by
    intro v hv hmem
    rw [List.mem_filter] at hmem
    have hne : v ≠ s_miss := of_decide_eq_true hmem.2
    rcases hS v hv hmem.1 with rfl | rfl
    · rfl
    · exact False.elim (hne rfl)
  have hStep := lemma2_pred2blk_step1 w a p hw Z_eff S_eff s0 hS_eff hP_eff
  have hSub : ∀ v, step (F1 w a a) Z_eff S_eff v → step (F1 w a a) Z S v := by
    rintro v ⟨u, ⟨hZu, hune⟩, huSeff, hadj⟩
    refine ⟨u, hZu, ?_, hadj⟩
    intro huS
    apply huSeff
    rw [List.mem_filter]
    exact ⟨huS, decide_eq_true hune⟩
  have hK_sub : kcnt2 w a (step (F1 w a a) Z_eff S_eff) → kcnt2 w a (step (F1 w a a) Z S) := by
    rintro ⟨k1, k2, hk1, hk2, hne, hz1, hz2⟩
    exact ⟨k1, k2, hk1, hk2, hne, hSub k1 hz1, hSub k2 hz2⟩
  have hA_sub : ∀ i, i ≤ 4 * a + 9 → i % 2 = 1 - p →
      inA w a hw (step (F1 w a a) Z_eff S_eff) i → inA w a hw (step (F1 w a a) Z S) i := by
    intro i hi _ hAi
    simp only [inA] at hAi ⊢
    by_cases h1 : i ≤ 2 * a + 3
    · simp only [h1, ↓reduceDIte] at hAi ⊢
      exact hSub _ hAi
    · by_cases h2 : i ≤ 2 * a + 5
      · simp only [h1, h2, ↓reduceDIte] at hAi ⊢
        rcases hAi with ⟨k, hk, hZk⟩; exact ⟨k, hk, hSub k hZk⟩
      · simp only [h1, h2, hi, ↓reduceDIte] at hAi ⊢
        exact hSub _ hAi
  have _ := hMissK
  exact pred2Blk_mono_parity w a (1 - p) hw _ _ hA_sub hK_sub hStep

/-- Helper: if `¬ inK0 w a s_miss` and `vToIdx w a p s_miss ≠ some i`, then `inA Z i → inA (Z ∧ ≠ s_miss) i`. -/
theorem inA_remove_miss (w a p : Nat) (hw : 3 ≤ w) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (s_miss : Fin (f1N w a a))
    (hMissK : ¬ inK0 w a s_miss)
    (i : Nat) (hi : i ≤ 4 * a + 9) (hip : i % 2 = p)
    (hMissIdx : vToIdx w a p s_miss ≠ some i)
    (hAi : inA w a hw Z i) :
    inA w a hw (fun v => Z v ∧ v ≠ s_miss) i := by
  have hMap := vToIdx_pathToF1 w a p hw hp i hi hip s_miss
  simp only [inA] at hAi ⊢
  by_cases h1 : i ≤ 2 * a + 3
  · simp only [h1, ↓reduceDIte] at hAi ⊢
    exact ⟨hAi, fun heq => hMissIdx (hMap.1 h1 heq)⟩
  · by_cases h2 : i ≤ 2 * a + 5
    · simp only [h1, h2, ↓reduceDIte] at hAi ⊢
      rcases hAi with ⟨k, hk, hZk⟩
      exact ⟨k, hk, hZk, fun heq => hMissK (heq ▸ hk)⟩
    · simp only [h1, h2, hi, ↓reduceDIte] at hAi ⊢
      exact ⟨hAi, fun heq => hMissIdx (hMap.2.2 (by omega) heq)⟩

/-- **Giant-Block Collapse:** If `a ≥ 1`, `HasBlk Z₁ t0q (t1q + 2)` (length `2a + 8`), and `S₁` has at most
2 shots `s1, s2` outside `B` with `s1 ∈ C₄`, then `Pred2Blk (step Z₁ S₁) (1 - q)` holds immediately! -/
theorem giant_block_two_shots (w a q : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hq : q < 2)
    (Z₁ : Fin (f1N w a a) → Prop) (S₁ : List (Fin (f1N w a a)))
    (s1 s2 : Fin (f1N w a a))
    (hS : ∀ v, ¬ inB w a v → v ∈ S₁ → v = s1 ∨ v = s2)
    (hs1C4 : inC4 w a s1)
    (t0q t1q : Nat) (ht0q : t0q = if q = a % 2 then a else a + 1)
    (ht1q : t1q = t0q + 2 * a + 6)
    (hGiant : HasBlk w a hw Z₁ t0q (t1q + 2)) :
    Pred2Blk w a hw (step (F1 w a a) Z₁ S₁) (1 - q) := by
  have ht0q_cases : (q = a % 2 ∧ t0q = a) ∨ (q ≠ a % 2 ∧ t0q = a + 1) := by
    by_cases h : q = a % 2
    · exact Or.inl ⟨h, by simp [h] at ht0q; exact ht0q⟩
    · exact Or.inr ⟨h, by simp [h] at ht0q; exact ht0q⟩
  have hNotK0 : ¬ inK0 w a s1 := by
    simp only [inC4, inK0] at hs1C4 ⊢; omega
  have hs1Idx : vToIdx w a q s1 = some t0q ∨ vToIdx w a q s1 = some (t0q + 2) ∨
      vToIdx w a q s1 = some t1q ∨ vToIdx w a q s1 = some (t1q + 2) := by
    simp only [inC4] at hs1C4
    simp only [vToIdx]
    rcases ht0q_cases with ⟨hqm, ht0e⟩ | ⟨hqm, ht0e⟩ <;> rcases hs1C4 with h | h | h | h
    · have h1 : s1.val ≤ a + 1 := by omega
      simp only [h1, ↓reduceIte]; split
      · left; congr 1; omega
      · right; right; right; congr 1; omega
    · have h1 : s1.val ≤ a + 1 := by omega
      simp only [h1, ↓reduceIte]; split
      · left; congr 1; omega
      · right; right; right; congr 1; omega
    · have h1 : ¬ s1.val ≤ a + 1 := by omega
      have h2 : ¬ s1.val ≤ a + w - 1 := by omega
      have h3 : s1.val ≤ 2 * a + w + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]; split
      · right; left; congr 1; omega
      · right; right; left; congr 1; omega
    · have h1 : ¬ s1.val ≤ a + 1 := by omega
      have h2 : ¬ s1.val ≤ a + w - 1 := by omega
      have h3 : s1.val ≤ 2 * a + w + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]; split
      · right; left; congr 1; omega
      · right; right; left; congr 1; omega
    · have h1 : s1.val ≤ a + 1 := by omega
      simp only [h1, ↓reduceIte]; split
      · left; congr 1; omega
      · right; right; right; congr 1; omega
    · have h1 : s1.val ≤ a + 1 := by omega
      simp only [h1, ↓reduceIte]; split
      · left; congr 1; omega
      · right; right; right; congr 1; omega
    · have h1 : ¬ s1.val ≤ a + 1 := by omega
      have h2 : ¬ s1.val ≤ a + w - 1 := by omega
      have h3 : s1.val ≤ 2 * a + w + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]; split
      · right; left; congr 1; omega
      · right; right; left; congr 1; omega
    · have h1 : ¬ s1.val ≤ a + 1 := by omega
      have h2 : ¬ s1.val ≤ a + w - 1 := by omega
      have h3 : s1.val ≤ 2 * a + w + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]; split
      · right; left; congr 1; omega
      · right; right; left; congr 1; omega
  have ht0p : t0q % 2 = q := by rcases ht0q_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have ht0b : t0q ≤ a + 1 ∧ a ≤ t0q := by rcases ht0q_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  apply lemma2_pred2blk_step2_one_miss w a q hw Z₁ S₁ s2 s1
    (fun v hv hm => (hS v hv hm).symm) hNotK0
  rcases hs1Idx with hs1 | hs1 | hs1 | hs1
  · refine Or.inl ⟨t0q + 4, t1q + 2, ⟨hq, by omega, by omega, by omega, by omega⟩, ?_, fun h => by omega⟩
    intro i hi1 hi2 hip
    exact inA_remove_miss w a q hw hq Z₁ s1 hNotK0 i (by omega) (by omega)
      (by rw [hs1]; intro heq; injection heq with heq'; omega)
      (hGiant i (by omega) (by omega) (by omega))
  · refine Or.inl ⟨t0q + 4, t1q + 2, ⟨hq, by omega, by omega, by omega, by omega⟩, ?_, fun h => by omega⟩
    intro i hi1 hi2 hip
    exact inA_remove_miss w a q hw hq Z₁ s1 hNotK0 i (by omega) (by omega)
      (by rw [hs1]; intro heq; injection heq with heq'; omega)
      (hGiant i (by omega) (by omega) (by omega))
  · refine Or.inl ⟨t0q, t1q - 2, ⟨hq, by omega, by omega, by omega, by omega⟩, ?_, fun h => by omega⟩
    intro i hi1 hi2 hip
    exact inA_remove_miss w a q hw hq Z₁ s1 hNotK0 i (by omega) (by omega)
      (by rw [hs1]; intro heq; injection heq with heq'; omega)
      (hGiant i (by omega) (by omega) (by omega))
  · refine Or.inl ⟨t0q, t1q - 2, ⟨hq, by omega, by omega, by omega, by omega⟩, ?_, fun h => by omega⟩
    intro i hi1 hi2 hip
    exact inA_remove_miss w a q hw hq Z₁ s1 hNotK0 i (by omega) (by omega)
      (by rw [hs1]; intro heq; injection heq with heq'; omega)
      (hGiant i (by omega) (by omega) (by omega))

/-- **1-Hole Healing Bridge:** If filling the single dot `h ≤ 2a + 2` (`h % 2 = p`) in `Z₂` gives
`Pred2Blk (Z₂ ∪ {pathToF1 h}) p`, and both `h - 2` and `h + 2` lie in `Z₂`, and both killer shots
`effKill = some (h - 2)` and `effKill = some (h + 2)` yield `Pred2Blk (step Z₂ S) (1 - p)`,
then `Pred1Step Z₂ p` holds for ALL 1-outside-shot lists `S`! -/
theorem pred1Step_of_hole1 (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (Z₂ : Fin (f1N w a a) → Prop)
    (h : Nat) (hh_lo : 2 ≤ h) (hh_hi : h ≤ 2 * a + 2) (hhp : h % 2 = p)
    (hL : inA w a hw Z₂ (h - 2)) (hR : inA w a hw Z₂ (h + 2))
    (hFill : Pred2Blk w a hw (fun v => Z₂ v ∨ v = pathToF1 w a hw h (by omega)) p)
    (hKillL : ∀ (S : List (Fin (f1N w a a))) (s0 : Fin (f1N w a a)),
      (∀ v, ¬ inB w a v → v ∈ S → v = s0) →
      effKill w a p Z₂ s0 = some (h - 2) →
      Pred2Blk w a hw (step (F1 w a a) Z₂ S) (1 - p))
    (hKillR : ∀ (S : List (Fin (f1N w a a))) (s0 : Fin (f1N w a a)),
      (∀ v, ¬ inB w a v → v ∈ S → v = s0) →
      effKill w a p Z₂ s0 = some (h + 2) →
      Pred2Blk w a hw (step (F1 w a a) Z₂ S) (1 - p)) :
    Pred1Step w a hw Z₂ p := by
  intro S s0 hS
  by_cases h1 : effKill w a p Z₂ s0 = some (h - 2)
  · exact hKillL S s0 hS h1
  · by_cases h2 : effKill w a p Z₂ s0 = some (h + 2)
    · exact hKillR S s0 hS h2
    · let vh : Fin (f1N w a a) := pathToF1 w a hw h (by omega)
      let Z_fill : Fin (f1N w a a) → Prop := fun v => Z₂ v ∨ v = vh
      have hStep := lemma2_pred2blk_step1 w a p hw Z_fill S s0 hS hFill
      have hPtL := inA_step_point w a p hw hp Z₂ S s0 hS (h - 2) (by omega) (by omega) hL (fun heq => h1 heq.symm)
      have hPtR := inA_step_point w a p hw hp Z₂ S s0 hS (h + 2) (by omega) (by omega) hR (fun heq => h2 heq.symm)
      have hStepM1 : inA w a hw (step (F1 w a a) Z₂ S) (h - 1) := by
        have hs := hPtL.2.1 (by omega)
        have heq : h - 2 + 1 = h - 1 := by omega
        rwa [heq] at hs
      have hStepP1 : inA w a hw (step (F1 w a a) Z₂ S) (h + 1) := by
        have hs := hPtR.1 (by omega)
        have heq : h + 2 - 1 = h + 1 := by omega
        rwa [heq] at hs
      have hvh_not_K0 : ∀ k, inK0 w a k → (F1 w a a).adj vh k = false := by
        intro k hk
        simp only [F1, f1AdjBool, vh, pathToF1_val, inK0, decide_eq_false_iff_not] at hk ⊢
        split <;> omega
      have hStep_K0 : ∀ k, inK0 w a k → step (F1 w a a) Z_fill S k → step (F1 w a a) Z₂ S k := by
        rintro k hk ⟨u, hZu | rfl, huS, hadj⟩
        · exact ⟨u, hZu, huS, hadj⟩
        · rw [hvh_not_K0 k hk] at hadj; cases hadj
      have hK_sub : kcnt2 w a (step (F1 w a a) Z_fill S) → kcnt2 w a (step (F1 w a a) Z₂ S) := by
        rintro ⟨k1, k2, hk1, hk2, hne, hz1, hz2⟩
        exact ⟨k1, k2, hk1, hk2, hne, hStep_K0 k1 hk1 hz1, hStep_K0 k2 hk2 hz2⟩
      have hvh_adj_path : ∀ (j : Nat) (hj : j ≤ 2 * a + 3),
          (F1 w a a).adj vh (pathToF1 w a hw j hj) = true → j = h - 1 ∨ j = h + 1 := by
        intro j hj hadj
        simp only [F1, f1AdjBool, vh, pathToF1_val, decide_eq_true_eq] at hadj
        split at hadj <;> split at hadj <;> omega
      have hA_sub : ∀ i, i ≤ 4 * a + 9 → i % 2 = 1 - p →
          inA w a hw (step (F1 w a a) Z_fill S) i → inA w a hw (step (F1 w a a) Z₂ S) i := by
        intro i hi hip hAi
        by_cases hiM : i = h - 1
        · rw [hiM]; exact hStepM1
        · by_cases hiP : i = h + 1
          · rw [hiP]; exact hStepP1
          · simp only [inA] at hAi ⊢
            by_cases c1 : i ≤ 2 * a + 3
            · simp only [c1, ↓reduceDIte] at hAi ⊢
              rcases hAi with ⟨u, hZu | rfl, huS, hadj⟩
              · exact ⟨u, hZu, huS, hadj⟩
              · rcases hvh_adj_path i c1 hadj with hEq | hEq
                · exact False.elim (hiM hEq)
                · exact False.elim (hiP hEq)
            · by_cases c2 : i ≤ 2 * a + 5
              · simp only [c1, c2, ↓reduceDIte] at hAi ⊢
                rcases hAi with ⟨k, hk, hZk⟩
                exact ⟨k, hk, hStep_K0 k hk hZk⟩
              · simp only [c1, c2, hi, ↓reduceDIte] at hAi ⊢
                rcases hAi with ⟨u, hZu | rfl, huS, hadj⟩
                · exact ⟨u, hZu, huS, hadj⟩
                · rcases hvh_adj_path (4 * a + 9 - i) (by omega) hadj with hEq | hEq <;> omega
      exact pred2Blk_mono_parity w a (1 - p) hw _ _ hA_sub hK_sub hStep

/-! ### Layer 2: Automatic `kcnt2` Clean-Pair Constructor & Pure-Nat Lemma 3 Arithmetic -/

/-- Exact trimmed pair validity for two parity-`p` blocks `[U1, V1]` and `[U2, V2]`. -/
def ValidPairTrim (a p U1 V1 U2 V2 : Nat) : Prop :=
  U1 ≤ V1 ∧ U2 ≤ V2 ∧ V2 ≤ 4 * a + 9 ∧
  ((U2 ≤ V1 + 2 ∧ ValidA a p U1 (max V1 V2)) ∨
   (V1 + 2 < U2 ∧ (
     ValidB a p U1 V1 U2 V2 ∨
     (∃ l1, U1 ≤ l1 ∧ l1 ≤ V1 ∧ ValidB a p l1 V1 U2 V2) ∨
     (∃ r2, U2 ≤ r2 ∧ r2 ≤ V2 ∧ ValidB a p U1 V1 U2 r2))))

/-- Automatic `kcnt2` from `hasBlk_step_clean` whenever a non-singleton subblock `[u, v]` of
`[nL, nR]` hits `u = 2a + 5` or `v = 2a + 4`. -/
theorem hasBlk_step_clean_kcnt2 (w a p : Nat) (hw : 3 ≤ w) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (A B : Nat) (hAp : A % 2 = p) (hBp : B % 2 = p) (hAB : A ≤ B) (hBN : B ≤ 4 * a + 9)
    (hBlk : HasBlk w a hw Z A B)
    (hUnk : ∀ i, A ≤ i → i ≤ B → i % 2 = p →
      (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S) ∧
      (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k, inK0 w a k ∧ Z k ∧ k ∉ S) ∧
      (∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S))
    (u v : Nat)
    (hu : (if A = 0 then 1 else A - 1) ≤ u)
    (hv : v ≤ (if B = 4 * a + 9 then 4 * a + 8 else B + 1))
    (huv : u + 2 ≤ v)
    (hup : u % 2 = 1 - p) (hvp : v % 2 = 1 - p)
    (hEnd : u = 2 * a + 5 ∨ v = 2 * a + 4) :
    kcnt2 w a (step (F1 w a a) Z S) := by
  have hSt := hasBlk_step_clean w a p hw hp Z S A B hAp hBp hAB hBN hBlk hUnk
  rcases hEnd with rfl | rfl
  · exact hSt.2.2 ⟨by split at hu <;> omega, by split at hv <;> omega, by omega⟩
  · exact hSt.2.1 ⟨by split at hu <;> omega, by split at hv <;> omega, by omega⟩

/-- Given two clean unkilled parity-`q` blocks `[A1, B1]` and `[A2, B2]` in `Z` whose 1-step
expansions `[U1, V1]` and `[U2, V2]` satisfy `ValidPairTrim a (1 - q) U1 V1 U2 V2`,
`Pred2Blk (step Z S) (1 - q)` holds automatically (including the `kcnt2` guard!). -/
theorem pred2Blk_of_clean_pair (w a q : Nat) (hw : 3 ≤ w) (hq : q < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (A1 B1 A2 B2 : Nat)
    (hA1p : A1 % 2 = q) (hB1p : B1 % 2 = q) (hAB1 : A1 ≤ B1) (hB1N : B1 ≤ 4 * a + 9)
    (hA2p : A2 % 2 = q) (hB2p : B2 % 2 = q) (hAB2 : A2 ≤ B2) (hB2N : B2 ≤ 4 * a + 9)
    (hBlk1 : HasBlk w a hw Z A1 B1) (hBlk2 : HasBlk w a hw Z A2 B2)
    (hUnk1 : ∀ i, A1 ≤ i → i ≤ B1 → i % 2 = q →
      (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S) ∧
      (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k, inK0 w a k ∧ Z k ∧ k ∉ S) ∧
      (∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S))
    (hUnk2 : ∀ i, A2 ≤ i → i ≤ B2 → i % 2 = q →
      (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S) ∧
      (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k, inK0 w a k ∧ Z k ∧ k ∉ S) ∧
      (∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S))
    (hVT : ValidPairTrim a (1 - q)
      (if A1 = 0 then 1 else A1 - 1) (if B1 = 4 * a + 9 then 4 * a + 8 else B1 + 1)
      (if A2 = 0 then 1 else A2 - 1) (if B2 = 4 * a + 9 then 4 * a + 8 else B2 + 1)) :
    Pred2Blk w a hw (step (F1 w a a) Z S) (1 - q) := by
  rcases hasBlk_step_clean w a q hw hq Z S A1 B1 hA1p hB1p hAB1 hB1N hBlk1 hUnk1 with ⟨hS1, hK1a, hK1b⟩
  rcases hasBlk_step_clean w a q hw hq Z S A2 B2 hA2p hB2p hAB2 hB2N hBlk2 hUnk2 with ⟨hS2, hK2a, hK2b⟩
  generalize hU1eq : (if A1 = 0 then 1 else A1 - 1) = U1 at hS1 hVT
  generalize hV1eq : (if B1 = 4 * a + 9 then 4 * a + 8 else B1 + 1) = V1 at hS1 hVT
  generalize hU2eq : (if A2 = 0 then 1 else A2 - 1) = U2 at hS2 hVT
  generalize hV2eq : (if B2 = 4 * a + 9 then 4 * a + 8 else B2 + 1) = V2 at hS2 hVT
  have hU1p : U1 % 2 = 1 - q := by split at hU1eq <;> omega
  have hV1p : V1 % 2 = 1 - q := by split at hV1eq <;> omega
  have hU2p : U2 % 2 = 1 - q := by split at hU2eq <;> omega
  have hV2p : V2 % 2 = 1 - q := by split at hV2eq <;> omega
  have hK_sub1 : ∀ u v, U1 ≤ u → v ≤ V1 → u + 2 ≤ v → u % 2 = 1 - q → v % 2 = 1 - q →
      (u = 2 * a + 5 ∨ v = 2 * a + 4) → kcnt2 w a (step (F1 w a a) Z S) := by
    intro u v hu hv huv hup hvp hEnd
    rcases hEnd with rfl | rfl
    · exact hK1b ⟨by split at hU1eq <;> omega, by split at hV1eq <;> omega, by omega⟩
    · exact hK1a ⟨by split at hU1eq <;> omega, by split at hV1eq <;> omega, by omega⟩
  have hK_sub2 : ∀ u v, U2 ≤ u → v ≤ V2 → u + 2 ≤ v → u % 2 = 1 - q → v % 2 = 1 - q →
      (u = 2 * a + 5 ∨ v = 2 * a + 4) → kcnt2 w a (step (F1 w a a) Z S) := by
    intro u v hu hv huv hup hvp hEnd
    rcases hEnd with rfl | rfl
    · exact hK2b ⟨by split at hU2eq <;> omega, by split at hV2eq <;> omega, by omega⟩
    · exact hK2a ⟨by split at hU2eq <;> omega, by split at hV2eq <;> omega, by omega⟩
  have hB_end_kcnt2 : ∀ (u1 v1 u2 v2 : Nat),
      U1 ≤ u1 → v1 ≤ V1 → U2 ≤ u2 → v2 ≤ V2 →
      ValidB a (1 - q) u1 v1 u2 v2 →
      (u1 = 2 * a + 5 ∨ v1 = 2 * a + 4 ∨ u2 = 2 * a + 5 ∨ v2 = 2 * a + 4) →
      kcnt2 w a (step (F1 w a a) Z S) := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 hVB hEnd
    rcases hVB with ⟨_, h1p, h2p, h3p, h4p, h12, _, h34, _, hSing1, hSing2, _, _, _, _, _, _⟩
    rcases hEnd with h | h | h | h
    · have hlt : u1 + 2 ≤ v1 := Classical.byContradiction fun hc => by
        have heq : v1 = u1 := by omega
        have := hSing1 heq; omega
      exact hK_sub1 u1 v1 hu1 hv1 hlt h1p h2p (Or.inl h)
    · have hlt : u1 + 2 ≤ v1 := Classical.byContradiction fun hc => by
        have heq : v1 = u1 := by omega
        have := hSing1 heq; omega
      exact hK_sub1 u1 v1 hu1 hv1 hlt h1p h2p (Or.inr h)
    · have hlt : u2 + 2 ≤ v2 := Classical.byContradiction fun hc => by
        have heq : v2 = u2 := by omega
        have := hSing2 heq; omega
      exact hK_sub2 u2 v2 hu2 hv2 hlt h3p h4p (Or.inl h)
    · have hlt : u2 + 2 ≤ v2 := Classical.byContradiction fun hc => by
        have heq : v2 = u2 := by omega
        have := hSing2 heq; omega
      exact hK_sub2 u2 v2 hu2 hv2 hlt h3p h4p (Or.inr h)
  rcases hVT with ⟨hUV1, hUV2, hV2N, ⟨hM, hVA⟩ | ⟨hSep, hBcase⟩⟩
  · left
    refine ⟨U1, max V1 V2, hVA, ?_, ?_⟩
    · by_cases hle : V1 ≤ V2
      · rw [Nat.max_eq_right hle]
        exact hasBlk_merge w a hw (step (F1 w a a) Z S) U1 V1 U2 V2 (by omega) (by omega) hM hS1 hS2
      · rw [Nat.max_eq_left (by omega)]
        exact hS1
    · intro hEnd
      rcases hEnd with hU1 | hMax
      · exact hK1b ⟨by split at hU1eq <;> omega, by split at hU1eq <;> split at hV1eq <;> omega,
          by split at hU1eq <;> omega⟩
      · by_cases hle : V1 ≤ V2
        · rw [Nat.max_eq_right hle] at hMax
          exact hK2a ⟨by split at hV2eq <;> omega, by split at hV2eq <;> omega, by split at hV2eq <;> omega⟩
        · rw [Nat.max_eq_left (by omega)] at hMax
          exact hK1a ⟨by split at hV1eq <;> omega, by split at hV1eq <;> omega, by split at hV1eq <;> omega⟩
  · rcases hBcase with hVB | ⟨l1, hU1l1, _, hVB⟩ | ⟨r2, _, hr2V2, hVB⟩
    · exact Or.inr ⟨U1, V1, U2, V2, hVB, hS1, hS2, hB_end_kcnt2 U1 V1 U2 V2 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hVB⟩
    · have hMod : l1 % 2 = U1 % 2 := by have := hVB.2.1; omega
      exact Or.inr ⟨l1, V1, U2, V2, hVB, hasBlk_sub w a hw _ U1 V1 l1 V1 hU1l1 (Nat.le_refl _) hMod hS1, hS2,
        hB_end_kcnt2 l1 V1 U2 V2 hU1l1 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hVB⟩
    · exact Or.inr ⟨U1, V1, U2, r2, hVB, hS1, hasBlk_sub w a hw _ U2 V2 U2 r2 (Nat.le_refl _) hr2V2 rfl hS2,
        hB_end_kcnt2 U1 V1 U2 r2 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hr2V2 hVB⟩

/-! ### Layer 2b: Pure-Nat Arithmetic Witnesses for Lemma 3 -/

private theorem validPairTrim_auto (a p U1 V1 U2 V2 : Nat)
    (hp : p < 2) (h1p : U1 % 2 = p) (h2p : V1 % 2 = p) (h3p : U2 % 2 = p) (h4p : V2 % 2 = p)
    (h1 : U1 ≤ V1) (hV1N : V1 ≤ 4 * a + 9) (h2 : U2 ≤ V2) (h3 : V2 ≤ 4 * a + 9)
    (hM : U2 ≤ V1 + 2 → U1 + 2 * a + 4 ≤ max V1 V2)
    (hGap : V1 + 2 < U2 → U2 ≤ V1 + 2 * a + 4)
    (hSpan : V1 + 2 < U2 → U1 + 2 * a + 6 ≤ V2)
    (hS1 : V1 + 2 < U2 → V1 = U1 → U1 ≤ 1)
    (hS2 : V1 + 2 < U2 → V2 = U2 → 4 * a + 8 ≤ V2)
    (hRR : V1 + 2 < U2 → 4 * a + 10 ≤ V1 + V2 ∨ 4 * a + 8 ≤ V2)
    (hLL : V1 + 2 < U2 → U1 + U2 ≤ 4 * a + 8 ∨ U1 ≤ 1)
    (hTrimL : V1 + 2 < U2 → U1 + V1 + V2 < U2 + 2 * a + 4 → V2 < 4 * a + 8 →
      ∀ l1, l1 + V1 + V2 = U2 + 2 * a + 4 →
      l1 ≤ V1 ∧ l1 + 2 * a + 6 ≤ V2 ∧ (V1 = l1 → l1 ≤ 1) ∧
      (l1 + U2 ≤ 4 * a + 8 ∨ l1 ≤ 1) ∧
      (U2 + V2 + l1 + 2 * a + 4 ≤ 2 * (4 * a + 9) + V1 ∨ l1 ≤ 1))
    (hTrimR : V1 + 2 < U2 → 2 * (4 * a + 9) + V1 < U2 + V2 + U1 + 2 * a + 4 → 1 < U1 →
      ∀ r2, r2 + U2 + U1 = 6 * a + 14 + V1 →
      U2 ≤ r2 ∧ U1 + 2 * a + 6 ≤ r2 ∧ (r2 = U2 → 4 * a + 8 ≤ r2) ∧
      (4 * a + 10 ≤ V1 + r2 ∨ 4 * a + 8 ≤ r2) ∧
      (U2 + 2 * a + 4 ≤ U1 + V1 + r2 ∨ 4 * a + 8 ≤ r2)) :
    ValidPairTrim a p U1 V1 U2 V2 := by
  refine ⟨h1, h2, h3, ?_⟩
  by_cases hm : U2 ≤ V1 + 2
  · left
    refine ⟨hm, hp, h1p, ?_, ?_, hM hm⟩
    · by_cases h : V1 ≤ V2
      · rw [Nat.max_eq_right h]; exact h4p
      · rw [Nat.max_eq_left (by omega)]; exact h2p
    · by_cases h : V1 ≤ V2
      · rw [Nat.max_eq_right h]; exact h3
      · rw [Nat.max_eq_left (by omega)]; exact hV1N
  · right
    refine ⟨by omega, ?_⟩
    have hSep : V1 + 2 < U2 := by omega
    by_cases hPL : U2 + 2 * a + 4 ≤ U1 + V1 + V2 ∨ 4 * a + 8 ≤ V2
    · by_cases hPR : U2 + V2 + U1 + 2 * a + 4 ≤ 2 * (4 * a + 9) + V1 ∨ U1 ≤ 1
      · exact Or.inl ⟨hp, h1p, h2p, h3p, h4p, h1, by omega, h2, h3,
          hS1 hSep, hS2 hSep, hGap hSep, hSpan hSep, hRR hSep, hLL hSep, hPL, hPR⟩
      · right; right
        have hPR1 : 2 * (4 * a + 9) + V1 < U2 + V2 + U1 + 2 * a + 4 := by omega
        have hU1gt : 1 < U1 := by omega
        have hU2_le : U2 + U1 ≤ 6 * a + 14 + V1 := by
          have := hGap hSep; have := hSpan hSep; omega
        let r2 := 6 * a + 14 + V1 - (U2 + U1)
        have hr2_eq : r2 + U2 + U1 = 6 * a + 14 + V1 := by dsimp [r2]; omega
        have hT := hTrimR hSep hPR1 hU1gt r2 hr2_eq
        have hr2_le : r2 ≤ V2 := by omega
        have hr2_p : r2 % 2 = p := by omega
        have hr2_N : r2 ≤ 4 * a + 9 := by omega
        have hr2_PR : U2 + r2 + U1 + 2 * a + 4 ≤ 2 * (4 * a + 9) + V1 := by omega
        exact ⟨r2, hT.1, hr2_le,
          ⟨hp, h1p, h2p, h3p, hr2_p, h1, by omega, hT.1, hr2_N,
           hS1 hSep, hT.2.2.1, hGap hSep, hT.2.1, hT.2.2.2.1, hLL hSep, hT.2.2.2.2,
           Or.inl hr2_PR⟩⟩
    · right; left
      have hPL1 : U1 + V1 + V2 < U2 + 2 * a + 4 := by omega
      have hV2lt : V2 < 4 * a + 8 := by omega
      have hV12_le : V1 + V2 ≤ U2 + 2 * a + 4 := by omega
      let l1 := U2 + 2 * a + 4 - (V1 + V2)
      have hl1_eq : l1 + V1 + V2 = U2 + 2 * a + 4 := by dsimp [l1]; omega
      have hT := hTrimL hSep hPL1 hV2lt l1 hl1_eq
      have hl1_ge : U1 ≤ l1 := by omega
      have hl1_p : l1 % 2 = p := by omega
      have hl1_PL : U2 + 2 * a + 4 ≤ l1 + V1 + V2 := by omega
      exact ⟨l1, hl1_ge, hT.1,
        ⟨hp, hl1_p, h2p, h3p, h4p, hT.1, by omega, h2, h3,
         hT.2.2.1, hS2 hSep, hGap hSep, hT.2.1, hRR hSep, hT.2.2.2.1,
         Or.inl hl1_PL, hT.2.2.2.2⟩⟩

theorem l3_arith_alt_eq (a p R1 mL mR : Nat)
    (ha : 1 ≤ a) (hp : p < 2) (hpa : p = a % 2)
    (hR1p : R1 % 2 = p) (hR1lo : a + 4 ≤ R1) (hR1hi : R1 < 3 * a + 6)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p)
    (hmL_le : mL ≤ 3 * a + 6) (hmR_ge : 3 * a + 10 ≤ mR) (hmR_N : mR ≤ 4 * a + 9) :
    ValidPairTrim a p (a + 2) (R1 + 2) mL mR := by
  apply validPairTrim_auto a p (a + 2) (R1 + 2) mL mR hp (by omega) (by omega) hmLp hmRp
    (by omega) (by omega) (by omega) hmR_N
  · intro _; omega
  · intro _; omega
  · intro _; omega
  · intro _ hEq; omega
  · intro _ hEq; omega
  · intro _; left; omega
  · intro _; left; omega
  · intro _ hPL hV2lt _ _; exfalso; omega
  · intro _ hPR hU1gt r2 hr2
    exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩

theorem l3_arith_alt_ne (a p A1 mL mR : Nat)
    (ha : 1 ≤ a) (hp : p < 2) (hpa : p ≠ a % 2)
    (hA1p : A1 % 2 = 1 - p) (hA1_le : A1 ≤ a)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p)
    (hmL_le : mL ≤ 3 * a + 5) (hmR_ge : 3 * a + 9 ≤ mR) (hmR_N : mR ≤ 4 * a + 9) :
    ValidPairTrim a p (if A1 = 0 then 1 else A1 - 1) (a + 1) mL mR := by
  generalize hLl : (if A1 = 0 then 1 else A1 - 1) = Ll
  have hLlp : Ll % 2 = p := by split at hLl <;> omega
  have hLlb : Ll ≤ a := by split at hLl <;> omega
  have hLl_strict : Ll < a + 1 := by omega
  have ha1p : (a + 1) % 2 = p := by omega
  clear hLl hA1p hpa
  apply validPairTrim_auto a p Ll (a + 1) mL mR hp hLlp ha1p hmLp hmRp
    (by omega) (by omega) (by omega) hmR_N
  all_goals clear hLlp ha1p hmLp hmRp
  · intro _; omega
  · intro _; omega
  · intro _; omega
  · intro _ hEq; omega
  · intro _ hEq; omega
  · intro _; left; omega
  · intro _; left; omega
  · intro _ hPL hV2lt l1 hl1
    exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩
  · intro _ hPR hU1gt r2 hr2
    exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩

private theorem l3_arith_t0q_core (a p A1 R1 mL mR t0q Ll nmR nLl : Nat)
    (hp : p < 2)
    (hA1p : A1 % 2 = 1 - p) (hR1p : R1 % 2 = p)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p) (hmL_pos : 1 ≤ mL) (hmR_N : mR ≤ 4 * a + 9)
    (ht0q_lo : a ≤ t0q) (ht0q_hi : t0q ≤ a + 1) (ht0q_mod : t0q % 2 = 1 - p)
    (hA1_lt : A1 < t0q)
    (hR1lo : t0q + 3 ≤ R1) (hR1hi : R1 < t0q + 2 * a + 5)
    (hmL_le : mL ≤ t0q + 2 * a + 5) (hmR_ge : t0q + 2 * a + 9 ≤ mR)
    (hLlp : Ll % 2 = p) (hLl_le_A1 : Ll ≤ A1 + 1) (hLl_lo : A1 ≤ Ll + 1)
    (hLl_eq_sub : 0 < A1 → Ll + 1 = A1) (hLl_zero : A1 = 0 → Ll = 1)
    (hnmRp : nmR % 2 = 1 - p) (hnmR_hi : nmR ≤ 4 * a + 9)
    (hnmR_lo : t0q + 2 * a + 10 ≤ nmR ∨ nmR = 4 * a + 8)
    (hnLlp : nLl % 2 = 1 - p) (hnLl_le : nLl ≤ Ll + 1) (hnLl_lo : Ll ≤ nLl + 1)
    (hnLl_eq_sub : 0 < Ll → nLl + 1 = Ll) (hnLl_zero : Ll = 0 → nLl = 1) :
    ValidPairTrim a p Ll (R1 + 2) mL mR ∧
    ValidPairTrim a (1 - p) (t0q + 2) (R1 + 3) (mL - 1) nmR ∧
    ValidPairTrim a (1 - p) nLl t0q (mL - 1) nmR := by
  have hA1_gap : A1 + 2 ≤ t0q := by
    clear hR1p hmLp hmRp hLlp hnmRp hnLlp hnmR_lo hLl_eq_sub hLl_zero hnLl_eq_sub hnLl_zero; omega
  have hLlb : Ll ≤ t0q - 1 := by
    clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hnmRp hnLlp hnmR_lo hnLl_eq_sub hnLl_zero
    by_cases h0 : A1 = 0
    · have := hLl_zero h0; omega
    · have := hLl_eq_sub (by omega); omega
  have hnLlb : nLl ≤ t0q := by
    clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hnmRp hnLlp hnmR_lo hLl_eq_sub hLl_zero hnLl_eq_sub hnLl_zero; omega
  have hR12p : (R1 + 2) % 2 = p := by
    clear hA1p hmLp hmRp ht0q_mod hLlp hnmRp hnLlp hnmR_lo; omega
  have ht0q2p : (t0q + 2) % 2 = 1 - p := by
    clear hA1p hR1p hmLp hmRp hLlp hnmRp hnLlp hnmR_lo; omega
  have hR13p : (R1 + 3) % 2 = 1 - p := by
    clear hA1p hmLp hmRp ht0q_mod hLlp hnmRp hnLlp hnmR_lo; omega
  have hmLm1p : (mL - 1) % 2 = 1 - p := by
    clear hA1p hR1p hmRp ht0q_mod hLlp hnmRp hnLlp hnmR_lo; omega
  have hnLl_sing : t0q = nLl → nLl ≤ 1 := by
    clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hnmRp hnLlp hnmR_lo hLl_eq_sub hLl_zero
    intro hEq
    by_cases h0 : Ll = 0
    · have := hnLl_zero h0; omega
    · have := hnLl_eq_sub (by omega); omega
  clear hA1p hR1p hLl_eq_sub hLl_zero hnLl_eq_sub hnLl_zero
  refine ⟨?_, ?_, ?_⟩
  · apply validPairTrim_auto a p Ll (R1 + 2) mL mR hp hLlp hR12p hmLp hmRp
      (by omega) (by omega) (by omega) hmR_N
    all_goals clear hR12p hmLp hmRp ht0q2p hR13p hmLm1p ht0q_mod hLlp hnmRp hnLlp hnmR_lo
    · intro _; omega
    · intro _; omega
    · intro _; omega
    · intro _ _; omega
    · intro _ _; omega
    · intro _; left; omega
    · intro _; left; omega
    · intro _ _ _ l1 hl1
      exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩
    · intro _ _ _ r2 hr2
      exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩
  · rcases hnmR_lo with hnm | hnm
    · apply validPairTrim_auto a (1 - p) (t0q + 2) (R1 + 3) (mL - 1) nmR (by omega)
        ht0q2p hR13p hmLm1p hnmRp
        (by omega) (by omega) (by omega) hnmR_hi
      all_goals clear hR12p hmLp hmRp ht0q2p hR13p hmLm1p ht0q_mod hLlp hnmRp hnLlp
      · intro _; omega
      · intro _; omega
      · intro _; omega
      · intro _ _; omega
      · intro _ _; omega
      · intro _; left; omega
      · intro _; left; omega
      · intro _ _ _ _ _; exfalso; omega
      · intro _ _ _ r2 hr2
        exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩
    · apply validPairTrim_auto a (1 - p) (t0q + 2) (R1 + 3) (mL - 1) nmR (by omega)
        ht0q2p hR13p hmLm1p hnmRp
        (by omega) (by omega) (by omega) hnmR_hi
      all_goals clear hR12p hmLp hmRp ht0q2p hR13p hmLm1p ht0q_mod hLlp hnmRp hnLlp
      · intro _; omega
      · intro _; omega
      · intro _; omega
      · intro _ _; omega
      · intro _ _; omega
      · intro _; right; omega
      · intro _; left; omega
      · intro _ _ _ _ _; exfalso; omega
      · intro _ _ _ r2 hr2
        exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩
  · rcases hnmR_lo with hnm | hnm
    · apply validPairTrim_auto a (1 - p) nLl t0q (mL - 1) nmR (by omega)
        hnLlp ht0q_mod hmLm1p hnmRp
        hnLlb (by omega) (by omega) hnmR_hi
      all_goals clear hR12p hmLp hmRp ht0q2p hR13p hmLm1p ht0q_mod hLlp hnmRp hnLlp
      · intro _; omega
      · intro _; omega
      · intro _; omega
      · intro _ hEq; exact hnLl_sing hEq
      · intro _ _; omega
      · intro _; left; omega
      · intro _; left; omega
      · intro _ _ _ l1 hl1
        exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩
      · intro _ _ _ r2 hr2
        exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩
    · apply validPairTrim_auto a (1 - p) nLl t0q (mL - 1) nmR (by omega)
        hnLlp ht0q_mod hmLm1p hnmRp
        hnLlb (by omega) (by omega) hnmR_hi
      all_goals clear hR12p hmLp hmRp ht0q2p hR13p hmLm1p ht0q_mod hLlp hnmRp hnLlp
      · intro _; omega
      · intro _; omega
      · intro _; omega
      · intro _ hEq; exact hnLl_sing hEq
      · intro _ _; omega
      · intro _; right; omega
      · intro _; left; omega
      · intro _ _ _ _ _; exfalso; omega
      · intro _ _ _ r2 hr2
        exact ⟨by omega, by omega, fun _ => by omega, Or.inl (by omega), Or.inl (by omega)⟩

theorem l3_arith_t0q (a p A1 R1 mL mR : Nat)
    (_ha : 1 ≤ a) (hp : p < 2)
    (hA1p : A1 % 2 = 1 - p)
    (hR1p : R1 % 2 = p)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p) (hmL_pos : 1 ≤ mL) (hmR_N : mR ≤ 4 * a + 9)
    (t0q : Nat) (ht0q : t0q = if p = a % 2 then a + 1 else a)
    (hA1_lt : A1 < t0q)
    (hR1lo : t0q + 3 ≤ R1) (hR1hi : R1 < t0q + 2 * a + 5)
    (hmL_le : mL ≤ t0q + 2 * a + 5) (hmR_ge : t0q + 2 * a + 9 ≤ mR) :
    ValidPairTrim a p (if A1 = 0 then 1 else A1 - 1) (R1 + 2) mL mR ∧
    ValidPairTrim a (1 - p) (t0q + 2) (R1 + 3) (mL - 1) (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) ∧
    ValidPairTrim a (1 - p) (if (if A1 = 0 then 1 else A1 - 1) = 0 then 1 else (if A1 = 0 then 1 else A1 - 1) - 1)
      t0q (mL - 1) (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) := by
  have ht0q_lo : a ≤ t0q := by clear hA1p hR1p hmLp hmRp; split at ht0q <;> omega
  have ht0q_hi : t0q ≤ a + 1 := by clear hA1p hR1p hmLp hmRp; split at ht0q <;> omega
  have ht0q_mod : t0q % 2 = 1 - p := by clear hA1p hR1p hmLp hmRp; split at ht0q <;> omega
  have hnmR_lo : t0q + 2 * a + 10 ≤ (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) ∨
      (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) = 4 * a + 8 := by
    by_cases h : mR = 4 * a + 9
    · right; simp only [h, ↓reduceIte]
    · left; simp only [h, ↓reduceIte]; omega
  let Ll := if A1 = 0 then 1 else A1 - 1
  refine l3_arith_t0q_core a p A1 R1 mL mR t0q Ll
    (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1)
    (if Ll = 0 then 1 else Ll - 1)
    hp hA1p hR1p hmLp hmRp hmL_pos hmR_N ht0q_lo ht0q_hi ht0q_mod hA1_lt hR1lo hR1hi hmL_le hmR_ge
    (by clear hR1p hmLp hmRp ht0q; dsimp [Ll]; split <;> omega)
    (by clear hA1p hR1p hmLp hmRp ht0q; dsimp [Ll]; split <;> omega)
    (by clear hA1p hR1p hmLp hmRp ht0q; dsimp [Ll]; split <;> omega)
    (fun h => by clear hA1p hR1p hmLp hmRp ht0q; dsimp [Ll]; split <;> omega)
    (fun h => by clear hA1p hR1p hmLp hmRp ht0q; dsimp [Ll]; split <;> omega)
    (by clear hA1p hR1p hmLp ht0q; split <;> omega)
    (by clear hA1p hR1p hmLp hmRp ht0q; split <;> omega)
    hnmR_lo
    (by clear hR1p hmLp hmRp ht0q; dsimp [Ll]; split <;> split <;> omega)
    (by clear hA1p hR1p hmLp hmRp ht0q; split <;> omega)
    (by clear hA1p hR1p hmLp hmRp ht0q; split <;> omega)
    (fun h => by clear hA1p hR1p hmLp hmRp ht0q; split <;> omega)
    (fun h => by clear hA1p hR1p hmLp hmRp ht0q; split <;> omega)

/-! ### Layer 3: Exact 3-State Invariant Closure & `F1_diag_not_wins` -/

def State0 (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop) : Prop :=
  CoreB w a Z ∧ ∃ p : Nat, Pred2Blk w a hw Z p

def State1 (w a : Nat) (hw : 3 ≤ w) (Z₁ : Fin (f1N w a a) → Prop) : Prop :=
  ∃ (b0 : Fin (f1N w a a)) (p : Nat),
    inB w a b0 ∧ p < 2 ∧
    (∀ b, inB w a b → b ≠ b0 → Z₁ b) ∧
    (∀ c, inC4 w a c → Z₁ c) ∧
    (let q := 1 - p
     let t0q := if q = a % 2 then a else a + 1
     let t1q := t0q + 2 * a + 6
     HasBlk w a hw Z₁ t0q (t1q + 2) ∨
     ((∀ s_miss : Fin (f1N w a a),
        ((p = a % 2 ∧ s_miss.val = a + w) ∨ (p ≠ a % 2 ∧ s_miss.val = a + 1)) →
        Pred2Blk w a hw (fun v => Z₁ v ∧ v ≠ s_miss) q) ∧
      ∃ A1 R1 : Nat,
        A1 % 2 = q ∧ R1 % 2 = p ∧
        (p = a % 2 → A1 < t0q) ∧ (p ≠ a % 2 → (A1 < t0q ∨ (a = 1 ∧ A1 = 1 ∧ 6 ≤ R1))) ∧
        t0q + 3 ≤ R1 ∧ R1 < t0q + 2 * a + 5 ∧
        HasBlk w a hw Z₁ A1 (R1 + 1)))

def State2 (w a : Nat) (hw : 3 ≤ w) (Z₂ : Fin (f1N w a a) → Prop) : Prop :=
  CoreB w a Z₂ ∧ HasThreeC4 w a Z₂ ∧ ∃ p : Nat, Pred1Step w a hw Z₂ p

def Inv3 (w a : Nat) (hw : 3 ≤ w) (Z : Fin (f1N w a a) → Prop) : Prop :=
  State0 w a hw Z ∨ State1 w a hw Z ∨ State2 w a hw Z

private theorem c4_gives_inA (w a q : Nat) (hw : 3 ≤ w) (_hq : q < 2)
    (Z : Fin (f1N w a a) → Prop) (hC4 : ∀ c, inC4 w a c → Z c)
    (i : Nat) (ht0q : let t0q := if q = a % 2 then a else a + 1;
      i = t0q ∨ i = t0q + 2 ∨ i = t0q + 2 * a + 6 ∨ i = t0q + 2 * a + 8) :
    inA w a hw Z i := by
  dsimp only at ht0q
  by_cases hq' : q = a % 2
  · simp only [hq', ↓reduceIte] at ht0q
    rcases ht0q with hi | hi | hi | hi <;> rw [hi]
    · have h1 : a ≤ 2 * a + 3 := by omega
      simp only [inA, h1, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega
    · have h1 : a + 2 ≤ 2 * a + 3 := by omega
      simp only [inA, h1, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega
    · have h1 : ¬ a + 2 * a + 6 ≤ 2 * a + 3 := by omega
      have h2 : ¬ a + 2 * a + 6 ≤ 2 * a + 5 := by omega
      have h3 : a + 2 * a + 6 ≤ 4 * a + 9 := by omega
      simp only [inA, h1, h2, h3, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega
    · have h1 : ¬ a + 2 * a + 8 ≤ 2 * a + 3 := by omega
      have h2 : ¬ a + 2 * a + 8 ≤ 2 * a + 5 := by omega
      have h3 : a + 2 * a + 8 ≤ 4 * a + 9 := by omega
      simp only [inA, h1, h2, h3, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega
  · simp only [hq', ↓reduceIte] at ht0q
    rcases ht0q with hi | hi | hi | hi <;> rw [hi]
    · have h1 : a + 1 ≤ 2 * a + 3 := by omega
      simp only [inA, h1, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega
    · have h1 : a + 3 ≤ 2 * a + 3 := by omega
      simp only [inA, h1, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega
    · have h1 : ¬ a + 1 + 2 * a + 6 ≤ 2 * a + 3 := by omega
      have h2 : ¬ a + 1 + 2 * a + 6 ≤ 2 * a + 5 := by omega
      have h3 : a + 1 + 2 * a + 6 ≤ 4 * a + 9 := by omega
      simp only [inA, h1, h2, h3, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega
    · have h1 : ¬ a + 1 + 2 * a + 8 ≤ 2 * a + 3 := by omega
      have h2 : ¬ a + 1 + 2 * a + 8 ≤ 2 * a + 5 := by omega
      have h3 : a + 1 + 2 * a + 8 ≤ 4 * a + 9 := by omega
      simp only [inA, h1, h2, h3, ↓reduceDIte]
      apply hC4; simp only [inC4, pathToF1_val]; split <;> omega

private theorem c4_not_mem_S_of_not_C4 (w a : Nat) (hw : 3 ≤ w)
    (S : List (Fin (f1N w a a))) (hOnlyC4 : ∀ v, ¬ inB w a v → v ∈ S → inC4 w a v) :
    (∀ i (hi : i ≤ 2 * a + 3), ¬ (i = a ∨ i = a + 1 ∨ i = a + 2 ∨ i = a + 3) →
      pathToF1 w a hw i hi ∉ S) ∧
    (∀ k, inK0 w a k → k ∉ S) := by
  refine ⟨?_, ?_⟩
  · intro i hi hne hmem
    have hnotB : ¬ inB w a (pathToF1 w a hw i hi) := by
      simp only [inB, pathToF1_val]; split <;> omega
    have hc4 := hOnlyC4 _ hnotB hmem
    simp only [inC4, pathToF1_val] at hc4
    split at hc4 <;> omega
  · intro k hk hmem
    have hnotB : ¬ inB w a k := by simp only [inB, inK0] at hk ⊢; omega
    have hc4 := hOnlyC4 _ hnotB hmem
    simp only [inC4, inK0] at hk hc4; omega

/-- Helper: if `Z` contains `C₄`, `step Z S` gets `CoreB` whenever `S` has at most 1 outside shot
or misses some `c ∈ C₄ ∩ Z`. -/
private theorem coreB_of_surviving_C4 (w a : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (c : Fin (f1N w a a)) (hc : inC4 w a c) (hZc : Z c) (hcS : c ∉ S) :
    CoreB w a (step (F1 w a a) Z S) := by
  intro b hb
  refine ⟨c, hZc, hcS, ?_⟩
  rw [(F1 w a a).symm]
  exact B_adj_core w a hw b c hb (by simp only [inC4, inCore] at hc ⊢; omega)
    (by intro h; have := congrArg Fin.val h; simp only [inB, inC4] at hb hc; omega)

/-- Helper: if `S` misses `b0 ∈ B` and `Z b0`, then `B \ {b0}` and `C₄` are infected in `step Z S`. -/
private theorem b0_infects_core (w a : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (b0 : Fin (f1N w a a)) (hb0 : inB w a b0) (hZb0 : Z b0) (hb0S : b0 ∉ S) :
    (∀ b, inB w a b → b ≠ b0 → step (F1 w a a) Z S b) ∧
    (∀ c, inC4 w a c → step (F1 w a a) Z S c) := by
  refine ⟨fun b hb hne => ⟨b0, hZb0, hb0S, B_adj_core w a hw b0 b hb0 (by simp only [inB, inCore] at hb ⊢; omega) hne.symm⟩,
          fun c hc => ⟨b0, hZb0, hb0S, B_adj_core w a hw b0 c hb0 (by simp only [inC4, inCore] at hc ⊢; omega)
            (by intro h; have := congrArg Fin.val h; simp only [inB, inC4] at hb0 hc; omega)⟩⟩

/-- Helper: `adj` between consecutive vertices of `C₄` and path neighbors `a - 1`, `a + w + 2`. -/
private theorem f1_adj_vals (w a : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) :
    let vLm : Fin (f1N w a a) := ⟨a - 1, by unfold f1N; omega⟩
    let v0  : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
    let v1  : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
    let v2  : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
    let v3  : Fin (f1N w a a) := ⟨a + w + 1, by unfold f1N; omega⟩
    let vRp : Fin (f1N w a a) := ⟨a + w + 2, by unfold f1N; omega⟩
    (F1 w a a).adj vLm v0 = true ∧
    (F1 w a a).adj v0 v1 = true ∧
    (F1 w a a).adj v1 v2 = true ∧
    (F1 w a a).adj v2 v3 = true ∧
    (F1 w a a).adj v3 vRp = true := by
  dsimp only
  have e1 := pathToF1_adj_succ w a hw (a - 1) (by omega)
  have e2 := pathToF1_adj_succ w a hw a (by omega)
  have e3 := pathToF1_adj_succ w a hw (a + 1) (by omega)
  have e4 := pathToF1_adj_succ w a hw (a + 2) (by omega)
  have e5 := pathToF1_adj_succ w a hw (a + 3) (by omega)
  have pLm : pathToF1 w a hw (a - 1) (by omega) = ⟨a - 1, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p0 : pathToF1 w a hw a (by omega) = ⟨a, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p0' : pathToF1 w a hw (a - 1 + 1) (by omega) = ⟨a, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p1 : pathToF1 w a hw (a + 1) (by omega) = ⟨a + 1, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p2 : pathToF1 w a hw (a + 2) (by omega) = ⟨a + w, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p3 : pathToF1 w a hw (a + 3) (by omega) = ⟨a + w + 1, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p4 : pathToF1 w a hw (a + 4) (by omega) = ⟨a + w + 2, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  rw [pLm, p0'] at e1
  rw [p0, p1] at e2
  rw [p1, p2] at e3
  rw [p2, p3] at e4
  rw [p3, p4] at e5
  exact ⟨e1, e2, e3, e4, e5⟩

/-- **State2 → State0:** Every `(w - 1)`-shot from `State2` returns unconditionally to `State0`. -/
theorem state2_step (w a : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (hSt2 : State2 w a hw Z)
    (S : List (Fin (f1N w a a))) (hS : S.length ≤ w - 1) :
    State0 w a hw (step (F1 w a a) Z S) := by
  rcases hSt2 with ⟨hCore, ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23, hZ₁, hZ₂, hZ₃⟩, p, hP1⟩
  by_cases hBall : ∀ b, inB w a b → b ∈ S
  · rcases subset_B_le_one_outside w a hw S hS hBall with ⟨s0, hs0⟩
    have hCore' : CoreB w a (step (F1 w a a) Z S) := by
      by_cases h1 : u₁ ∈ S
      · have heq1 : u₁ = s0 := hs0 u₁ (by simp only [inB, inC4] at hu₁ ⊢; omega) h1
        have h2 : u₂ ∉ S := fun hm =>
          h12 (heq1.trans (hs0 u₂ (by simp only [inB, inC4] at hu₂ ⊢; omega) hm).symm)
        exact coreB_of_surviving_C4 w a hw Z S u₂ hu₂ hZ₂ h2
      · exact coreB_of_surviving_C4 w a hw Z S u₁ hu₁ hZ₁ h1
    exact ⟨hCore', 1 - p, hP1 S s0 hs0⟩
  · have hex : ∃ b0, inB w a b0 ∧ b0 ∉ S :=
      Classical.byContradiction fun h => hBall fun b hb =>
        Classical.byContradiction fun hns => h ⟨b, hb, hns⟩
    rcases hex with ⟨b0, hb0, hb0S⟩
    have hInf := b0_infects_core w a hw Z S b0 hb0 (hCore b0 hb0) hb0S
    have hCore' : CoreB w a (step (F1 w a a) Z S) := by
      by_cases hBrest : ∀ b, inB w a b → b ≠ b0 → b ∈ S
      · have hSurv := exists_not_mem_of_B_minus_one_and_threeC4 w a hw b0 hb0
          u₁ u₂ u₃ hu₁ hu₂ hu₃ h12 h13 h23 S hS hBrest
        rcases hSurv with h1 | h2 | h3
        · exact coreB_of_surviving_C4 w a hw Z S u₁ hu₁ hZ₁ h1
        · exact coreB_of_surviving_C4 w a hw Z S u₂ hu₂ hZ₂ h2
        · exact coreB_of_surviving_C4 w a hw Z S u₃ hu₃ hZ₃ h3
      · have hex2 : ∃ b1, inB w a b1 ∧ b1 ≠ b0 ∧ b1 ∉ S :=
          Classical.byContradiction fun h => hBrest fun b hb hne =>
            Classical.byContradiction fun hns => h ⟨b, hb, hne, hns⟩
        rcases hex2 with ⟨b1, hb1, hne, hb1S⟩
        intro b hb
        by_cases hbb0 : b = b0
        · subst hbb0
          exact ⟨b1, hCore b1 hb1, hb1S, B_adj_core w a hw b1 b hb1 (by simp only [inB, inCore] at hb ⊢; omega) hne⟩
        · exact hInf.1 b hb hbb0
    exact ⟨hCore', 0, lemma0_c4_pred2blk w a hw _ hInf.2⟩

/-- Direct `Pred2Blk` constructor from `ValidPairTrim` when `HasBlk` already holds on `Z`. -/
private theorem pred2Blk_of_validPairTrim_direct (w a p : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (U1 V1 U2 V2 : Nat)
    (hB1 : HasBlk w a hw Z U1 V1) (hB2 : HasBlk w a hw Z U2 V2)
    (hU1p : U1 % 2 = p) (hV1p : V1 % 2 = p) (hU2p : U2 % 2 = p)
    (hK : (U1 = 2 * a + 5 ∨ V1 = 2 * a + 4 ∨ U2 = 2 * a + 5 ∨ V2 = 2 * a + 4 ∨
           (U1 ≤ 2 * a + 5 ∧ 2 * a + 7 ≤ V1 ∧ (2 * a + 5) % 2 = p)) → kcnt2 w a Z)
    (hU2gt : 2 * a + 5 < U2)
    (hVT : ValidPairTrim a p U1 V1 U2 V2) :
    Pred2Blk w a hw Z p := by
  rcases hVT with ⟨h1, h2, h3, ⟨hM, hVA⟩ | ⟨hSep, hBcase⟩⟩
  · refine Or.inl ⟨U1, max V1 V2, hVA, ?_, ?_⟩
    · by_cases hle : V1 ≤ V2
      · rw [Nat.max_eq_right hle]
        exact hasBlk_merge w a hw Z U1 V1 U2 V2 (by omega) (by omega) hM hB1 hB2
      · rw [Nat.max_eq_left (by omega)]; exact hB1
    · intro hEnd; apply hK
      rcases hEnd with hU | hMax
      · exact Or.inl hU
      · by_cases hle : V1 ≤ V2
        · rw [Nat.max_eq_right hle] at hMax; exact Or.inr (Or.inr (Or.inr (Or.inl hMax)))
        · rw [Nat.max_eq_left (by omega)] at hMax; exact Or.inr (Or.inl hMax)
  · rcases hBcase with hVB | ⟨l1, hU1l1, _, hVB⟩ | ⟨r2, _, hr2V2, hVB⟩
    · refine Or.inr ⟨U1, V1, U2, V2, hVB, hB1, hB2, fun hEnd => hK ?_⟩
      rcases hEnd with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have hMod : l1 % 2 = U1 % 2 := by have := hVB.2.1; omega
      refine Or.inr ⟨l1, V1, U2, V2, hVB, hasBlk_sub w a hw Z U1 V1 l1 V1 hU1l1 (Nat.le_refl _) hMod hB1, hB2, fun hEnd => hK ?_⟩
      rcases hEnd with h | h | h | h
      · right; right; right; right
        have hS1 := hVB.2.2.2.2.2.2.2.2.2.1
        have hlt : l1 < V1 := Classical.byContradiction fun hc => by
          have heq : V1 = l1 := by have := hVB.2.2.2.2.2.1; omega
          have := hS1 heq; omega
        exact ⟨by omega, by omega, by have := hVB.2.1; omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · refine Or.inr ⟨U1, V1, U2, r2, hVB, hB1, hasBlk_sub w a hw Z U2 V2 U2 r2 (Nat.le_refl _) hr2V2 rfl hB2, fun hEnd => hK ?_⟩
      rcases hEnd with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso; have := hVB.2.2.2.2.2.2.2.1; omega

/-- Helper: unkilled condition for a parity-`q` block `[U, V]` under 2 outside shots `s1, s2`
whose indices on parity `q` are strictly outside `[U, V]` and neither lies in `K⁰`. -/
private theorem hUnk_of_two_nonK0 (w a q : Nat) (hw : 3 ≤ w) (hq : q < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (s1 s2 : Fin (f1N w a a))
    (hS : ∀ v, ¬ inB w a v → v ∈ S → v = s1 ∨ v = s2)
    (hK1 : ¬ inK0 w a s1) (hK2 : ¬ inK0 w a s2)
    (U V : Nat) (hVN : V ≤ 4 * a + 9)
    (hBlk : HasBlk w a hw Z U V)
    (hUp : U % 2 = q)
    (hNot1 : ∀ i, U ≤ i → i ≤ V → i % 2 = q → vToIdx w a q s1 ≠ some i)
    (hNot2 : ∀ i, U ≤ i → i ≤ V → i % 2 = q → vToIdx w a q s2 ≠ some i) :
    ∀ i, U ≤ i → i ≤ V → i % 2 = q →
      (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S) ∧
      (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k, inK0 w a k ∧ Z k ∧ k ∉ S) ∧
      (∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S) := by
  intro i hi1 hi2 hip
  have hMap1 := vToIdx_pathToF1 w a q hw hq i (by omega) hip s1
  have hMap2 := vToIdx_pathToF1 w a q hw hq i (by omega) hip s2
  refine ⟨?_, ?_, ?_⟩
  · intro h1 hmem
    have hnotB : ¬ inB w a (pathToF1 w a hw i h1) := by
      simp only [inB, pathToF1_val]; split <;> omega
    rcases hS _ hnotB hmem with heq | heq
    · exact hNot1 i hi1 hi2 hip (hMap1.1 h1 heq)
    · exact hNot2 i hi1 hi2 hip (hMap2.1 h1 heq)
  · intro hlo hhi
    have hAi := hBlk i hi1 hi2 (by omega)
    have h1 : ¬ i ≤ 2 * a + 3 := by omega
    simp only [inA, h1, hhi, ↓reduceDIte] at hAi
    rcases hAi with ⟨k, hk, hZk⟩
    refine ⟨k, hk, hZk, fun hmem => ?_⟩
    have hnotB : ¬ inB w a k := by simp only [inB, inK0] at hk ⊢; omega
    rcases hS k hnotB hmem with rfl | rfl
    · exact hK1 hk
    · exact hK2 hk
  · intro h3 hmem
    have hnotB : ¬ inB w a (pathToF1 w a hw (4 * a + 9 - i) (by omega)) := by
      simp only [inB, pathToF1_val]; split <;> omega
    rcases hS _ hnotB hmem with heq | heq
    · exact hNot1 i hi1 hi2 hip (hMap1.2.2 h3 heq)
    · exact hNot2 i hi1 hi2 hip (hMap2.2.2 h3 heq)

/-- Helper: unkilled condition for a parity-`p` block `[U, V]` under 1 outside shot `s0`
whose `effKill = some x` with `x < U` or `V < x` and `x < 2a + 4`. -/
private theorem hUnk_of_one_effKill (w a p : Nat) (hw : 3 ≤ w) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (s0 : Fin (f1N w a a))
    (hS : ∀ v, ¬ inB w a v → v ∈ S → v = s0)
    (x : Nat) (hx_lt : x < 2 * a + 4) (heff : effKill w a p Z s0 = some x)
    (U V : Nat) (hVN : V ≤ 4 * a + 9) (hUp : U % 2 = p)
    (hBlk : HasBlk w a hw Z U V)
    (hOut : x < U ∨ V < x) :
    ∀ i, U ≤ i → i ≤ V → i % 2 = p →
      (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S) ∧
      (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k, inK0 w a k ∧ Z k ∧ k ∉ S) ∧
      (∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S) := by
  have hNotK0 : ¬ inK0 w a s0 := by
    intro hk
    simp only [effKill] at heff
    by_cases hk2 : inK0 w a s0 ∧ kcnt2 w a Z
    · simp only [hk2] at heff; cases heff
    · simp only [hk2, ↓reduceIte] at heff
      simp only [vToIdx, inK0] at hk heff
      have h1 : ¬ s0.val ≤ a + 1 := by omega
      have h2 : ¬ s0.val ≤ a + w - 1 := by omega
      have h3 : ¬ s0.val ≤ 2 * a + w + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte] at heff
      injection heff with heq
      split at heq <;> omega
  have hvEq : vToIdx w a p s0 = some x := by
    simp only [effKill] at heff
    have hnk : ¬ (inK0 w a s0 ∧ kcnt2 w a Z) := fun h => hNotK0 h.1
    simp only [hnk, ↓reduceIte] at heff
    exact heff
  exact hUnk_of_two_nonK0 w a p hw hp Z S s0 s0
    (fun v hv hm => Or.inl (hS v hv hm)) hNotK0 hNotK0 U V hVN hBlk hUp
    (fun i hi1 hi2 _ h => by rw [hvEq] at h; injection h with h'; omega)
    (fun i hi1 hi2 _ h => by rw [hvEq] at h; injection h with h'; omega)

/-- Factored `Pred1Step` sub-builders from opaque `Z₂`, `Ll`, `t0q` to keep `whnf` fast. -/
private theorem pred1Step_from_LRM_fill (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (Z₂ : Fin (f1N w a a) → Prop) (R1 mL mR t0q Ll : Nat)
    (ht0q_lo : a ≤ t0q) (ht0q_hi : t0q ≤ a + 1) (ht0q_mod : t0q % 2 = 1 - p)
    (hLl_le : Ll ≤ t0q - 1) (hLlp : Ll % 2 = p)
    (hR1p : R1 % 2 = p) (hR1lo : t0q + 3 ≤ R1) (hR1hi : R1 < t0q + 2 * a + 5)
    (hmLp : mL % 2 = p) (hmL_lo : 2 * a + 5 < mL) (hmR_N : mR ≤ 4 * a + 9)
    (hmL_le : mL ≤ mR)
    (hZ2_L : HasBlk w a hw Z₂ Ll (t0q - 1))
    (hZ2_R : HasBlk w a hw Z₂ (t0q + 3) (R1 + 2))
    (hZ2_M : HasBlk w a hw Z₂ mL mR)
    (hStRK1 : (t0q + 4 ≤ 2 * a + 3 ∧ 2 * a + 3 ≤ R1 + 1 ∧ (2 * a + 3) % 2 = 1 - p) → kcnt2 w a Z₂)
    (hStRK2 : (t0q + 4 ≤ 2 * a + 6 ∧ 2 * a + 6 ≤ R1 + 1 ∧ (2 * a + 6) % 2 = 1 - p) → kcnt2 w a Z₂)
    (hVT : ValidPairTrim a p Ll (R1 + 2) mL mR) :
    Pred2Blk w a hw (fun v => Z₂ v ∨ v = pathToF1 w a hw (t0q + 1) (by omega)) p := by
  let Zf : Fin (f1N w a a) → Prop := fun v => Z₂ v ∨ v = pathToF1 w a hw (t0q + 1) (by omega)
  have hMono : ∀ i, i ≤ 4 * a + 9 → inA w a hw Z₂ i → inA w a hw Zf i := by
    intro i hi hAi; simp only [inA] at hAi ⊢
    by_cases c1 : i ≤ 2 * a + 3
    · simp only [c1, ↓reduceDIte] at hAi ⊢; exact Or.inl hAi
    · by_cases c2 : i ≤ 2 * a + 5
      · simp only [c1, c2, ↓reduceDIte] at hAi ⊢
        rcases hAi with ⟨k, hk, hZk⟩; exact ⟨k, hk, Or.inl hZk⟩
      · simp only [c1, c2, hi, ↓reduceDIte] at hAi ⊢; exact Or.inl hAi
  have hZf_LR : HasBlk w a hw Zf Ll (R1 + 2) := by
    intro i hi1 hi2 hip
    by_cases hle : i ≤ t0q - 1
    · exact hMono i (by clear hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hVT; omega) (hZ2_L i hi1 hle hip)
    · by_cases heq : i = t0q + 1
      · subst heq
        have h1 : t0q + 1 ≤ 2 * a + 3 := by clear hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hVT; omega
        simp only [inA, h1, ↓reduceDIte]; exact Or.inr rfl
      · exact hMono i (by clear hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hVT; omega)
          (hZ2_R i (by clear hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hVT; omega) hi2
            (by clear hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hVT; omega))
  have hZf_M : HasBlk w a hw Zf mL mR :=
    fun i hi1 hi2 hip => hMono i (by clear hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hVT; omega) (hZ2_M i hi1 hi2 hip)
  have hZf_K : kcnt2 w a Z₂ → kcnt2 w a Zf := by
    rintro ⟨k1, k2, hk1, hk2, hne, hz1, hz2⟩
    exact ⟨k1, k2, hk1, hk2, hne, Or.inl hz1, Or.inl hz2⟩
  exact pred2Blk_of_validPairTrim_direct w a p hw Zf Ll (R1 + 2) mL mR
    hZf_LR hZf_M hLlp (by clear hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hVT hZf_LR hZf_M hMono; omega) hmLp
    (fun hEnd => hZf_K (by
      clear hZ2_L hZ2_R hZ2_M hVT hZf_LR hZf_M hMono hZf_K
      rcases hEnd with h | h | h | h | ⟨_, h27, hmod⟩
      · exfalso; omega
      · exact hStRK1 ⟨by omega, by omega, by omega⟩
      · exfalso; omega
      · exfalso; omega
      · exact hStRK2 ⟨by omega, by omega, by omega⟩))
    hmL_lo hVT

private theorem pred1Step_from_LRM_killL (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (Z₂ : Fin (f1N w a a) → Prop) (R1 mL mR t0q : Nat)
    (ht0q_lo : a ≤ t0q) (ht0q_hi : t0q ≤ a + 1) (ht0q_mod : t0q % 2 = 1 - p)
    (hR1p : R1 % 2 = p) (hR1lo : t0q + 3 ≤ R1) (hR1hi : R1 < t0q + 2 * a + 5)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p) (hmL_lo : 2 * a + 5 < mL) (hmR_N : mR ≤ 4 * a + 9)
    (hmL_le : mL ≤ mR)
    (hZ2_R : HasBlk w a hw Z₂ (t0q + 3) (R1 + 2))
    (hZ2_M : HasBlk w a hw Z₂ mL mR)
    (hVT_raw : ValidPairTrim a (1 - p) (t0q + 2) (R1 + 3) (mL - 1) (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1)) :
    ∀ S s0, (∀ v, ¬ inB w a v → v ∈ S → v = s0) →
      effKill w a p Z₂ s0 = some (t0q + 1 - 2) → Pred2Blk w a hw (step (F1 w a a) Z₂ S) (1 - p) := by
  intro S s0 hS heff
  have heq : t0q + 1 - 2 = t0q - 1 := by clear hZ2_R hZ2_M hVT_raw hS heff; omega
  rw [heq] at heff
  have hUnkR2 := hUnk_of_one_effKill w a p hw hp Z₂ S s0 hS (t0q - 1) (by clear hZ2_R hZ2_M hVT_raw hS heff; omega) heff
    (t0q + 3) (R1 + 2) (by clear hZ2_R hZ2_M hVT_raw hS heff; omega) (by clear hZ2_R hZ2_M hVT_raw hS heff; omega)
    hZ2_R (Or.inl (by clear hZ2_R hZ2_M hVT_raw hS heff; omega))
  have hUnkM2 := hUnk_of_one_effKill w a p hw hp Z₂ S s0 hS (t0q - 1) (by clear hZ2_R hZ2_M hVT_raw hS heff hUnkR2; omega) heff
    mL mR hmR_N hmLp hZ2_M (Or.inl (by clear hZ2_R hZ2_M hVT_raw hS heff hUnkR2; omega))
  have hVT2 : ValidPairTrim a (1 - p)
      (if t0q + 3 = 0 then 1 else t0q + 3 - 1)
      (if R1 + 2 = 4 * a + 9 then 4 * a + 8 else R1 + 2 + 1)
      (if mL = 0 then 1 else mL - 1)
      (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) := by
    have h1 : ¬ t0q + 3 = 0 := by clear hZ2_R hZ2_M hVT_raw hS heff hUnkR2 hUnkM2; omega
    have h2 : ¬ R1 + 2 = 4 * a + 9 := by clear hZ2_R hZ2_M hVT_raw hS heff hUnkR2 hUnkM2; omega
    have h3 : ¬ mL = 0 := by clear hZ2_R hZ2_M hVT_raw hS heff hUnkR2 hUnkM2; omega
    have h4 : t0q + 3 - 1 = t0q + 2 := by clear hZ2_R hZ2_M hVT_raw hS heff hUnkR2 hUnkM2; omega
    have h5 : R1 + 2 + 1 = R1 + 3 := by clear hZ2_R hZ2_M hVT_raw hS heff hUnkR2 hUnkM2; omega
    simp only [h1, h2, h3, ↓reduceIte, h4, h5]
    exact hVT_raw
  exact pred2Blk_of_clean_pair w a p hw hp Z₂ S (t0q + 3) (R1 + 2) mL mR
    (by clear hZ2_R hZ2_M hVT_raw hVT2 hS heff hUnkR2 hUnkM2; omega)
    (by clear hZ2_R hZ2_M hVT_raw hVT2 hS heff hUnkR2 hUnkM2; omega)
    (by clear hZ2_R hZ2_M hVT_raw hVT2 hS heff hUnkR2 hUnkM2; omega)
    (by clear hZ2_R hZ2_M hVT_raw hVT2 hS heff hUnkR2 hUnkM2; omega)
    hmLp hmRp hmL_le hmR_N hZ2_R hZ2_M hUnkR2 hUnkM2 hVT2

private theorem pred1Step_from_LRM_killR (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (Z₂ : Fin (f1N w a a) → Prop) (mL mR t0q Ll : Nat)
    (ht0q_lo : a ≤ t0q) (ht0q_hi : t0q ≤ a + 1) (ht0q_mod : t0q % 2 = 1 - p)
    (hLl_le : Ll ≤ t0q - 1) (hLlp : Ll % 2 = p)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p) (hmL_lo : 2 * a + 5 < mL) (hmR_N : mR ≤ 4 * a + 9)
    (hmL_le : mL ≤ mR)
    (hZ2_L : HasBlk w a hw Z₂ Ll (t0q - 1))
    (hZ2_M : HasBlk w a hw Z₂ mL mR)
    (hVT_raw : ValidPairTrim a (1 - p) (if Ll = 0 then 1 else Ll - 1) t0q (mL - 1)
      (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1)) :
    ∀ S s0, (∀ v, ¬ inB w a v → v ∈ S → v = s0) →
      effKill w a p Z₂ s0 = some (t0q + 1 + 2) → Pred2Blk w a hw (step (F1 w a a) Z₂ S) (1 - p) := by
  intro S s0 hS heff
  have heq : t0q + 1 + 2 = t0q + 3 := by clear hZ2_L hZ2_M hVT_raw hS heff; omega
  rw [heq] at heff
  have hUnkL2 := hUnk_of_one_effKill w a p hw hp Z₂ S s0 hS (t0q + 3) (by clear hZ2_L hZ2_M hVT_raw hS heff; omega) heff
    Ll (t0q - 1) (by clear hZ2_L hZ2_M hVT_raw hS heff; omega) hLlp hZ2_L (Or.inr (by clear hZ2_L hZ2_M hVT_raw hS heff; omega))
  have hUnkM2 := hUnk_of_one_effKill w a p hw hp Z₂ S s0 hS (t0q + 3) (by clear hZ2_L hZ2_M hVT_raw hS heff hUnkL2; omega) heff
    mL mR hmR_N hmLp hZ2_M (Or.inl (by clear hZ2_L hZ2_M hVT_raw hS heff hUnkL2; omega))
  have hVT3 : ValidPairTrim a (1 - p)
      (if Ll = 0 then 1 else Ll - 1)
      (if t0q - 1 = 4 * a + 9 then 4 * a + 8 else t0q - 1 + 1)
      (if mL = 0 then 1 else mL - 1)
      (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) := by
    have h2 : ¬ t0q - 1 = 4 * a + 9 := by clear hZ2_L hZ2_M hVT_raw hS heff hUnkL2 hUnkM2; omega
    have h3 : ¬ mL = 0 := by clear hZ2_L hZ2_M hVT_raw hS heff hUnkL2 hUnkM2; omega
    have h4 : t0q - 1 + 1 = t0q := by clear hZ2_L hZ2_M hVT_raw hS heff hUnkL2 hUnkM2; omega
    simp only [h2, h3, ↓reduceIte, h4]
    exact hVT_raw
  exact pred2Blk_of_clean_pair w a p hw hp Z₂ S Ll (t0q - 1) mL mR
    hLlp (by clear hZ2_L hZ2_M hVT_raw hVT3 hS heff hUnkL2 hUnkM2; omega)
    hLl_le (by clear hZ2_L hZ2_M hVT_raw hVT3 hS heff hUnkL2 hUnkM2; omega)
    hmLp hmRp hmL_le hmR_N hZ2_L hZ2_M hUnkL2 hUnkM2 hVT3

private theorem l3_arith_t0q_with_Ll (a p A1 R1 mL mR t0q Ll : Nat)
    (hp : p < 2)
    (hLl : Ll = if A1 = 0 then 1 else A1 - 1)
    (ht0q_lo : a ≤ t0q) (ht0q_hi : t0q ≤ a + 1) (ht0q_mod : t0q % 2 = 1 - p)
    (hA1p : A1 % 2 = 1 - p) (hR1p : R1 % 2 = p)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p) (hmL_pos : 1 ≤ mL) (hmR_N : mR ≤ 4 * a + 9)
    (hA1_lt : A1 < t0q) (hR1lo : t0q + 3 ≤ R1) (hR1hi : R1 < t0q + 2 * a + 5)
    (hmL_le : mL ≤ t0q + 2 * a + 5) (hmR_ge : t0q + 2 * a + 9 ≤ mR) :
    ValidPairTrim a p Ll (R1 + 2) mL mR ∧
    ValidPairTrim a (1 - p) (t0q + 2) (R1 + 3) (mL - 1) (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) ∧
    ValidPairTrim a (1 - p) (if Ll = 0 then 1 else Ll - 1) t0q (mL - 1) (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) := by
  have hLlp : Ll % 2 = p := by
    clear hR1p hmLp hmRp ht0q_mod
    by_cases h0 : A1 = 0 <;> simp only [h0, ↓reduceIte] at hLl <;> omega
  have hLl_le : Ll ≤ A1 + 1 := by
    clear hA1p hR1p hmLp hmRp ht0q_mod hLlp
    by_cases h0 : A1 = 0 <;> simp only [h0, ↓reduceIte] at hLl <;> omega
  have hLl_lo : A1 ≤ Ll + 1 := by
    clear hA1p hR1p hmLp hmRp ht0q_mod hLlp
    by_cases h0 : A1 = 0 <;> simp only [h0, ↓reduceIte] at hLl <;> omega
  have hLl_sub : 0 < A1 → Ll + 1 = A1 := by
    intro h
    have h0 : A1 ≠ 0 := Nat.ne_of_gt h
    simp only [h0, ↓reduceIte] at hLl
    rw [hLl]; exact Nat.sub_add_cancel h
  have hLl_z : A1 = 0 → Ll = 1 := by
    intro h0; simp only [h0, ↓reduceIte] at hLl; exact hLl
  have hnmRp : (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) % 2 = 1 - p := by
    clear hLl hA1p hR1p hmLp ht0q_mod hLlp
    by_cases h : mR = 4 * a + 9 <;> simp only [h, ↓reduceIte] <;> omega
  have hnmR_hi : (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) ≤ 4 * a + 9 := by
    clear hLl hA1p hR1p hmLp hmRp ht0q_mod hLlp hnmRp
    by_cases h : mR = 4 * a + 9 <;> simp only [h, ↓reduceIte] <;> omega
  have hnmR_lo : t0q + 2 * a + 10 ≤ (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) ∨
      (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1) = 4 * a + 8 := by
    by_cases h : mR = 4 * a + 9
    · right; simp only [h, ↓reduceIte]
    · left; simp only [h, ↓reduceIte]; clear hLl hA1p hR1p hmLp hmRp ht0q_mod hLlp hnmRp hnmR_hi; omega
  have hnLlp : (if Ll = 0 then 1 else Ll - 1) % 2 = 1 - p := by
    clear hLl hA1p hR1p hmLp hmRp ht0q_mod hnmRp hnmR_hi hnmR_lo
    by_cases h : Ll = 0 <;> simp only [h, ↓reduceIte] <;> omega
  have hnLl_le : (if Ll = 0 then 1 else Ll - 1) ≤ Ll + 1 := by
    clear hLl hA1p hR1p hmLp hmRp ht0q_mod hLlp hnmRp hnmR_hi hnmR_lo hnLlp
    by_cases h : Ll = 0 <;> simp only [h, ↓reduceIte] <;> omega
  have hnLl_lo : Ll ≤ (if Ll = 0 then 1 else Ll - 1) + 1 := by
    clear hLl hA1p hR1p hmLp hmRp ht0q_mod hLlp hnmRp hnmR_hi hnmR_lo hnLlp
    by_cases h : Ll = 0 <;> simp only [h, ↓reduceIte] <;> omega
  have hnLl_sub : 0 < Ll → (if Ll = 0 then 1 else Ll - 1) + 1 = Ll := by
    intro h
    have h0 : Ll ≠ 0 := Nat.ne_of_gt h
    simp only [h0, ↓reduceIte]
    exact Nat.sub_add_cancel h
  have hnLl_z : Ll = 0 → (if Ll = 0 then 1 else Ll - 1) = 1 := by
    intro h0; simp only [h0, ↓reduceIte]
  exact l3_arith_t0q_core a p A1 R1 mL mR t0q Ll
    (if mR = 4 * a + 9 then 4 * a + 8 else mR + 1)
    (if Ll = 0 then 1 else Ll - 1)
    hp hA1p hR1p hmLp hmRp hmL_pos hmR_N ht0q_lo ht0q_hi ht0q_mod hA1_lt hR1lo hR1hi hmL_le hmR_ge
    hLlp hLl_le hLl_lo hLl_sub hLl_z hnmRp hnmR_hi hnmR_lo hnLlp hnLl_le hnLl_lo hnLl_sub hnLl_z

private theorem pred1Step_from_LRM (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (Z₂ : Fin (f1N w a a) → Prop)
    (A1 R1 mL mR t0q Ll : Nat)
    (hLl : Ll = if A1 = 0 then 1 else A1 - 1)
    (ht0q : t0q = if p = a % 2 then a + 1 else a)
    (hA1p : A1 % 2 = 1 - p) (hR1p : R1 % 2 = p)
    (hmLp : mL % 2 = p) (hmRp : mR % 2 = p) (hmL_lo : 2 * a + 5 < mL) (hmR_N : mR ≤ 4 * a + 9)
    (hA1_lt : A1 < t0q) (hR1lo : t0q + 3 ≤ R1) (hR1hi : R1 < t0q + 2 * a + 5)
    (hmL_le : mL ≤ t0q + 2 * a + 5) (hmR_ge : t0q + 2 * a + 9 ≤ mR)
    (hZ2_L : HasBlk w a hw Z₂ Ll (t0q - 1))
    (hZ2_R : HasBlk w a hw Z₂ (t0q + 3) (R1 + 2))
    (hZ2_M : HasBlk w a hw Z₂ mL mR)
    (hStRK1 : (t0q + 4 ≤ 2 * a + 3 ∧ 2 * a + 3 ≤ R1 + 1 ∧ (2 * a + 3) % 2 = 1 - p) → kcnt2 w a Z₂)
    (hStRK2 : (t0q + 4 ≤ 2 * a + 6 ∧ 2 * a + 6 ≤ R1 + 1 ∧ (2 * a + 6) % 2 = 1 - p) → kcnt2 w a Z₂) :
    Pred1Step w a hw Z₂ p := by
  have ht0q_lo : a ≤ t0q := by
    by_cases hpa : p = a % 2 <;> simp only [hpa, ↓reduceIte] at ht0q <;>
      exact (by clear hLl hA1p hR1p hmLp hmRp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2; omega)
  have ht0q_hi : t0q ≤ a + 1 := by
    by_cases hpa : p = a % 2 <;> simp only [hpa, ↓reduceIte] at ht0q <;>
      exact (by clear hLl hA1p hR1p hmLp hmRp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2; omega)
  have ht0q_mod : t0q % 2 = 1 - p := by
    by_cases hpa : p = a % 2 <;> simp only [hpa, ↓reduceIte] at ht0q <;>
      exact (by clear hLl hA1p hR1p hmLp hmRp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2; omega)
  have hLl_le : Ll ≤ t0q - 1 := by
    by_cases h0 : A1 = 0 <;> simp only [h0, ↓reduceIte] at hLl <;>
      exact (by clear ht0q hR1p hmLp hmRp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2; omega)
  have hLlp : Ll % 2 = p := by
    by_cases h0 : A1 = 0 <;> simp only [h0, ↓reduceIte] at hLl <;>
      exact (by clear ht0q hR1p hmLp hmRp ht0q_mod hZ2_L hZ2_R hZ2_M hStRK1 hStRK2; omega)
  have hmL_mR : mL ≤ mR := by
    clear hLl ht0q hA1p hR1p hmLp hmRp ht0q_mod hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2; omega
  have hmL_pos : 1 ≤ mL := by
    clear hLl ht0q hA1p hR1p hmLp hmRp ht0q_mod hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2; omega
  have hArith := l3_arith_t0q_with_Ll a p A1 R1 mL mR t0q Ll hp hLl
    ht0q_lo ht0q_hi ht0q_mod hA1p hR1p hmLp hmRp hmL_pos hmR_N
    hA1_lt hR1lo hR1hi hmL_le hmR_ge
  clear hLl ht0q hmL_pos
  rcases hArith with ⟨hA_fill, hA_killL, hA_killR⟩
  have hh_lo : 2 ≤ t0q + 1 := by
    clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill hA_killL hA_killR; omega
  have hh_hi : t0q + 1 ≤ 2 * a + 2 := by
    clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill hA_killL hA_killR; omega
  have hhp : (t0q + 1) % 2 = p := by
    clear hA1p hR1p hmLp hmRp hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill hA_killL hA_killR; omega
  have hL_pt : inA w a hw Z₂ (t0q + 1 - 2) := by
    have heq : t0q + 1 - 2 = t0q - 1 := by
      clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill hA_killL hA_killR; omega
    have hmod : (t0q - 1) % 2 = p := by
      clear hA1p hR1p hmLp hmRp hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill hA_killL hA_killR; omega
    rw [heq]; exact hZ2_L (t0q - 1) hLl_le (Nat.le_refl _) (hmod.trans hLlp.symm)
  have hR_pt : inA w a hw Z₂ (t0q + 1 + 2) := by
    have heq : t0q + 1 + 2 = t0q + 3 := by
      clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill hA_killL hA_killR; omega
    have hle : t0q + 3 ≤ R1 + 2 := by
      clear hA1p hR1p hmLp hmRp ht0q_mod hLlp hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill hA_killL hA_killR; omega
    rw [heq]; exact hZ2_R (t0q + 3) (Nat.le_refl _) hle rfl
  have hFill := pred1Step_from_LRM_fill w a p hw ha hp Z₂ R1 mL mR t0q Ll ht0q_lo ht0q_hi ht0q_mod hLl_le hLlp
    hR1p hR1lo hR1hi hmLp hmL_lo hmR_N hmL_mR hZ2_L hZ2_R hZ2_M hStRK1 hStRK2 hA_fill
  have hKillL := pred1Step_from_LRM_killL w a p hw ha hp Z₂ R1 mL mR t0q ht0q_lo ht0q_hi ht0q_mod
    hR1p hR1lo hR1hi hmLp hmRp hmL_lo hmR_N hmL_mR hZ2_R hZ2_M hA_killL
  have hKillR := pred1Step_from_LRM_killR w a p hw ha hp Z₂ mL mR t0q Ll ht0q_lo ht0q_hi ht0q_mod hLl_le hLlp
    hmLp hmRp hmL_lo hmR_N hmL_mR hZ2_L hZ2_M hA_killR
  exact pred1Step_of_hole1 w a p hw ha hp Z₂ (t0q + 1) hh_lo hh_hi hhp hL_pt hR_pt hFill hKillL hKillR

/-- **State1 → State0 ∨ State2:** Every `(w - 1)`-shot from `State1` lands in `State0` or `State2`. -/
private theorem state1_step_eq (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2) (hpa : p = a % 2)
    (Z₁ : Fin (f1N w a a) → Prop) (S₁ : List (Fin (f1N w a a)))
    (s1 s2 : Fin (f1N w a a))
    (hs12 : ∀ v, ¬ inB w a v → v ∈ S₁ → v = s1 ∨ v = s2)
    (hCore' : CoreB w a (step (F1 w a a) Z₁ S₁))
    (hC4₁ : ∀ c, inC4 w a c → Z₁ c)
    (hMissC4 : ∃ c, inC4 w a c ∧ ¬ step (F1 w a a) Z₁ S₁ c)
    (hv1_or_v2 : (⟨a + 1, by unfold f1N; omega⟩ : Fin (f1N w a a)) ∈ S₁ ∨
                 (⟨a + w, by unfold f1N; omega⟩ : Fin (f1N w a a)) ∈ S₁)
    (hMissPred : ∀ s_miss : Fin (f1N w a a),
      ((p = a % 2 ∧ s_miss.val = a + w) ∨ (p ≠ a % 2 ∧ s_miss.val = a + 1)) →
      Pred2Blk w a hw (fun v => Z₁ v ∧ v ≠ s_miss) (1 - p))
    (A1 R1 : Nat)
    (hA1p : A1 % 2 = 1 - p) (hR1p : R1 % 2 = p)
    (hA1_lt : A1 < a + 1) (hR1lo' : a + 4 ≤ R1) (hR1hi' : R1 < 3 * a + 6)
    (hBlk1 : HasBlk w a hw Z₁ A1 (R1 + 1))
    (hBlkT1' : HasBlk w a hw Z₁ (3 * a + 7) (3 * a + 9)) :
    State0 w a hw (step (F1 w a a) Z₁ S₁) ∨ State2 w a hw (step (F1 w a a) Z₁ S₁) := by
  let q := 1 - p
  have hq : q < 2 := by dsimp [q]; omega
  have hAdj := f1_adj_vals w a hw ha
  let vLm : Fin (f1N w a a) := ⟨a - 1, by unfold f1N; omega⟩
  let v0  : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
  let v1  : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
  let v2  : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
  let v3  : Fin (f1N w a a) := ⟨a + w + 1, by unfold f1N; omega⟩
  let vRp : Fin (f1N w a a) := ⟨a + w + 2, by unfold f1N; omega⟩
  have hv0C : inC4 w a v0 := Or.inl rfl
  have hv1C : inC4 w a v1 := Or.inr (Or.inl rfl)
  have hv2C : inC4 w a v2 := Or.inr (Or.inr (Or.inl rfl))
  have hv3C : inC4 w a v3 := Or.inr (Or.inr (Or.inr rfl))
  have hv0_of_v1 : v1 ∉ S₁ → step (F1 w a a) Z₁ S₁ v0 := fun h =>
    ⟨v1, hC4₁ v1 hv1C, h, (F1 w a a).symm v1 v0 ▸ hAdj.2.1⟩
  have hv1_of_v0 : v0 ∉ S₁ → step (F1 w a a) Z₁ S₁ v1 := fun h =>
    ⟨v0, hC4₁ v0 hv0C, h, hAdj.2.1⟩
  have hv1_of_v2 : v2 ∉ S₁ → step (F1 w a a) Z₁ S₁ v1 := fun h =>
    ⟨v2, hC4₁ v2 hv2C, h, (F1 w a a).symm v2 v1 ▸ hAdj.2.2.1⟩
  have hv2_of_v1 : v1 ∉ S₁ → step (F1 w a a) Z₁ S₁ v2 := fun h =>
    ⟨v1, hC4₁ v1 hv1C, h, hAdj.2.2.1⟩
  have hv2_of_v3 : v3 ∉ S₁ → step (F1 w a a) Z₁ S₁ v2 := fun h =>
    ⟨v3, hC4₁ v3 hv3C, h, (F1 w a a).symm v3 v2 ▸ hAdj.2.2.2.1⟩
  have hv3_of_v2 : v2 ∉ S₁ → step (F1 w a a) Z₁ S₁ v3 := fun h =>
    ⟨v2, hC4₁ v2 hv2C, h, hAdj.2.2.2.1⟩
  by_cases hv2S : v2 ∈ S₁
  · -- `v2` misses `W₁` -> `lemma2_pred2blk_step2_one_miss` -> State0!
    left
    have hNotB2 : ¬ inB w a v2 := by simp only [inB, v2]; omega
    have hNotK2 : ¬ inK0 w a v2 := by simp only [inK0, v2]; omega
    have hPM := hMissPred v2 (Or.inl ⟨hpa, rfl⟩)
    rcases hs12 v2 hNotB2 hv2S with hEq | hEq
    · exact ⟨hCore', 1 - q, lemma2_pred2blk_step2_one_miss w a q hw Z₁ S₁ s2 v2
        (fun v hv hm => by rcases hs12 v hv hm with rfl | rfl; exact Or.inr hEq.symm; exact Or.inl rfl) hNotK2 hPM⟩
    · exact ⟨hCore', 1 - q, lemma2_pred2blk_step2_one_miss w a q hw Z₁ S₁ s1 v2
        (fun v hv hm => by rcases hs12 v hv hm with rfl | rfl; exact Or.inl rfl; exact Or.inr hEq.symm) hNotK2 hPM⟩
  · -- `v2 ∉ S₁`, so `v1 ∈ S₁`! Also `v1, v3 ∈ step Z₁ S₁`. Missing C₄ vertex is `v0` or `v2`!
    have hv1S : v1 ∈ S₁ := by rcases hv1_or_v2 with h | h; exact h; exact False.elim (hv2S h)
    -- hA1_lt passed as argument
    have hA1_le_am1 : A1 ≤ a - 1 := by omega
    have hZ1_vLm : Z₁ vLm := by
      have hAi := hBlk1 (a - 1) hA1_le_am1 (by omega) (by omega)
      have h1 : a - 1 ≤ 2 * a + 3 := by omega
      simp only [inA, h1, ↓reduceDIte] at hAi
      have heq : pathToF1 w a hw (a - 1) h1 = vLm := by
        apply Fin.ext; simp only [pathToF1_val, vLm]; split <;> omega
      rwa [heq] at hAi
    have hv0_of_vLm : vLm ∉ S₁ → step (F1 w a a) Z₁ S₁ v0 := fun h =>
      ⟨vLm, hZ1_vLm, h, hAdj.1⟩
    rcases hMissC4 with ⟨c, hc, hnc⟩
    have hc_v0_or_v2 : c = v0 ∨ c = v2 := by
      rcases hc with hval | hval | hval | hval
      · exact Or.inl (Fin.ext hval)
      · exact False.elim (hnc ((Fin.ext hval : c = v1) ▸ hv1_of_v2 hv2S))
      · exact Or.inr (Fin.ext hval)
      · exact False.elim (hnc ((Fin.ext hval : c = v3) ▸ hv3_of_v2 hv2S))
    rcases hc_v0_or_v2 with rfl | rfl
    · -- Missing `v0`: both `v1` and `vLm` MUST be in `S₁`, so `{s1, s2} = {vLm, v1}`!
      have hvLmS : vLm ∈ S₁ := Classical.byContradiction fun h => hnc (hv0_of_vLm h)
      have hS_pair : ∀ v, ¬ inB w a v → v ∈ S₁ → v = vLm ∨ v = v1 := by
        intro v hv hmem
        have hne : vLm ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [vLm, v1] at this; omega
        have hnb1 : ¬ inB w a vLm := by simp only [inB, vLm]; omega
        have hnb2 : ¬ inB w a v1 := by simp only [inB, v1]; omega
        rcases hs12 vLm hnb1 hvLmS with h11 | h12 <;>
        rcases hs12 v1 hnb2 hv1S with h21 | h22
        · exact False.elim (hne (h11.trans h21.symm))
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inl h11.symm
          · exact Or.inr h22.symm
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inr h21.symm
          · exact Or.inl h12.symm
        · exact False.elim (hne (h12.trans h22.symm))
      -- Apply `pred2Blk_of_clean_pair` on `[a + 3, R1 + 1]` and `[3a + 7, 3a + 9]` + `l3_arith_alt_eq`!
      have hNotK_Lm : ¬ inK0 w a vLm := by simp only [inK0, vLm]; omega
      have hNotK_v1 : ¬ inK0 w a v1 := by simp only [inK0, v1]; omega
      have hIdx_Lm : vToIdx w a q vLm = some (a - 1) := by
        have := (vToIdx_pathToF1 w a q hw hq (a - 1) (by omega) (by omega) vLm).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, vLm]; split <;> omega))
        exact this
      have hIdx_v1 : vToIdx w a q v1 = some (a + 1) := by
        have := (vToIdx_pathToF1 w a q hw hq (a + 1) (by omega) (by omega) v1).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, v1]; split <;> omega))
        exact this
      have hBlkR : HasBlk w a hw Z₁ (a + 3) (R1 + 1) :=
        hasBlk_sub w a hw Z₁ A1 (R1 + 1) (a + 3) (R1 + 1) (by omega) (Nat.le_refl _) (by omega) hBlk1
      have hUnkR := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ vLm v1 hS_pair hNotK_Lm hNotK_v1
        (a + 3) (R1 + 1) (by omega) hBlkR (by omega)
        (fun i hi1 _ _ h => by rw [hIdx_Lm] at h; injection h with h'; omega)
        (fun i hi1 _ _ h => by rw [hIdx_v1] at h; injection h with h'; omega)
      have hUnkM := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ vLm v1 hS_pair hNotK_Lm hNotK_v1
        (3 * a + 7) (3 * a + 9) (by omega) hBlkT1' (by omega)
        (fun i hi1 _ _ h => by rw [hIdx_Lm] at h; injection h with h'; omega)
        (fun i hi1 _ _ h => by rw [hIdx_v1] at h; injection h with h'; omega)
      have hVT := l3_arith_alt_eq a p R1 (3 * a + 6) (3 * a + 10) ha hp hpa hR1p
        (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _) (by omega)
      have hVT' : ValidPairTrim a (1 - q)
          (if a + 3 = 0 then 1 else a + 3 - 1)
          (if R1 + 1 = 4 * a + 9 then 4 * a + 8 else R1 + 1 + 1)
          (if 3 * a + 7 = 0 then 1 else 3 * a + 7 - 1)
          (if 3 * a + 9 = 4 * a + 9 then 4 * a + 8 else 3 * a + 9 + 1) := by
        have h1q : 1 - q = p := by dsimp [q]; omega
        have h1 : ¬ a + 3 = 0 := by omega
        have h2 : ¬ R1 + 1 = 4 * a + 9 := by omega
        have h3 : ¬ 3 * a + 7 = 0 := by omega
        have h4 : ¬ 3 * a + 9 = 4 * a + 9 := by omega
        have ha2 : a + 3 - 1 = a + 2 := by omega
        have hr2 : R1 + 1 + 1 = R1 + 2 := by omega
        have hm1 : 3 * a + 7 - 1 = 3 * a + 6 := by omega
        have hm2 : 3 * a + 9 + 1 = 3 * a + 10 := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, h1q, ha2, hr2, hm1, hm2]
        exact hVT
      exact Or.inl ⟨hCore', 1 - q, pred2Blk_of_clean_pair w a q hw hq Z₁ S₁
        (a + 3) (R1 + 1) (3 * a + 7) (3 * a + 9)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        hBlkR hBlkT1' hUnkR hUnkM hVT'⟩
    · -- Missing `v2`: both `v1` and `v3` MUST be in `S₁`, so `{s1, s2} = {v1, v3}` (`{t0q, t0q+2}`)! -> State2!
      have hv3S : v3 ∈ S₁ := Classical.byContradiction fun h => hnc (hv2_of_v3 h)
      have hS_pair : ∀ v, ¬ inB w a v → v ∈ S₁ → v = v1 ∨ v = v3 := by
        intro v hv hmem
        have hne : v1 ≠ v3 := by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega
        have hnb1 : ¬ inB w a v1 := by simp only [inB, v1]; omega
        have hnb2 : ¬ inB w a v3 := by simp only [inB, v3]; omega
        rcases hs12 v1 hnb1 hv1S with h11 | h12 <;>
        rcases hs12 v3 hnb2 hv3S with h21 | h22
        · exact False.elim (hne (h11.trans h21.symm))
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inl h11.symm
          · exact Or.inr h22.symm
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inr h21.symm
          · exact Or.inl h12.symm
        · exact False.elim (hne (h12.trans h22.symm))
      -- `HasThreeC4`: `{v0, v1, v3} ⊆ step Z₁ S₁`!
      have hvLmNS : vLm ∉ S₁ := fun hm => by
        rcases hS_pair vLm (by simp only [inB, vLm]; omega) hm with h | h <;>
          (have := congrArg Fin.val h; dsimp [vLm, v1, v3] at this; omega)
      have hThree : HasThreeC4 w a (step (F1 w a a) Z₁ S₁) :=
        ⟨v0, v1, v3, hv0C, hv1C, hv3C,
         by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega,
         by intro h; have := congrArg Fin.val h; dsimp [v0, v3] at this; omega,
         by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega,
         hv0_of_vLm hvLmNS, hv1_of_v2 hv2S, hv3_of_v2 hv2S⟩
      -- `Pred1Step (step Z₁ S₁) p` via `pred1Step_of_hole1` at `h = a + 2 = t0q + 1`!
      have hNotK1 : ¬ inK0 w a v1 := by simp only [inK0, v1]; omega
      have hNotK3 : ¬ inK0 w a v3 := by simp only [inK0, v3]; omega
      have hIdx1 : vToIdx w a q v1 = some (a + 1) :=
        (vToIdx_pathToF1 w a q hw hq (a + 1) (by omega) (by omega) v1).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, v1]; split <;> omega))
      have hIdx3 : vToIdx w a q v3 = some (a + 3) :=
        (vToIdx_pathToF1 w a q hw hq (a + 3) (by omega) (by omega) v3).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, v3]; split <;> omega))
      have hBlkL := hasBlk_sub w a hw Z₁ A1 (R1 + 1) A1 (a - 1) (Nat.le_refl _) (by omega) rfl hBlk1
      have hBlkR := hasBlk_sub w a hw Z₁ A1 (R1 + 1) (a + 5) (R1 + 1) (by omega) (Nat.le_refl _) (by omega) hBlk1
      have hUnkL := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v1 v3 hS_pair hNotK1 hNotK3
        A1 (a - 1) (by omega) hBlkL hA1p
        (fun i _ hi2 _ h => by rw [hIdx1] at h; injection h with h'; omega)
        (fun i _ hi2 _ h => by rw [hIdx3] at h; injection h with h'; omega)
      have hUnkR := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v1 v3 hS_pair hNotK1 hNotK3
        (a + 5) (R1 + 1) (by omega) hBlkR (by omega)
        (fun i hi1 _ _ h => by rw [hIdx1] at h; injection h with h'; omega)
        (fun i hi1 _ _ h => by rw [hIdx3] at h; injection h with h'; omega)
      have hUnkM := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v1 v3 hS_pair hNotK1 hNotK3
        (3 * a + 7) (3 * a + 9) (by omega) hBlkT1' (by omega)
        (fun i hi1 _ _ h => by rw [hIdx1] at h; injection h with h'; omega)
        (fun i hi1 _ _ h => by rw [hIdx3] at h; injection h with h'; omega)
      have hStL := hasBlk_step_clean w a q hw hq Z₁ S₁ A1 (a - 1) hA1p (by clear hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hA1_le_am1 (by clear hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hBlkL hUnkL
      have hStR := hasBlk_step_clean w a q hw hq Z₁ S₁ (a + 5) (R1 + 1) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hBlkR hUnkR
      have hStM := hasBlk_step_clean w a q hw hq Z₁ S₁ (3 * a + 7) (3 * a + 9) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hBlkT1' hUnkM
      clear hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred hS_pair hIdx1 hIdx3 hNotK1 hNotK3
      let Z₂ := step (F1 w a a) Z₁ S₁
      let Ll := if A1 = 0 then 1 else A1 - 1
      have hZ2_L : HasBlk w a hw Z₂ Ll a := by
        have h1 : ¬ a - 1 = 4 * a + 9 := by clear hStL hStR hStM; omega
        have h2 : a - 1 + 1 = a := by clear hStL hStR hStM; omega
        simpa only [Z₂, Ll, h1, ↓reduceIte, h2] using hStL.1
      have hZ2_R : HasBlk w a hw Z₂ (a + 4) (R1 + 2) := by
        have h1 : ¬ a + 5 = 0 := by clear hStL hStR hStM; omega
        have h2 : ¬ R1 + 1 = 4 * a + 9 := by clear hStL hStR hStM; omega
        have h3 : a + 5 - 1 = a + 4 := by clear hStL hStR hStM; omega
        have h4 : R1 + 1 + 1 = R1 + 2 := by clear hStL hStR hStM; omega
        simpa only [Z₂, h1, h2, ↓reduceIte, h3, h4] using hStR.1
      have hZ2_M : HasBlk w a hw Z₂ (3 * a + 6) (3 * a + 10) := by
        have h1 : ¬ 3 * a + 7 = 0 := by clear hStL hStR hStM; omega
        have h2 : ¬ 3 * a + 9 = 4 * a + 9 := by clear hStL hStR hStM; omega
        have h3 : 3 * a + 7 - 1 = 3 * a + 6 := by clear hStL hStR hStM; omega
        have h4 : 3 * a + 9 + 1 = 3 * a + 10 := by clear hStL hStR hStM; omega
        simpa only [Z₂, h1, h2, ↓reduceIte, h3, h4] using hStM.1
      have hStRK1 := hStR.2.1
      have hStRK2 := hStR.2.2
      clear hStL hStR hStM hC4₁ hv1_or_v2 hv0_of_v1 hv1_of_v0 hv1_of_v2 hv2_of_v1 hv2_of_v3 hv3_of_v2 hv0_of_vLm hZ1_vLm hAdj hvLmNS hv1S hv2S hv3S hs12
      have hP1 : Pred1Step w a hw Z₂ p :=
        pred1Step_from_LRM w a p hw ha hp Z₂ A1 R1 (3 * a + 6) (3 * a + 10) (a + 1) Ll rfl
          (by simp [hpa]) hA1p hR1p (by omega) (by omega) (by omega) (by omega)
          hA1_lt (by omega) (by omega) (by omega) (by omega)
          (by simpa only [Nat.add_sub_cancel] using hZ2_L) hZ2_R hZ2_M
          (fun h => hStRK1 ⟨by omega, h.2.1, h.2.2⟩)
          (fun h => hStRK2 ⟨by omega, h.2.1, h.2.2⟩)
      exact Or.inr ⟨hCore', hThree, p, hP1⟩

set_option maxHeartbeats 600000 in
private theorem state1_step_ne (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2) (hpa : p ≠ a % 2)
    (Z₁ : Fin (f1N w a a) → Prop) (S₁ : List (Fin (f1N w a a)))
    (s1 s2 : Fin (f1N w a a))
    (hs12 : ∀ v, ¬ inB w a v → v ∈ S₁ → v = s1 ∨ v = s2)
    (hCore' : CoreB w a (step (F1 w a a) Z₁ S₁))
    (hC4₁ : ∀ c, inC4 w a c → Z₁ c)
    (hMissC4 : ∃ c, inC4 w a c ∧ ¬ step (F1 w a a) Z₁ S₁ c)
    (hv1_or_v2 : (⟨a + 1, by unfold f1N; omega⟩ : Fin (f1N w a a)) ∈ S₁ ∨
                 (⟨a + w, by unfold f1N; omega⟩ : Fin (f1N w a a)) ∈ S₁)
    (hMissPred : ∀ s_miss : Fin (f1N w a a),
      ((p = a % 2 ∧ s_miss.val = a + w) ∨ (p ≠ a % 2 ∧ s_miss.val = a + 1)) →
      Pred2Blk w a hw (fun v => Z₁ v ∧ v ≠ s_miss) (1 - p))
    (A1 R1 : Nat)
    (hA1p : A1 % 2 = 1 - p) (hR1p : R1 % 2 = p)
    (hA1_spec : A1 < a ∨ (a = 1 ∧ A1 = 1 ∧ 6 ≤ R1)) (hR1lo' : a + 3 ≤ R1) (hR1hi' : R1 < 3 * a + 5)
    (hBlk1 : HasBlk w a hw Z₁ A1 (R1 + 1))
    (hBlkT1' : HasBlk w a hw Z₁ (3 * a + 6) (3 * a + 8)) :
    State0 w a hw (step (F1 w a a) Z₁ S₁) ∨ State2 w a hw (step (F1 w a a) Z₁ S₁) := by
  let q := 1 - p
  have hq : q < 2 := by dsimp [q]; omega
  have hAdj := f1_adj_vals w a hw ha
  let vLm : Fin (f1N w a a) := ⟨a - 1, by unfold f1N; omega⟩
  let v0  : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
  let v1  : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
  let v2  : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
  let v3  : Fin (f1N w a a) := ⟨a + w + 1, by unfold f1N; omega⟩
  let vRp : Fin (f1N w a a) := ⟨a + w + 2, by unfold f1N; omega⟩
  have hv0C : inC4 w a v0 := Or.inl rfl
  have hv1C : inC4 w a v1 := Or.inr (Or.inl rfl)
  have hv2C : inC4 w a v2 := Or.inr (Or.inr (Or.inl rfl))
  have hv3C : inC4 w a v3 := Or.inr (Or.inr (Or.inr rfl))
  have hv0_of_v1 : v1 ∉ S₁ → step (F1 w a a) Z₁ S₁ v0 := fun h =>
    ⟨v1, hC4₁ v1 hv1C, h, (F1 w a a).symm v1 v0 ▸ hAdj.2.1⟩
  have hv1_of_v0 : v0 ∉ S₁ → step (F1 w a a) Z₁ S₁ v1 := fun h =>
    ⟨v0, hC4₁ v0 hv0C, h, hAdj.2.1⟩
  have hv1_of_v2 : v2 ∉ S₁ → step (F1 w a a) Z₁ S₁ v1 := fun h =>
    ⟨v2, hC4₁ v2 hv2C, h, (F1 w a a).symm v2 v1 ▸ hAdj.2.2.1⟩
  have hv2_of_v1 : v1 ∉ S₁ → step (F1 w a a) Z₁ S₁ v2 := fun h =>
    ⟨v1, hC4₁ v1 hv1C, h, hAdj.2.2.1⟩
  have hv2_of_v3 : v3 ∉ S₁ → step (F1 w a a) Z₁ S₁ v2 := fun h =>
    ⟨v3, hC4₁ v3 hv3C, h, (F1 w a a).symm v3 v2 ▸ hAdj.2.2.2.1⟩
  have hv3_of_v2 : v2 ∉ S₁ → step (F1 w a a) Z₁ S₁ v3 := fun h =>
    ⟨v2, hC4₁ v2 hv2C, h, hAdj.2.2.2.1⟩
  by_cases hv1S : v1 ∈ S₁
  · left
    have hNotB1 : ¬ inB w a v1 := by simp only [inB, v1]; omega
    have hNotK1 : ¬ inK0 w a v1 := by simp only [inK0, v1]; omega
    have hPM := hMissPred v1 (Or.inr ⟨hpa, rfl⟩)
    rcases hs12 v1 hNotB1 hv1S with hEq | hEq
    · exact ⟨hCore', 1 - q, lemma2_pred2blk_step2_one_miss w a q hw Z₁ S₁ s2 v1
        (fun v hv hm => by rcases hs12 v hv hm with rfl | rfl; exact Or.inr hEq.symm; exact Or.inl rfl) hNotK1 hPM⟩
    · exact ⟨hCore', 1 - q, lemma2_pred2blk_step2_one_miss w a q hw Z₁ S₁ s1 v1
        (fun v hv hm => by rcases hs12 v hv hm with rfl | rfl; exact Or.inl rfl; exact Or.inr hEq.symm) hNotK1 hPM⟩
  · have hv2S : v2 ∈ S₁ := by rcases hv1_or_v2 with h | h; exact False.elim (hv1S h); exact h
    have hA1_le_a : A1 ≤ a := by rcases hA1_spec with h | ⟨rfl, rfl, _⟩ <;> omega
    have hZ1_vRp : Z₁ vRp := by
      have hAi := hBlk1 (a + 4) (by omega) (by omega) (by omega)
      have h1 : a + 4 ≤ 2 * a + 3 := by omega
      simp only [inA, h1, ↓reduceDIte] at hAi
      have heq : pathToF1 w a hw (a + 4) h1 = vRp := by
        apply Fin.ext; simp only [pathToF1_val, vRp]; split <;> omega
      rwa [heq] at hAi
    have hv3_of_vRp : vRp ∉ S₁ → step (F1 w a a) Z₁ S₁ v3 := fun h =>
      ⟨vRp, hZ1_vRp, h, (F1 w a a).symm vRp v3 ▸ hAdj.2.2.2.2⟩
    rcases hMissC4 with ⟨c, hc, hnc⟩
    have hc_v1_or_v3 : c = v1 ∨ c = v3 := by
      rcases hc with hval | hval | hval | hval
      · exact False.elim (hnc ((Fin.ext hval : c = v0) ▸ hv0_of_v1 hv1S))
      · exact Or.inl (Fin.ext hval)
      · exact False.elim (hnc ((Fin.ext hval : c = v2) ▸ hv2_of_v1 hv1S))
      · exact Or.inr (Fin.ext hval)
    rcases hc_v1_or_v3 with rfl | rfl
    · -- Missing `v1`: both `v0` and `v2` MUST be in `S₁`, so `{s1, s2} = {v0, v2}` (`{t0q, t0q+2}`)!
      have hv0S : v0 ∈ S₁ := Classical.byContradiction fun h => hnc (hv1_of_v0 h)
      have hS_pair : ∀ v, ¬ inB w a v → v ∈ S₁ → v = v0 ∨ v = v2 := by
        intro v hv hmem
        have hne : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
        have hnb1 : ¬ inB w a v0 := by simp only [inB, v0]; omega
        have hnb2 : ¬ inB w a v2 := by simp only [inB, v2]; omega
        rcases hs12 v0 hnb1 hv0S with h11 | h12 <;>
        rcases hs12 v2 hnb2 hv2S with h21 | h22
        · exact False.elim (hne (h11.trans h21.symm))
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inl h11.symm
          · exact Or.inr h22.symm
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inr h21.symm
          · exact Or.inl h12.symm
        · exact False.elim (hne (h12.trans h22.symm))
      have hNotK0 : ¬ inK0 w a v0 := by simp only [inK0, v0]; omega
      have hNotK2 : ¬ inK0 w a v2 := by simp only [inK0, v2]; omega
      have hIdx0 : vToIdx w a q v0 = some a :=
        (vToIdx_pathToF1 w a q hw hq a (by omega) (by omega) v0).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, v0]; split <;> omega))
      have hIdx2 : vToIdx w a q v2 = some (a + 2) :=
        (vToIdx_pathToF1 w a q hw hq (a + 2) (by omega) (by omega) v2).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, v2]; split <;> omega))
      by_cases hA1_eq_a : A1 = a
      · -- Special case `A1 = a`: only occurs at `a = 1, A1 = 1, 6 ≤ R1`, where `[5, R1+1]` and `[9, 11]` merge into `ValidA 1 0 4 12`!
        have ha1_spec : a = 1 ∧ A1 = 1 ∧ 6 ≤ R1 := by
          rcases hA1_spec with h | h
          · exfalso; omega
          · exact h
        rcases ha1_spec with ⟨ha1, hA11, hR16⟩
        have hBlkR := hasBlk_sub w a hw Z₁ A1 (R1 + 1) (a + 4) (R1 + 1) (by omega) (Nat.le_refl _) (by omega) hBlk1
        have hUnkR := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v0 v2 hS_pair hNotK0 hNotK2
          (a + 4) (R1 + 1) (by omega) hBlkR (by omega)
          (fun i hi1 _ _ h => by rw [hIdx0] at h; injection h with h'; omega)
          (fun i hi1 _ _ h => by rw [hIdx2] at h; injection h with h'; omega)
        have hUnkM := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v0 v2 hS_pair hNotK0 hNotK2
          (3 * a + 6) (3 * a + 8) (by omega) hBlkT1' (by omega)
          (fun i hi1 _ _ h => by rw [hIdx0] at h; injection h with h'; omega)
          (fun i hi1 _ _ h => by rw [hIdx2] at h; injection h with h'; omega)
        have hVT1 : ValidPairTrim a (1 - q)
            (if a + 4 = 0 then 1 else a + 4 - 1)
            (if R1 + 1 = 4 * a + 9 then 4 * a + 8 else R1 + 1 + 1)
            (if 3 * a + 6 = 0 then 1 else 3 * a + 6 - 1)
            (if 3 * a + 8 = 4 * a + 9 then 4 * a + 8 else 3 * a + 8 + 1) := by
          have h1 : ¬ a + 4 = 0 := by omega
          have h2 : ¬ R1 + 1 = 4 * a + 9 := by omega
          have h3 : ¬ 3 * a + 6 = 0 := by omega
          have h4 : ¬ 3 * a + 8 = 4 * a + 9 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, Or.inl ⟨by omega, ?_⟩⟩
          refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · by_cases hle : R1 + 1 + 1 ≤ 3 * a + 8 + 1
            · rw [Nat.max_eq_right hle]; omega
            · rw [Nat.max_eq_left (by omega)]; omega
          · by_cases hle : R1 + 1 + 1 ≤ 3 * a + 8 + 1
            · rw [Nat.max_eq_right hle]; omega
            · rw [Nat.max_eq_left (by omega)]; omega
          · by_cases hle : R1 + 1 + 1 ≤ 3 * a + 8 + 1
            · rw [Nat.max_eq_right hle]; omega
            · rw [Nat.max_eq_left (by omega)]; omega
        exact Or.inl ⟨hCore', 1 - q, pred2Blk_of_clean_pair w a q hw hq Z₁ S₁
          (a + 4) (R1 + 1) (3 * a + 6) (3 * a + 8)
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          hBlkR hBlkT1' hUnkR hUnkM hVT1⟩
      · -- `A1 < a = t0q`! -> State2!
        have hA1_lt : A1 < a := by omega
        have hA1_le_am2 : A1 ≤ a - 2 := by omega
        have hvRpNS : vRp ∉ S₁ := fun hm => by
          rcases hS_pair vRp (by simp only [inB, vRp]; omega) hm with h | h <;>
            (have := congrArg Fin.val h; dsimp [vRp, v0, v2] at this; omega)
        have hThree : HasThreeC4 w a (step (F1 w a a) Z₁ S₁) :=
          ⟨v0, v2, v3, hv0C, hv2C, hv3C,
           by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega,
           by intro h; have := congrArg Fin.val h; dsimp [v0, v3] at this; omega,
           by intro h; have := congrArg Fin.val h; dsimp [v2, v3] at this; omega,
           hv0_of_v1 hv1S, hv2_of_v1 hv1S, hv3_of_vRp hvRpNS⟩
        have hBlkL := hasBlk_sub w a hw Z₁ A1 (R1 + 1) A1 (a - 2) (Nat.le_refl _) (by omega) rfl hBlk1
        have hBlkR := hasBlk_sub w a hw Z₁ A1 (R1 + 1) (a + 4) (R1 + 1) (by omega) (Nat.le_refl _) (by omega) hBlk1
        have hUnkL := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v0 v2 hS_pair hNotK0 hNotK2
          A1 (a - 2) (by omega) hBlkL hA1p
          (fun i _ hi2 _ h => by rw [hIdx0] at h; injection h with h'; omega)
          (fun i _ hi2 _ h => by rw [hIdx2] at h; injection h with h'; omega)
        have hUnkR := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v0 v2 hS_pair hNotK0 hNotK2
          (a + 4) (R1 + 1) (by omega) hBlkR (by omega)
          (fun i hi1 _ _ h => by rw [hIdx0] at h; injection h with h'; omega)
          (fun i hi1 _ _ h => by rw [hIdx2] at h; injection h with h'; omega)
        have hUnkM := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v0 v2 hS_pair hNotK0 hNotK2
          (3 * a + 6) (3 * a + 8) (by omega) hBlkT1' (by omega)
          (fun i hi1 _ _ h => by rw [hIdx0] at h; injection h with h'; omega)
          (fun i hi1 _ _ h => by rw [hIdx2] at h; injection h with h'; omega)
        have hStL := hasBlk_step_clean w a q hw hq Z₁ S₁ A1 (a - 2) hA1p (by clear hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hA1_le_am2 (by clear hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hBlkL hUnkL
        have hStR := hasBlk_step_clean w a q hw hq Z₁ S₁ (a + 4) (R1 + 1) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hBlkR hUnkR
        have hStM := hasBlk_step_clean w a q hw hq Z₁ S₁ (3 * a + 6) (3 * a + 8) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) (by clear hStL hStR hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred; omega) hBlkT1' hUnkM
        clear hUnkL hUnkR hUnkM hBlkL hBlkR hBlkT1' hBlk1 hMissPred hS_pair hIdx0 hIdx2 hNotK0 hNotK2
        let Z₂ := step (F1 w a a) Z₁ S₁
        let Ll := if A1 = 0 then 1 else A1 - 1
        have ha2 : 2 ≤ a := by clear hStL hStR hStM; omega
        have hZ2_L : HasBlk w a hw Z₂ Ll (a - 1) := by
          have h1 : ¬ a - 2 = 4 * a + 9 := by clear hStL hStR hStM; omega
          have h2 : a - 2 + 1 = a - 1 := by clear hStL hStR hStM; omega
          simpa only [Z₂, Ll, h1, ↓reduceIte, h2] using hStL.1
        have hZ2_R : HasBlk w a hw Z₂ (a + 3) (R1 + 2) := by
          have h1 : ¬ a + 4 = 0 := by clear hStL hStR hStM; omega
          have h2 : ¬ R1 + 1 = 4 * a + 9 := by clear hStL hStR hStM; omega
          have h3 : a + 4 - 1 = a + 3 := by clear hStL hStR hStM; omega
          have h4 : R1 + 1 + 1 = R1 + 2 := by clear hStL hStR hStM; omega
          simpa only [Z₂, h1, h2, ↓reduceIte, h3, h4] using hStR.1
        have hZ2_M : HasBlk w a hw Z₂ (3 * a + 5) (3 * a + 9) := by
          have h1 : ¬ 3 * a + 6 = 0 := by clear hStL hStR hStM; omega
          have h2 : ¬ 3 * a + 8 = 4 * a + 9 := by clear hStL hStR hStM; omega
          have h3 : 3 * a + 6 - 1 = 3 * a + 5 := by clear hStL hStR hStM; omega
          have h4 : 3 * a + 8 + 1 = 3 * a + 9 := by clear hStL hStR hStM; omega
          simpa only [Z₂, h1, h2, ↓reduceIte, h3, h4] using hStM.1
        have hStRK1 := hStR.2.1
        have hStRK2 := hStR.2.2
        clear hStL hStR hStM hC4₁ hv1_or_v2 hv0_of_v1 hv1_of_v0 hv1_of_v2 hv2_of_v1 hv2_of_v3 hv3_of_v2 hv3_of_vRp hZ1_vRp hAdj hvRpNS hv1S hv2S hv0S hs12
        have hP1 : Pred1Step w a hw Z₂ p :=
          pred1Step_from_LRM w a p hw ha hp Z₂ A1 R1 (3 * a + 5) (3 * a + 9) a Ll rfl
            (by simp [hpa]) hA1p hR1p (by omega) (by omega) (by omega) (by omega)
            hA1_lt (by omega) (by omega) (by omega) (by omega)
            hZ2_L hZ2_R hZ2_M hStRK1 hStRK2
        exact Or.inr ⟨hCore', hThree, p, hP1⟩
    · -- Missing `v3`: both `v2` and `vRp` MUST be in `S₁`, so `{s1, s2} = {v2, vRp}`! -> State0 via `l3_arith_alt_ne`!
      have hvRpS : vRp ∈ S₁ := Classical.byContradiction fun h => hnc (hv3_of_vRp h)
      have hS_pair : ∀ v, ¬ inB w a v → v ∈ S₁ → v = v2 ∨ v = vRp := by
        intro v hv hmem
        have hne : v2 ≠ vRp := by intro h; have := congrArg Fin.val h; dsimp [v2, vRp] at this; omega
        have hnb1 : ¬ inB w a v2 := by simp only [inB, v2]; omega
        have hnb2 : ¬ inB w a vRp := by simp only [inB, vRp]; omega
        rcases hs12 v2 hnb1 hv2S with h11 | h12 <;>
        rcases hs12 vRp hnb2 hvRpS with h21 | h22
        · exact False.elim (hne (h11.trans h21.symm))
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inl h11.symm
          · exact Or.inr h22.symm
        · rcases hs12 v hv hmem with rfl | rfl
          · exact Or.inr h21.symm
          · exact Or.inl h12.symm
        · exact False.elim (hne (h12.trans h22.symm))
      have hNotK2 : ¬ inK0 w a v2 := by simp only [inK0, v2]; omega
      have hNotKRp : ¬ inK0 w a vRp := by simp only [inK0, vRp]; omega
      have hIdx2 : vToIdx w a q v2 = some (a + 2) :=
        (vToIdx_pathToF1 w a q hw hq (a + 2) (by omega) (by omega) v2).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, v2]; split <;> omega))
      have hIdxRp : vToIdx w a q vRp = some (a + 4) :=
        (vToIdx_pathToF1 w a q hw hq (a + 4) (by omega) (by omega) vRp).1 (by omega)
          (Fin.ext (by simp only [pathToF1_val, vRp]; split <;> omega))
      have hBlkL := hasBlk_sub w a hw Z₁ A1 (R1 + 1) A1 a (Nat.le_refl _) (by omega) rfl hBlk1
      have hUnkL := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v2 vRp hS_pair hNotK2 hNotKRp
        A1 a (by omega) hBlkL hA1p
        (fun i _ hi2 _ h => by rw [hIdx2] at h; injection h with h'; omega)
        (fun i _ hi2 _ h => by rw [hIdxRp] at h; injection h with h'; omega)
      have hUnkM := hUnk_of_two_nonK0 w a q hw hq Z₁ S₁ v2 vRp hS_pair hNotK2 hNotKRp
        (3 * a + 6) (3 * a + 8) (by omega) hBlkT1' (by omega)
        (fun i hi1 _ _ h => by rw [hIdx2] at h; injection h with h'; omega)
        (fun i hi1 _ _ h => by rw [hIdxRp] at h; injection h with h'; omega)
      have hVT := l3_arith_alt_ne a p A1 (3 * a + 5) (3 * a + 9) ha hp hpa hA1p hA1_le_a
        (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _) (by omega)
      have hVT' : ValidPairTrim a (1 - q)
          (if A1 = 0 then 1 else A1 - 1)
          (if a = 4 * a + 9 then 4 * a + 8 else a + 1)
          (if 3 * a + 6 = 0 then 1 else 3 * a + 6 - 1)
          (if 3 * a + 8 = 4 * a + 9 then 4 * a + 8 else 3 * a + 8 + 1) := by
        have h1q : 1 - q = p := by dsimp [q]; omega
        have h2 : ¬ a = 4 * a + 9 := by omega
        have h3 : ¬ 3 * a + 6 = 0 := by omega
        have h4 : ¬ 3 * a + 8 = 4 * a + 9 := by omega
        have hm1 : 3 * a + 6 - 1 = 3 * a + 5 := by omega
        have hm2 : 3 * a + 8 + 1 = 3 * a + 9 := by omega
        simp only [h2, h3, h4, ↓reduceIte, h1q, hm1, hm2]
        exact hVT
      exact Or.inl ⟨hCore', 1 - q, pred2Blk_of_clean_pair w a q hw hq Z₁ S₁
        A1 a (3 * a + 6) (3 * a + 8)
        hA1p (by omega) hA1_le_a (by omega)
        (by omega) (by omega) (by omega) (by omega)
        hBlkL hBlkT1' hUnkL hUnkM hVT'⟩

theorem state1_step (w a : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a)
    (Z₁ : Fin (f1N w a a) → Prop) (hSt1 : State1 w a hw Z₁)
    (S₁ : List (Fin (f1N w a a))) (hS₁ : S₁.length ≤ w - 1) :
    State0 w a hw (step (F1 w a a) Z₁ S₁) ∨ State2 w a hw (step (F1 w a a) Z₁ S₁) := by
  rcases hSt1 with ⟨b0, p, hb0, hp, hB₁, hC4₁, hBody⟩
  have hCore' : CoreB w a (step (F1 w a a) Z₁ S₁) :=
    coreB_step_from_state1 w a hw b0 hb0 Z₁ hB₁ hC4₁ S₁ hS₁
  -- If S₁ misses some b1 ∈ B \ {b0}, then C₄ ⊆ step Z₁ S₁ immediately -> State0
  by_cases hBrest : ∀ b, inB w a b → b ≠ b0 → b ∈ S₁
  · rcases subset_B_minus_one_le_two_outside w a hw b0 hb0 S₁ hS₁ hBrest with ⟨s1, s2, hs12⟩
    by_cases hAllC4 : ∀ c, inC4 w a c → step (F1 w a a) Z₁ S₁ c
    · exact Or.inl ⟨hCore', 0, lemma0_c4_pred2blk w a hw _ hAllC4⟩
    · have hMissC4 : ∃ c, inC4 w a c ∧ ¬ step (F1 w a a) Z₁ S₁ c :=
        Classical.byContradiction fun h => hAllC4 fun c hc =>
          Classical.byContradiction fun hns => h ⟨c, hc, hns⟩
      let q := 1 - p
      let t0q := if q = a % 2 then a else a + 1
      let t1q := t0q + 2 * a + 6
      have hq : q < 2 := by dsimp [q]; omega
      have hAdj := f1_adj_vals w a hw ha
      let vLm : Fin (f1N w a a) := ⟨a - 1, by unfold f1N; omega⟩
      let v0  : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
      let v1  : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
      let v2  : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
      let v3  : Fin (f1N w a a) := ⟨a + w + 1, by unfold f1N; omega⟩
      let vRp : Fin (f1N w a a) := ⟨a + w + 2, by unfold f1N; omega⟩
      have hv0C : inC4 w a v0 := Or.inl rfl
      have hv1C : inC4 w a v1 := Or.inr (Or.inl rfl)
      have hv2C : inC4 w a v2 := Or.inr (Or.inr (Or.inl rfl))
      have hv3C : inC4 w a v3 := Or.inr (Or.inr (Or.inr rfl))
      have hv0_of_v1 : v1 ∉ S₁ → step (F1 w a a) Z₁ S₁ v0 := fun h =>
        ⟨v1, hC4₁ v1 hv1C, h, (F1 w a a).symm v1 v0 ▸ hAdj.2.1⟩
      have hv1_of_v0 : v0 ∉ S₁ → step (F1 w a a) Z₁ S₁ v1 := fun h =>
        ⟨v0, hC4₁ v0 hv0C, h, hAdj.2.1⟩
      have hv1_of_v2 : v2 ∉ S₁ → step (F1 w a a) Z₁ S₁ v1 := fun h =>
        ⟨v2, hC4₁ v2 hv2C, h, (F1 w a a).symm v2 v1 ▸ hAdj.2.2.1⟩
      have hv2_of_v1 : v1 ∉ S₁ → step (F1 w a a) Z₁ S₁ v2 := fun h =>
        ⟨v1, hC4₁ v1 hv1C, h, hAdj.2.2.1⟩
      have hv2_of_v3 : v3 ∉ S₁ → step (F1 w a a) Z₁ S₁ v2 := fun h =>
        ⟨v3, hC4₁ v3 hv3C, h, (F1 w a a).symm v3 v2 ▸ hAdj.2.2.2.1⟩
      have hv3_of_v2 : v2 ∉ S₁ → step (F1 w a a) Z₁ S₁ v3 := fun h =>
        ⟨v2, hC4₁ v2 hv2C, h, hAdj.2.2.2.1⟩
      -- Note: if BOTH v1 ∉ S₁ and v2 ∉ S₁, then ALL of C₄ is in step Z₁ S₁!
      have hv1_or_v2 : v1 ∈ S₁ ∨ v2 ∈ S₁ := Classical.byContradiction fun h => by
        have h1 : v1 ∉ S₁ := fun hm => h (Or.inl hm)
        have h2 : v2 ∉ S₁ := fun hm => h (Or.inr hm)
        rcases hMissC4 with ⟨c, hc, hnc⟩
        rcases hc with hval | hval | hval | hval
        · exact hnc ((Fin.ext hval : c = v0) ▸ hv0_of_v1 h1)
        · exact hnc ((Fin.ext hval : c = v1) ▸ hv1_of_v2 h2)
        · exact hnc ((Fin.ext hval : c = v2) ▸ hv2_of_v1 h1)
        · exact hnc ((Fin.ext hval : c = v3) ▸ hv3_of_v2 h2)
      rcases hBody with hGiant | ⟨hMissPred, A1, R1, hA1p, hR1p, hA1eq, hA1ne, hR1lo, hR1hi, hBlk1⟩
      · -- Giant-Block Collapse! At least one of v1, v2 ∈ C₄ is in S₁, hence equals s1 or s2!
        left
        refine ⟨hCore', 1 - q, ?_⟩
        rcases hv1_or_v2 with h1 | h2
        · have hnotB : ¬ inB w a v1 := by simp only [inB, v1]; omega
          rcases hs12 v1 hnotB h1 with hEq | hEq
          · exact giant_block_two_shots w a q hw ha hq Z₁ S₁ s1 s2 hs12 (hEq ▸ hv1C) t0q t1q rfl rfl hGiant
          · exact giant_block_two_shots w a q hw ha hq Z₁ S₁ s2 s1 (fun v hv hm => (hs12 v hv hm).symm) (hEq ▸ hv1C) t0q t1q rfl rfl hGiant
        · have hnotB : ¬ inB w a v2 := by simp only [inB, v2]; omega
          rcases hs12 v2 hnotB h2 with hEq | hEq
          · exact giant_block_two_shots w a q hw ha hq Z₁ S₁ s1 s2 hs12 (hEq ▸ hv2C) t0q t1q rfl rfl hGiant
          · exact giant_block_two_shots w a q hw ha hq Z₁ S₁ s2 s1 (fun v hv hm => (hs12 v hv hm).symm) (hEq ▸ hv2C) t0q t1q rfl rfl hGiant
      · -- Interior mask = 3!
        -- Helper for HasBlk Z₁ t1q (t1q + 2) from C₄ ⊆ Z₁
        have hBlkT1 : HasBlk w a hw Z₁ t1q (t1q + 2) := by
          intro i hi1 hi2 hip
          have hhi : i = t1q ∨ i = t1q + 2 := by omega
          apply c4_gives_inA w a q hw hq Z₁ hC4₁ i
          dsimp [t1q, t0q] at hhi ⊢; rcases hhi with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
        -- Helper for exact `p = a % 2` vs `p ≠ a % 2`
        by_cases hpa : p = a % 2
        · have ht0q_raw : (if 1 - p = a % 2 then a else a + 1) = a + 1 := by split <;> omega
          have ht1q_eq : t1q = 3 * a + 7 := by dsimp [t1q, t0q, q]; omega
          have hA1_lt : A1 < a + 1 := by have := hA1eq hpa; rw [ht0q_raw] at this; exact this
          have hR1lo' : a + 4 ≤ R1 := by rw [ht0q_raw] at hR1lo; omega
          have hR1hi' : R1 < 3 * a + 6 := by rw [ht0q_raw] at hR1hi; omega
          have hBlkT1' : HasBlk w a hw Z₁ (3 * a + 7) (3 * a + 9) := by simpa only [ht1q_eq] using hBlkT1
          exact state1_step_eq w a p hw ha hp hpa Z₁ S₁ s1 s2 hs12 hCore' hC4₁ hMissC4 hv1_or_v2
            hMissPred A1 R1 hA1p hR1p hA1_lt hR1lo' hR1hi' hBlk1 hBlkT1'
        · have ht0q_raw : (if 1 - p = a % 2 then a else a + 1) = a := by split <;> omega
          have ht1q_eq : t1q = 3 * a + 6 := by dsimp [t1q, t0q, q]; omega
          have hA1_spec : A1 < a ∨ (a = 1 ∧ A1 = 1 ∧ 6 ≤ R1) := by have := hA1ne hpa; rw [ht0q_raw] at this; exact this
          have hR1lo' : a + 3 ≤ R1 := by rw [ht0q_raw] at hR1lo; omega
          have hR1hi' : R1 < 3 * a + 5 := by rw [ht0q_raw] at hR1hi; omega
          have hBlkT1' : HasBlk w a hw Z₁ (3 * a + 6) (3 * a + 8) := by simpa only [ht1q_eq] using hBlkT1
          exact state1_step_ne w a p hw ha hp hpa Z₁ S₁ s1 s2 hs12 hCore' hC4₁ hMissC4 hv1_or_v2
            hMissPred A1 R1 hA1p hR1p hA1_spec hR1lo' hR1hi' hBlk1 hBlkT1'
  · -- Some `b1 ∈ B \ {b0}` is NOT in `S₁`, so `b1 ∈ Z₁` infects all of `C₄`! -> State0!
    have hex : ∃ b1, inB w a b1 ∧ b1 ≠ b0 ∧ b1 ∉ S₁ :=
      Classical.byContradiction fun h => hBrest fun b hb hne =>
        Classical.byContradiction fun hns => h ⟨b, hb, hne, hns⟩
    rcases hex with ⟨b1, hb1, hne, hb1S⟩
    have hInf := b0_infects_core w a hw Z₁ S₁ b1 hb1 (hB₁ b1 hb1 hne) hb1S
    exact Or.inl ⟨hCore', 0, lemma0_c4_pred2blk w a hw _ hInf.2⟩

/-! ### `State0` Transition (`state0_step`) & Final `F1_diag_not_wins` Theorem -/

/-- `Pred2Blk` is monotone under any pointwise implication on vertices outside `B`. -/
private theorem pred2Blk_mono_nonB (w a p : Nat) (hw : 3 ≤ w)
    {Z Z' : Fin (f1N w a a) → Prop}
    (hSub : ∀ v, ¬ inB w a v → Z v → Z' v)
    (hP : Pred2Blk w a hw Z p) : Pred2Blk w a hw Z' p := by
  have hInA : ∀ i, i ≤ 4 * a + 9 → inA w a hw Z i → inA w a hw Z' i := by
    intro i hi hAi
    simp only [inA] at hAi ⊢
    by_cases c1 : i ≤ 2 * a + 3
    · simp only [c1, ↓reduceDIte] at hAi ⊢
      exact hSub _ (by simp only [inB, pathToF1_val]; split <;> omega) hAi
    · by_cases c2 : i ≤ 2 * a + 5
      · simp only [c1, c2, ↓reduceDIte] at hAi ⊢
        rcases hAi with ⟨k, hk, hZk⟩
        exact ⟨k, hk, hSub k (by simp only [inB, inK0] at hk ⊢; omega) hZk⟩
      · simp only [c1, c2, hi, ↓reduceDIte] at hAi ⊢
        exact hSub _ (by simp only [inB, pathToF1_val]; split <;> omega) hAi
  have hK2 : kcnt2 w a Z → kcnt2 w a Z' := by
    rintro ⟨k1, k2, hk1, hk2, hne, hz1, hz2⟩
    exact ⟨k1, k2, hk1, hk2, hne,
      hSub k1 (by simp only [inB, inK0] at hk1 ⊢; omega) hz1,
      hSub k2 (by simp only [inB, inK0] at hk2 ⊢; omega) hz2⟩
  rcases hP with ⟨L, R, hVA, hBlk, hK⟩ | ⟨L1, R1, L2, R2, hVB, hB1, hB2, hK⟩
  · refine Or.inl ⟨L, R, hVA, ?_, fun h => hK2 (hK h)⟩
    intro i hi1 hi2 hip
    exact hInA i (by have := hVA.2.2.2.1; omega) (hBlk i hi1 hi2 hip)
  · refine Or.inr ⟨L1, R1, L2, R2, hVB, ?_, ?_, fun h => hK2 (hK h)⟩
    · intro i hi1 hi2 hip
      have := hVB.2.2.2.2.2.2.1; have := hVB.2.2.2.2.2.2.2.1; have := hVB.2.2.2.2.2.2.2.2.1
      exact hInA i (by omega) (hB1 i hi1 hi2 hip)
    · intro i hi1 hi2 hip
      have := hVB.2.2.2.2.2.2.2.2.1
      exact hInA i (by omega) (hB2 i hi1 hi2 hip)

/-- Every neighbor of `v1 = a + 1` in `F1 w a a` lies in `{v0, v2} ∪ B`,
and every neighbor of `v2 = a + w` lies in `{v1, v3} ∪ B`. -/
private theorem adj_v1_v2_cases (w a : Nat) (hw : 3 ≤ w)
    (u v : Fin (f1N w a a)) (hadj : (F1 w a a).adj u v = true) :
    (u.val = a + 1 → inB w a v ∨ v.val = a ∨ v.val = a + w) ∧
    (u.val = a + w → inB w a v ∨ v.val = a + 1 ∨ v.val = a + w + 1) := by
  have hraw :
      u.val ≠ v.val ∧ (
        (u.val ≤ a ∧ v.val ≤ a ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (a ≤ u.val ∧ u.val ≤ a + w + 1 ∧ a ≤ v.val ∧ v.val ≤ a + w + 1 ∧
          u.val ≤ v.val + (w - 1) ∧ v.val ≤ u.val + (w - 1)) ∨
        (a + w + 1 ≤ u.val ∧ u.val ≤ a + w + 1 + a ∧ a + w + 1 ≤ v.val ∧ v.val ≤ a + w + 1 + a ∧
          (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (a + w + 1 + a ≤ u.val ∧ a + w + 1 + a ≤ v.val)) := by
    simpa [F1, f1AdjBool] using hadj
  refine ⟨?_, ?_⟩
  · intro hu
    rcases hraw with ⟨hne, h1 | h2 | h3 | h4⟩
    · omega
    · simp only [inB]; omega
    · omega
    · omega
  · intro hu
    rcases hraw with ⟨hne, h1 | h2 | h3 | h4⟩
    · omega
    · simp only [inB]; omega
    · omega
    · omega

/-- Exact vertex corresponding to each of the 4 `C₄`-positions `{t0, t0+2, t1, t1+2}` of parity `p`. -/
private theorem inA_t_iff_c4 (w a p : Nat) (hw : 3 ≤ w) (_hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) :
    let v0 : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
    let v1 : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
    let v2 : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
    let v3 : Fin (f1N w a a) := ⟨a + w + 1, by unfold f1N; omega⟩
    (p = a % 2 →
      (inA w a hw Z a ↔ Z v0) ∧
      (inA w a hw Z (a + 2) ↔ Z v2) ∧
      (inA w a hw Z (3 * a + 6) ↔ Z v3) ∧
      (inA w a hw Z (3 * a + 8) ↔ Z v1)) ∧
    (p ≠ a % 2 →
      (inA w a hw Z (a + 1) ↔ Z v1) ∧
      (inA w a hw Z (a + 3) ↔ Z v3) ∧
      (inA w a hw Z (3 * a + 7) ↔ Z v2) ∧
      (inA w a hw Z (3 * a + 9) ↔ Z v0)) := by
  dsimp only
  have p0 : pathToF1 w a hw a (by omega) = ⟨a, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p1 : pathToF1 w a hw (a + 1) (by omega) = ⟨a + 1, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p2 : pathToF1 w a hw (a + 2) (by omega) = ⟨a + w, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p3 : pathToF1 w a hw (a + 3) (by omega) = ⟨a + w + 1, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p3' : pathToF1 w a hw (4 * a + 9 - (3 * a + 6)) (by omega) = ⟨a + w + 1, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p2' : pathToF1 w a hw (4 * a + 9 - (3 * a + 7)) (by omega) = ⟨a + w, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p1' : pathToF1 w a hw (4 * a + 9 - (3 * a + 8)) (by omega) = ⟨a + 1, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  have p0' : pathToF1 w a hw (4 * a + 9 - (3 * a + 9)) (by omega) = ⟨a, by unfold f1N; omega⟩ :=
    Fin.ext (by simp only [pathToF1_val]; split <;> omega)
  refine ⟨fun _ => ⟨?_, ?_, ?_, ?_⟩, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h1 : a ≤ 2 * a + 3 := by omega
    simp only [inA, h1, ↓reduceDIte, p0]
  · have h1 : a + 2 ≤ 2 * a + 3 := by omega
    simp only [inA, h1, ↓reduceDIte, p2]
  · have h1 : ¬ 3 * a + 6 ≤ 2 * a + 3 := by omega
    have h2 : ¬ 3 * a + 6 ≤ 2 * a + 5 := by omega
    have h3 : 3 * a + 6 ≤ 4 * a + 9 := by omega
    simp only [inA, h1, h2, h3, ↓reduceDIte, p3']
  · have h1 : ¬ 3 * a + 8 ≤ 2 * a + 3 := by omega
    have h2 : ¬ 3 * a + 8 ≤ 2 * a + 5 := by omega
    have h3 : 3 * a + 8 ≤ 4 * a + 9 := by omega
    simp only [inA, h1, h2, h3, ↓reduceDIte, p1']
  · have h1 : a + 1 ≤ 2 * a + 3 := by omega
    simp only [inA, h1, ↓reduceDIte, p1]
  · have h1 : a + 3 ≤ 2 * a + 3 := by omega
    simp only [inA, h1, ↓reduceDIte, p3]
  · have h1 : ¬ 3 * a + 7 ≤ 2 * a + 3 := by omega
    have h2 : ¬ 3 * a + 7 ≤ 2 * a + 5 := by omega
    have h3 : 3 * a + 7 ≤ 4 * a + 9 := by omega
    simp only [inA, h1, h2, h3, ↓reduceDIte, p2']
  · have h1 : ¬ 3 * a + 9 ≤ 2 * a + 3 := by omega
    have h2 : ¬ 3 * a + 9 ≤ 2 * a + 5 := by omega
    have h3 : 3 * a + 9 ≤ 4 * a + 9 := by omega
    simp only [inA, h1, h2, h3, ↓reduceDIte, p0']

/-- Unkilled helper for `state0_step` when every outside shot in `S` lies in `C₄`:
any block `[U, V]` avoiding `{a, a+1, a+2, a+3, 3a+6, 3a+7, 3a+8, 3a+9}` is completely unkilled! -/
private theorem hUnk_of_S_in_C4 (w a p : Nat) (hw : 3 ≤ w)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (hOnlyC4 : ∀ v, ¬ inB w a v → v ∈ S → inC4 w a v)
    (U V : Nat) (hUp : U % 2 = p) (hVN : V ≤ 4 * a + 9)
    (hBlk : HasBlk w a hw Z U V)
    (hAvoid : ∀ i, U ≤ i → i ≤ V → i % 2 = p →
      ¬ (a ≤ i ∧ i ≤ a + 3) ∧ ¬ (3 * a + 6 ≤ i ∧ i ≤ 3 * a + 9)) :
    ∀ i, U ≤ i → i ≤ V → i % 2 = p →
      (∀ h1 : i ≤ 2 * a + 3, pathToF1 w a hw i h1 ∉ S) ∧
      (2 * a + 4 ≤ i → i ≤ 2 * a + 5 → ∃ k, inK0 w a k ∧ Z k ∧ k ∉ S) ∧
      (∀ h3 : 2 * a + 6 ≤ i, pathToF1 w a hw (4 * a + 9 - i) (by omega) ∉ S) := by
  have hNot := c4_not_mem_S_of_not_C4 w a hw S hOnlyC4
  intro i hi1 hi2 hip
  have hAv := hAvoid i hi1 hi2 hip
  refine ⟨?_, ?_, ?_⟩
  · intro h1; exact hNot.1 i h1 (by omega)
  · intro h1 h2
    have hAi := hBlk i hi1 hi2 (by omega)
    have hn1 : ¬ i ≤ 2 * a + 3 := by omega
    simp only [inA, hn1, h2, ↓reduceDIte] at hAi
    rcases hAi with ⟨k, hk, hZk⟩
    exact ⟨k, hk, hZk, hNot.2 k hk⟩
  · intro h3
    exact hNot.1 (4 * a + 9 - i) (by omega) (by omega)

/-- Giant-block step when `HasBlk Z (t0 + 4) (t1 - 2)` and `C₄ ⊆ Z₁` and `S \ B ⊆ C₄`. -/
private theorem giant_block_of_mid (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (hOnlyC4 : ∀ v, ¬ inB w a v → v ∈ S → inC4 w a v)
    (hC4₁ : ∀ c, inC4 w a c → step (F1 w a a) Z S c)
    (hMid : let t0 := if p = a % 2 then a else a + 1;
            HasBlk w a hw Z (t0 + 4) (t0 + 2 * a + 4)) :
    let q := 1 - p
    let t0q := if q = a % 2 then a else a + 1
    HasBlk w a hw (step (F1 w a a) Z S) t0q (t0q + 2 * a + 8) := by
  dsimp only at hMid ⊢
  let t0 := if p = a % 2 then a else a + 1
  let q := 1 - p
  let t0q := if q = a % 2 then a else a + 1
  have hq : q < 2 := by dsimp [q]; omega
  have ht0p : t0 % 2 = p := by dsimp [t0]; split <;> omega
  have hUnk := hUnk_of_S_in_C4 w a p hw Z S hOnlyC4 (t0 + 4) (t0 + 2 * a + 4)
    (by omega) (by dsimp [t0]; split <;> omega) hMid
    (fun i hi1 hi2 _ => by dsimp [t0] at hi1 hi2; split at hi1 <;> split at hi2 <;> omega)
  have hStep := (hasBlk_step_clean w a p hw hp Z S (t0 + 4) (t0 + 2 * a + 4)
    (by omega) (by omega) (by omega) (by dsimp [t0]; split <;> omega) hMid hUnk).1
  have hne0 : ¬ t0 + 4 = 0 := by omega
  have hneN : ¬ t0 + 2 * a + 4 = 4 * a + 9 := by dsimp [t0]; split <;> omega
  simp only [hne0, hneN, ↓reduceIte] at hStep
  intro i hi1 hi2 hip
  change t0q ≤ i at hi1
  change i ≤ t0q + 2 * a + 8 at hi2
  change i % 2 = t0q % 2 at hip
  have hC4i : ∀ j, (j = t0q ∨ j = t0q + 2 ∨ j = t0q + 2 * a + 6 ∨ j = t0q + 2 * a + 8) →
      inA w a hw (step (F1 w a a) Z S) j :=
    fun j hj => c4_gives_inA w a q hw hq (step (F1 w a a) Z S) hC4₁ j hj
  by_cases hC : i = t0q ∨ i = t0q + 2 ∨ i = t0q + 2 * a + 6 ∨ i = t0q + 2 * a + 8
  · exact hC4i i hC
  · by_cases hpa : p = a % 2
    · have ht0_eq : t0 = a := by dsimp [t0]; simp [hpa]
      have ht0q_eq : t0q = a + 1 := by dsimp [t0q, q]; split <;> omega
      rw [ht0_eq] at hStep
      rw [ht0q_eq] at hi1 hi2 hip hC
      exact hStep i (by omega) (by omega) (by omega)
    · have ht0_eq : t0 = a + 1 := by dsimp [t0]; simp [hpa]
      have ht0q_eq : t0q = a := by dsimp [t0q, q]; split <;> omega
      rw [ht0_eq] at hStep
      rw [ht0q_eq] at hi1 hi2 hip hC
      exact hStep i (by omega) (by omega) (by omega)

/-- Pure-`Nat` arithmetic core for `state0_mask3_to_state1` (`ValidA` and `ValidB` cases). -/
private theorem mask3_validA_arith (a p L R t0 t0q : Nat) (ha : 1 ≤ a) (hp : p < 2)
    (ht0 : t0 = if p = a % 2 then a else a + 1)
    (ht0q : t0q = if 1 - p = a % 2 then a else a + 1)
    (hLp : L % 2 = p) (hRp : R % 2 = p) (hRN : R ≤ 4 * a + 9) (hLen : L + 2 * a + 4 ≤ R)
    (hRlt : R < t0 + 2 * a + 6) :
    L ≤ t0 ∧ t0 + 2 ≤ R ∧ R ≤ t0 + 2 * a + 4 ∧
      ((L = t0 ∧ R = t0 + 2 * a + 4) ∨
       (L + 2 ≤ t0 ∧ t0 + 4 ≤ R ∧ (a = 1 → p ≠ a % 2 → L = 0 → 6 ≤ R))) := by
  by_cases hpa : p = a % 2
  · have ht0' : t0 = a := by simp [ht0, hpa]
    have ht0q' : t0q = a + 1 := by rw [ht0q]; by_cases h : 1 - p = a % 2 <;> simp only [h, ↓reduceIte] <;> omega
    clear ht0 ht0q
    subst t0; subst t0q
    refine ⟨by omega, by omega, by omega, ?_⟩
    by_cases hEq : L = a
    · exact Or.inl ⟨hEq, by omega⟩
    · exact Or.inr ⟨by omega, by omega, fun _ hne _ => absurd hpa hne⟩
  · have ht0' : t0 = a + 1 := by simp [ht0, hpa]
    have ht0q' : t0q = a := by rw [ht0q]; by_cases h : 1 - p = a % 2 <;> simp only [h, ↓reduceIte] <;> omega
    clear ht0 ht0q
    subst t0; subst t0q
    refine ⟨by omega, by omega, by omega, ?_⟩
    by_cases hEq : L = a + 1
    · exact Or.inl ⟨hEq, by omega⟩
    · exact Or.inr ⟨by omega, by omega, fun ha1 _ hL0 => by omega⟩

private theorem mask3_validB_arith (a p L1 R1 L2 R2 t0 t0q : Nat) (ha : 1 ≤ a) (hp : p < 2)
    (ht0 : t0 = if p = a % 2 then a else a + 1)
    (ht0q : t0q = if 1 - p = a % 2 then a else a + 1)
    (hVB : ValidB a p L1 R1 L2 R2)
    (hAvoid1 : R1 < t0 + 2 * a + 6 ∨ t0 + 2 * a + 10 ≤ L1)
    (hAvoid2 : R2 < t0 + 2 * a + 6 ∨ t0 + 2 * a + 10 ≤ L2) :
    (L1 ≤ t0 ∧ t0 + 2 ≤ R1 ∧ R1 ≤ t0 + 2 * a + 4 ∧
      ((L1 = t0 ∧ R1 = t0 + 2 * a + 4) ∨
       (L1 + 2 ≤ t0 ∧ t0 + 4 ≤ R1 ∧ (a = 1 → p ≠ a % 2 → L1 = 0 → 6 ≤ R1)))) ∨
    (R1 + 2 = L2 ∧ L1 ≤ t0 ∧ t0 + 2 ≤ R2 ∧ R2 ≤ t0 + 2 * a + 4 ∧
      L1 + 2 ≤ t0 ∧ t0 + 4 ≤ R2 ∧ (a = 1 → p ≠ a % 2 → L1 = 0 → 6 ≤ R2)) := by
  rcases hVB with ⟨_, hL1p, hR1p, hL2p, hR2p, hLR1, hGap, hLR2, hR2N,
    hSing1, hSing2, hGapMax, hSpan, hRR, hLL, hProtL, hProtR⟩
  by_cases hpa : p = a % 2
  · have ht0' : t0 = a := by simp [ht0, hpa]
    have ht0q' : t0q = a + 1 := by rw [ht0q]; by_cases h : 1 - p = a % 2 <;> simp only [h, ↓reduceIte] <;> omega
    clear ht0 ht0q
    subst t0; subst t0q
    have hA1 : R1 < a + 2 * a + 6 := by rcases hAvoid1 with h | h; exact h; omega
    have hR1_le : R1 ≤ a + 2 * a + 4 := by omega
    by_cases hR1ge : a + 2 ≤ R1
    · left
      have hL1_le : L1 ≤ a := by
        rcases hAvoid2 with hA2 | hA2 <;> rcases hLL with hLL | hLL <;> omega
      refine ⟨hL1_le, hR1ge, hR1_le, ?_⟩
      by_cases hEq : L1 = a
      · have hR1_eq : R1 = a + 2 * a + 4 := by
          rcases hAvoid2 with hA2 | hA2 <;> rcases hRR with hRR | hRR <;> omega
        exact Or.inl ⟨hEq, hR1_eq⟩
      · have hR1_lo : a + 4 ≤ R1 := by
          rcases hAvoid2 with hA2 | hA2 <;> rcases hRR with hRR | hRR <;> omega
        exact Or.inr ⟨by omega, hR1_lo, fun _ hne _ => absurd hpa hne⟩
    · right
      have hA2 : R2 < a + 2 * a + 6 := by rcases hAvoid2 with h | h; exact h; omega
      have hRR' : 4 * a + 9 + 1 ≤ R1 + R2 := by rcases hRR with h | h; exact h; omega
      have hM : R1 + 2 = L2 := by rcases hProtL with h | h <;> rcases hLL with hLL | hLL <;> omega
      exact ⟨hM, by omega, by omega, by omega, by omega, by omega, fun _ hne _ => absurd hpa hne⟩
  · have ht0' : t0 = a + 1 := by simp [ht0, hpa]
    have ht0q' : t0q = a := by rw [ht0q]; by_cases h : 1 - p = a % 2 <;> simp only [h, ↓reduceIte] <;> omega
    clear ht0 ht0q
    subst t0; subst t0q
    have hA1 : R1 < a + 1 + 2 * a + 6 := by rcases hAvoid1 with h | h; exact h; omega
    have hR1_le : R1 ≤ a + 1 + 2 * a + 4 := by omega
    by_cases hR1ge : a + 1 + 2 ≤ R1
    · left
      have hL1_le : L1 ≤ a + 1 := by
        rcases hAvoid2 with hA2 | hA2 <;> rcases hLL with hLL | hLL <;> omega
      refine ⟨hL1_le, hR1ge, hR1_le, ?_⟩
      by_cases hEq : L1 = a + 1
      · have hR1_eq : R1 = a + 1 + 2 * a + 4 := by
          rcases hAvoid2 with hA2 | hA2 <;> rcases hRR with hRR | hRR <;> omega
        exact Or.inl ⟨hEq, hR1_eq⟩
      · have hR1_lo : a + 1 + 4 ≤ R1 := by
          rcases hAvoid2 with hA2 | hA2 <;> rcases hRR with hRR | hRR <;> omega
        have hR1_6 : a = 1 → p ≠ a % 2 → L1 = 0 → 6 ≤ R1 := by
          intro ha1 _ hL0
          rcases hAvoid2 with hA2 | hA2 <;> rcases hRR with hRR | hRR <;> omega
        exact Or.inr ⟨by omega, hR1_lo, hR1_6⟩
    · right
      have hA2 : R2 < a + 1 + 2 * a + 6 := by rcases hAvoid2 with h | h; exact h; omega
      have hRR' : 4 * a + 9 + 1 ≤ R1 + R2 := by rcases hRR with h | h; exact h; omega
      have hM : R1 + 2 = L2 := by rcases hProtL with h | h <;> rcases hLL with hLL | hLL <;> omega
      exact ⟨hM, by omega, by omega, by omega, by omega, by omega, fun ha1 _ hL0 => by omega⟩

/-- Factored `HasBlk` merge for `state0_mask3_to_state1` with opaque parameters to avoid `isDefEq` blowup. -/
private theorem state0_mask3_hasBlk_step (w a p L R t0 A1 : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (hOnlyC4 : ∀ v, ¬ inB w a v → v ∈ S → inC4 w a v)
    (hC4₁ : ∀ c, inC4 w a c → step (F1 w a a) Z S c)
    (hLp : L % 2 = p) (hRp : R % 2 = p) (ht0p : t0 % 2 = p)
    (ht0_lo : a ≤ t0) (ht0_hi : t0 ≤ a + 1)
    (hA1 : A1 = if L = 0 then 1 else L - 1) (hA1p : A1 % 2 = 1 - p)
    (hLlt : L + 2 ≤ t0) (hRlo : t0 + 4 ≤ R) (hRle : R ≤ t0 + 2 * a + 4)
    (hBlk : HasBlk w a hw Z L R) :
    HasBlk w a hw (step (F1 w a a) Z S) A1 (R + 1) := by
  have hBlkL : HasBlk w a hw Z L (t0 - 2) :=
    hasBlk_sub w a hw Z L R L (t0 - 2) (Nat.le_refl _) (by omega) rfl hBlk
  have hBlkR : HasBlk w a hw Z (t0 + 4) R :=
    hasBlk_sub w a hw Z L R (t0 + 4) R (by omega) (Nat.le_refl _) (by omega) hBlk
  have hUnkL := hUnk_of_S_in_C4 w a p hw Z S hOnlyC4 L (t0 - 2) hLp (by omega) hBlkL
    (fun i _ hi2 _ => by omega)
  have hUnkR := hUnk_of_S_in_C4 w a p hw Z S hOnlyC4 (t0 + 4) R (by omega) (by omega) hBlkR
    (fun i hi1 _ _ => by omega)
  have hStepL := (hasBlk_step_clean w a p hw hp Z S L (t0 - 2) hLp (by omega) (by omega)
    (by omega) hBlkL hUnkL).1
  have hStepR := (hasBlk_step_clean w a p hw hp Z S (t0 + 4) R (by omega) hRp
    hRlo (by omega) hBlkR hUnkR).1
  have hneN1 : ¬ t0 - 2 = 4 * a + 9 := by omega
  have hne02 : ¬ t0 + 4 = 0 := by omega
  have hneN2 : ¬ R = 4 * a + 9 := by omega
  simp only [hneN1, ↓reduceIte] at hStepL
  simp only [hne02, hneN2, ↓reduceIte] at hStepR
  have hStepL' : HasBlk w a hw (step (F1 w a a) Z S) A1 (t0 - 2 + 1) := hA1 ▸ hStepL
  intro i hi1 hi2 hip
  have hiq : i % 2 = 1 - p := hip.trans hA1p
  by_cases h1 : i ≤ t0 - 1
  · exact hStepL' i hi1 (by clear hBlk hBlkL hBlkR hUnkL hUnkR hStepL hStepL' hStepR hC4₁ hOnlyC4 hA1; omega) hip
  · by_cases h2 : t0 + 3 ≤ i
    · exact hStepR i (by clear hBlk hBlkL hBlkR hUnkL hUnkR hStepL hStepL' hStepR hC4₁ hOnlyC4 hA1; omega) hi2
        (by clear hBlk hBlkL hBlkR hUnkL hUnkR hStepL hStepL' hStepR hC4₁ hOnlyC4 hA1; omega)
    · have hi_eq : i = t0 + 1 := by
        clear hBlk hBlkL hBlkR hUnkL hUnkR hStepL hStepL' hStepR hC4₁ hOnlyC4 hA1; omega
      subst hi_eq
      apply c4_gives_inA w a (1 - p) hw (by omega) (step (F1 w a a) Z S) hC4₁ (t0 + 1)
      by_cases hpa : p = a % 2
      · have hqa : ¬ 1 - p = a % 2 := by omega
        have ht0eq : t0 = a := by omega
        simp only [hqa, ↓reduceIte, ht0eq]; exact Or.inl trivial
      · have hqa : 1 - p = a % 2 := by omega
        have ht0eq : t0 = a + 1 := by omega
        simp only [hqa, ↓reduceIte, ht0eq]; exact Or.inr (Or.inl trivial)

/-- Core `mask = 3` (`¬ inA Z t1 ∧ ¬ inA Z (t1 + 2)`) reduction to `State1` for parity `p`. -/
private theorem state0_mask3_to_state1 (w a p : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) (hp : p < 2)
    (b0 : Fin (f1N w a a)) (hb0 : inB w a b0)
    (Z : Fin (f1N w a a) → Prop) (S : List (Fin (f1N w a a)))
    (hBrest : ∀ b, inB w a b → b ≠ b0 → b ∈ S)
    (hB₁ : ∀ b, inB w a b → b ≠ b0 → step (F1 w a a) Z S b)
    (hC4₁ : ∀ c, inC4 w a c → step (F1 w a a) Z S c)
    (hOnlyC4 : ∀ v, ¬ inB w a v → v ∈ S → inC4 w a v)
    (hZ_in_S : ∀ c, inC4 w a c → Z c → c ∈ S)
    (u₁ u₂ : Fin (f1N w a a)) (hu₁₂ : ∀ v, ¬ inB w a v → v ∈ S → v = u₁ ∨ v = u₂)
    (hP : Pred2Blk w a hw Z p)
    (hnT1 : let t0 := if p = a % 2 then a else a + 1;
            ¬ inA w a hw Z (t0 + 2 * a + 6) ∧ ¬ inA w a hw Z (t0 + 2 * a + 8)) :
    State1 w a hw (step (F1 w a a) Z S) := by
  dsimp only at hnT1
  let t0 := if p = a % 2 then a else a + 1
  let q := 1 - p
  let t0q := if q = a % 2 then a else a + 1
  have ht0p : t0 % 2 = p := by dsimp [t0]; split <;> omega
  have hq : q < 2 := by dsimp [q]; omega
  -- Extract a single contiguous block `[L, R]` with `L ≤ t0`, `t0 + 2 ≤ R ≤ t0 + 2a + 4`,
  -- and either `L = t0 ∧ R = t0 + 2a + 4` (giant block) or `L ≤ t0 - 2` + `State1` bounds.
  have hBlkSpec : ∃ L R : Nat,
      L % 2 = p ∧ R % 2 = p ∧ L ≤ t0 ∧ t0 + 2 ≤ R ∧ R ≤ t0 + 2 * a + 4 ∧
      HasBlk w a hw Z L R ∧
      ((L = t0 ∧ R = t0 + 2 * a + 4) ∨
       (L + 2 ≤ t0 ∧ t0 + 4 ≤ R ∧ (a = 1 → p ≠ a % 2 → L = 0 → 6 ≤ R))) := by
    rcases hP with ⟨L, R, hVA, hBlk, _⟩ | ⟨L1, R1, L2, R2, hVB, hB1, hB2, _⟩
    · rcases hVA with ⟨_, hLp, hRp, hRN, hLen⟩
      have hRlt : R < t0 + 2 * a + 6 := Classical.byContradiction fun hge => by
        have hLle : L ≤ t0 + 2 * a + 6 := by dsimp [t0] at hge ⊢; split at hge <;> omega
        exact hnT1.1 (hBlk (t0 + 2 * a + 6) hLle (by omega) (by omega))
      have hA := mask3_validA_arith a p L R t0 t0q ha hp rfl rfl hLp hRp hRN hLen hRlt
      exact ⟨L, R, hLp, hRp, hA.1, hA.2.1, hA.2.2.1, hBlk, hA.2.2.2⟩
    · have hAvoid1 : R1 < t0 + 2 * a + 6 ∨ t0 + 2 * a + 10 ≤ L1 := Classical.byContradiction fun hc => by
        have h1' : t0 + 2 * a + 6 ≤ R1 := Classical.byContradiction fun h => hc (Or.inl (by omega))
        have h2' : L1 < t0 + 2 * a + 10 := Classical.byContradiction fun h => hc (Or.inr (by omega))
        have hL1p := hVB.2.1
        have hLR1 := hVB.2.2.2.2.2.1
        by_cases h1 : L1 ≤ t0 + 2 * a + 6
        · exact hnT1.1 (hB1 (t0 + 2 * a + 6) h1 h1' (by omega))
        · have h2 : L1 ≤ t0 + 2 * a + 8 := by omega
          by_cases h3 : t0 + 2 * a + 8 ≤ R1
          · exact hnT1.2 (hB1 (t0 + 2 * a + 8) h2 h3 (by omega))
          · omega
      have hAvoid2 : R2 < t0 + 2 * a + 6 ∨ t0 + 2 * a + 10 ≤ L2 := Classical.byContradiction fun hc => by
        have h1' : t0 + 2 * a + 6 ≤ R2 := Classical.byContradiction fun h => hc (Or.inl (by omega))
        have h2' : L2 < t0 + 2 * a + 10 := Classical.byContradiction fun h => hc (Or.inr (by omega))
        have hL2p := hVB.2.2.2.1
        have hLR2 := hVB.2.2.2.2.2.2.2.1
        by_cases h1 : L2 ≤ t0 + 2 * a + 6
        · exact hnT1.1 (hB2 (t0 + 2 * a + 6) h1 h1' (by omega))
        · have h2 : L2 ≤ t0 + 2 * a + 8 := by omega
          by_cases h3 : t0 + 2 * a + 8 ≤ R2
          · exact hnT1.2 (hB2 (t0 + 2 * a + 8) h2 h3 (by omega))
          · omega
      rcases mask3_validB_arith a p L1 R1 L2 R2 t0 t0q ha hp rfl rfl hVB hAvoid1 hAvoid2 with
        ⟨h1, h2, h3, h4⟩ | ⟨hM, h1, h2, h3, h4, h5, h6⟩
      · exact ⟨L1, R1, hVB.2.1, hVB.2.2.1, h1, h2, h3, hB1, h4⟩
      · exact ⟨L1, R2, hVB.2.1, hVB.2.2.2.2.1, h1, h2, h3,
          hasBlk_merge w a hw Z L1 R1 L2 R2
            (hVB.2.1.trans hVB.2.2.2.1.symm)
            (hVB.2.2.1.trans hVB.2.1.symm)
            (Nat.le_of_eq hM.symm) hB1 hB2, Or.inr ⟨h4, h5, h6⟩⟩
  rcases hBlkSpec with ⟨L, R, hLp, hRp, hLle, hRge, hRle, hBlk, hGiantOrInt⟩
  refine ⟨b0, p, hb0, hp, hB₁, hC4₁, ?_⟩
  by_cases hRgiant : R = t0 + 2 * a + 4
  · -- Giant Block `[t0q, t1q + 2]` (whenever `R = t0 + 2a + 4`, regardless of `L ≤ t0`)
    left
    have hMid : HasBlk w a hw Z (t0 + 4) (t0 + 2 * a + 4) :=
      hasBlk_sub w a hw Z L R (t0 + 4) (t0 + 2 * a + 4) (by omega) (by omega) (by omega) hBlk
    exact giant_block_of_mid w a p hw ha hp Z S hOnlyC4 hC4₁ hMid
  · -- Interior `mask = 3` (`R ≤ t0 + 2a + 2`): prove BOTH `s_miss` `Pred2Blk` AND `HasBlk Z₁ A1 (R + 1)`!
    rcases hGiantOrInt with ⟨_, hReq⟩ | ⟨hLlt, hRlo, hR6⟩
    · exact False.elim (hRgiant hReq)
    right
    -- 1. Prove `Z` hits `t0` and `t0 + 2`, hence the exact 2 vertices in `C₄ ∩ Z`!
    have hT0 : inA w a hw Z t0 := hBlk t0 hLle (by omega) (ht0p.trans hLp.symm)
    have hT02 : inA w a hw Z (t0 + 2) := hBlk (t0 + 2) (by omega) hRge (by omega)
    have hIff := inA_t_iff_c4 w a p hw hp Z
    let v0 : Fin (f1N w a a) := ⟨a, by unfold f1N; omega⟩
    let v1 : Fin (f1N w a a) := ⟨a + 1, by unfold f1N; omega⟩
    let v2 : Fin (f1N w a a) := ⟨a + w, by unfold f1N; omega⟩
    let v3 : Fin (f1N w a a) := ⟨a + w + 1, by unfold f1N; omega⟩
    refine ⟨?_, ?_⟩
    · -- `s_miss` `Pred2Blk` via 1-shot filtering `S' = b0 :: S.filter (· ≠ s_miss)`
      intro s_miss hMissSpec
      have hMiss_sub : ∃ s0 : Fin (f1N w a a),
          (∀ v, ¬ inB w a v → v ∈ S → v = s0 ∨ v = s_miss) ∧
          (∀ u, ¬ inB w a u → (F1 w a a).adj u s_miss = true → ¬ Z u) ∧
          (∀ v, ¬ inB w a v → ¬ inC4 w a v → (F1 w a a).adj s_miss v = false) := by
        rcases hMissSpec with ⟨hpa, hval⟩ | ⟨hpa, hval⟩
        · have hEq : s_miss = v2 := Fin.ext hval
          subst hEq
          have hI := hIff.1 hpa
          have hZv0 : Z v0 := hI.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hT0)
          have hZv2 : Z v2 := hI.2.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hT02)
          have hnZv3 : ¬ Z v3 := fun h => hnT1.1 (by
            have : t0 + 2 * a + 6 = 3 * a + 6 := by dsimp [t0]; simp [hpa]; omega
            rw [this]; exact hI.2.2.1.mpr h)
          have hnZv1 : ¬ Z v1 := fun h => hnT1.2 (by
            have : t0 + 2 * a + 8 = 3 * a + 8 := by dsimp [t0]; simp [hpa]; omega
            rw [this]; exact hI.2.2.2.mpr h)
          have hv0S : v0 ∈ S := hZ_in_S v0 (Or.inl rfl) hZv0
          have hv2S : v2 ∈ S := hZ_in_S v2 (Or.inr (Or.inr (Or.inl rfl))) hZv2
          refine ⟨v0, ?_, ?_, ?_⟩
          · intro v hv hm
            have hne : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
            have hnb0 : ¬ inB w a v0 := by simp only [inB, v0]; omega
            have hnb2 : ¬ inB w a v2 := by simp only [inB, v2]; omega
            rcases hu₁₂ v0 hnb0 hv0S with h1 | h1 <;> rcases hu₁₂ v2 hnb2 hv2S with h2 | h2
            · exact False.elim (hne (h1.trans h2.symm))
            · rcases hu₁₂ v hv hm with rfl | rfl; exact Or.inl h1.symm; exact Or.inr h2.symm
            · rcases hu₁₂ v hv hm with rfl | rfl; exact Or.inr h2.symm; exact Or.inl h1.symm
            · exact False.elim (hne (h1.trans h2.symm))
          · intro u hu hadj hZu
            have hadj' : (F1 w a a).adj v2 u = true := by rw [(F1 w a a).symm]; exact hadj
            rcases (adj_v1_v2_cases w a hw v2 u hadj').2 rfl with hB | h1 | h3
            · exact hu hB
            · exact hnZv1 ((Fin.ext h1 : u = v1) ▸ hZu)
            · exact hnZv3 ((Fin.ext h3 : u = v3) ▸ hZu)
          · intro v hnb hnc
            cases h : (F1 w a a).adj v2 v
            · rfl
            · exfalso
              rcases (adj_v1_v2_cases w a hw v2 v h).2 rfl with hB | h1 | h3
              · exact hnb hB
              · exact hnc (Or.inr (Or.inl h1))
              · exact hnc (Or.inr (Or.inr (Or.inr h3)))
        · have hEq : s_miss = v1 := Fin.ext hval
          subst hEq
          have hI := hIff.2 hpa
          have hZv1 : Z v1 := hI.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hT0)
          have hZv3 : Z v3 := hI.2.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hT02)
          have hnZv2 : ¬ Z v2 := fun h => hnT1.1 (by
            have : t0 + 2 * a + 6 = 3 * a + 7 := by dsimp [t0]; simp [hpa]; omega
            rw [this]; exact hI.2.2.1.mpr h)
          have hnZv0 : ¬ Z v0 := fun h => hnT1.2 (by
            have : t0 + 2 * a + 8 = 3 * a + 9 := by dsimp [t0]; simp [hpa]; omega
            rw [this]; exact hI.2.2.2.mpr h)
          have hv1S : v1 ∈ S := hZ_in_S v1 (Or.inr (Or.inl rfl)) hZv1
          have hv3S : v3 ∈ S := hZ_in_S v3 (Or.inr (Or.inr (Or.inr rfl))) hZv3
          refine ⟨v3, ?_, ?_, ?_⟩
          · intro v hv hm
            have hne : v3 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega
            have hnb1 : ¬ inB w a v1 := by simp only [inB, v1]; omega
            have hnb3 : ¬ inB w a v3 := by simp only [inB, v3]; omega
            rcases hu₁₂ v3 hnb3 hv3S with h1 | h1 <;> rcases hu₁₂ v1 hnb1 hv1S with h2 | h2
            · exact False.elim (hne (h1.trans h2.symm))
            · rcases hu₁₂ v hv hm with rfl | rfl; exact Or.inl h1.symm; exact Or.inr h2.symm
            · rcases hu₁₂ v hv hm with rfl | rfl; exact Or.inr h2.symm; exact Or.inl h1.symm
            · exact False.elim (hne (h1.trans h2.symm))
          · intro u hu hadj hZu
            have hadj' : (F1 w a a).adj v1 u = true := by rw [(F1 w a a).symm]; exact hadj
            rcases (adj_v1_v2_cases w a hw v1 u hadj').1 rfl with hB | h0 | h2
            · exact hu hB
            · exact hnZv0 ((Fin.ext h0 : u = v0) ▸ hZu)
            · exact hnZv2 ((Fin.ext h2 : u = v2) ▸ hZu)
          · intro v hnb hnc
            cases h : (F1 w a a).adj v1 v
            · rfl
            · exfalso
              rcases (adj_v1_v2_cases w a hw v1 v h).1 rfl with hB | h0 | h2
              · exact hnb hB
              · exact hnc (Or.inl h0)
              · exact hnc (Or.inr (Or.inr (Or.inl h2)))
      rcases hMiss_sub with ⟨s0, hS_pair, hNoAdjToMiss, hMissAdjOnlyBC4⟩
      let S' : List (Fin (f1N w a a)) := b0 :: S.filter (fun v => decide (v ≠ s_miss))
      have hB_in_S' : ∀ b, inB w a b → b ∈ S' := by
        intro b hb
        by_cases hbb0 : b = b0
        · subst hbb0; exact List.Mem.head _
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hBrest b hb hbb0, decide_eq_true (by
            intro hEq; subst hEq
            rcases hMissSpec with ⟨_, hv⟩ | ⟨_, hv⟩ <;> (simp only [inB] at hb; omega))⟩)
      have hS'_one : ∀ v, ¬ inB w a v → v ∈ S' → v = s0 := by
        intro v hv hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact False.elim (hv hb0)
        · rw [List.mem_filter] at hm'
          have hne : v ≠ s_miss := of_decide_eq_true hm'.2
          rcases hS_pair v hv hm'.1 with rfl | rfl
          · rfl
          · exact False.elim (hne rfl)
      have hP' : Pred2Blk w a hw (step (F1 w a a) Z S') q :=
        lemma2_pred2blk_step1 w a p hw Z S' s0 hS'_one hP
      refine pred2Blk_mono_nonB w a q hw ?_ hP'
      intro v hv ⟨u, hZu, huS', hadj⟩
      have huNotB : ¬ inB w a u := fun hB => huS' (hB_in_S' u hB)
      have hvNeMiss : v ≠ s_miss := by
        intro hEq; subst hEq
        exact hNoAdjToMiss u huNotB hadj hZu
      refine ⟨?_, hvNeMiss⟩
      by_cases hvc4 : inC4 w a v
      · exact hC4₁ v hvc4
      · refine ⟨u, hZu, ?_, hadj⟩
        intro huS
        have huNeMiss : u ≠ s_miss := by
          intro hEq; subst hEq
          have := hMissAdjOnlyBC4 v hv hvc4
          rw [this] at hadj; cases hadj
        exact huS' (List.Mem.tail _ (List.mem_filter.mpr ⟨huS, decide_eq_true huNeMiss⟩))
    · -- `HasBlk (step Z S) A1 (R + 1)` with `A1 = if L = 0 then 1 else L - 1`
      clear hP hBrest hB₁ hZ_in_S hu₁₂ hnT1 hT0 hT02 hIff v0 v1 v2 v3
      let A1 := if L = 0 then 1 else L - 1
      have ht0_lo : a ≤ t0 := by dsimp [t0]; by_cases h : p = a % 2 <;> simp only [h, ↓reduceIte] <;> omega
      have ht0_hi : t0 ≤ a + 1 := by dsimp [t0]; by_cases h : p = a % 2 <;> simp only [h, ↓reduceIte] <;> omega
      have ht0q_sum : t0 + t0q = 2 * a + 1 := by
        dsimp [t0, t0q, q]
        split <;> split <;> omega
      have hA1p : A1 % 2 = 1 - p := by
        dsimp [A1]; by_cases h0 : L = 0 <;> simp only [h0, ↓reduceIte] <;> omega
      refine ⟨A1, R, hA1p, hRp, ?_, ?_, ?_, ?_, ?_⟩
      · intro hpa
        have ht0_eq : t0 = a := by dsimp [t0]; simp only [hpa, ↓reduceIte]
        have hqa : ¬ 1 - p = a % 2 := by omega
        show A1 < if 1 - p = a % 2 then a else a + 1
        simp only [hqa, ↓reduceIte]
        dsimp [A1]; by_cases h0 : L = 0 <;> simp only [h0, ↓reduceIte] <;> omega
      · intro hpa
        have ht0_eq : t0 = a + 1 := by dsimp [t0]; simp only [hpa, ↓reduceIte]
        have hqa : 1 - p = a % 2 := by omega
        show A1 < (if 1 - p = a % 2 then a else a + 1) ∨ (a = 1 ∧ A1 = 1 ∧ 6 ≤ R)
        simp only [hqa, ↓reduceIte]
        by_cases hLt : A1 < a
        · exact Or.inl hLt
        · right
          have hL0 : L = 0 := by
            by_cases h0 : L = 0
            · exact h0
            · dsimp [A1] at hLt; simp only [h0, ↓reduceIte] at hLt; omega
          have ha1 : a = 1 := by
            dsimp [A1] at hLt; simp only [hL0, ↓reduceIte] at hLt; omega
          exact ⟨ha1, by dsimp [A1]; simp only [hL0, ↓reduceIte], hR6 ha1 hpa hL0⟩
      · show t0q + 3 ≤ R; omega
      · show R < t0q + 2 * a + 5; omega
      · exact state0_mask3_hasBlk_step w a p L R t0 A1 hw ha hp Z S hOnlyC4 hC4₁
          hLp hRp ht0p ht0_lo ht0_hi rfl hA1p hLlt hRlo hRle hBlk

/-- **State0 → State0 ∨ State1:** Every `(w - 1)`-shot from `State0` stays in `State0 ∨ State1`. -/
theorem state0_step (w a : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a)
    (Z : Fin (f1N w a a) → Prop) (hSt0 : State0 w a hw Z)
    (S : List (Fin (f1N w a a))) (hS : S.length ≤ w - 1) :
    State0 w a hw (step (F1 w a a) Z S) ∨ State1 w a hw (step (F1 w a a) Z S) := by
  rcases hSt0 with ⟨hCore, p, hP⟩
  by_cases hBall : ∀ b, inB w a b → b ∈ S
  · -- All of `B` is shot: at most 1 shot outside `B`, so `HasTwoC4` keeps `CoreB` and Lemma 2 keeps `Pred2Blk`!
    rcases subset_B_le_one_outside w a hw S hS hBall with ⟨s0, hs0⟩
    rcases lemma1_pred2blk_c4_two w a p hw Z hP with ⟨u₁, u₂, hu₁, hu₂, hne, hZu₁, hZu₂⟩
    have hCore' : CoreB w a (step (F1 w a a) Z S) := by
      by_cases h1 : u₁ ∈ S
      · have heq1 : u₁ = s0 := hs0 u₁ (by simp only [inB, inC4] at hu₁ ⊢; omega) h1
        have h2 : u₂ ∉ S := fun hm =>
          hne (heq1.trans (hs0 u₂ (by simp only [inB, inC4] at hu₂ ⊢; omega) hm).symm)
        exact coreB_of_surviving_C4 w a hw Z S u₂ hu₂ hZu₂ h2
      · exact coreB_of_surviving_C4 w a hw Z S u₁ hu₁ hZu₁ h1
    exact Or.inl ⟨hCore', 1 - p, lemma2_pred2blk_step1 w a p hw Z S s0 hs0 hP⟩
  · -- Some `b0 ∈ B` is NOT shot: `b0` infects `B \ {b0}` and all of `C₄`!
    have hex : ∃ b0, inB w a b0 ∧ b0 ∉ S :=
      Classical.byContradiction fun h => hBall fun b hb =>
        Classical.byContradiction fun hns => h ⟨b, hb, hns⟩
    rcases hex with ⟨b0, hb0, hb0S⟩
    have hInf := b0_infects_core w a hw Z S b0 hb0 (hCore b0 hb0) hb0S
    by_cases hBrest : ∀ b, inB w a b → b ≠ b0 → b ∈ S
    · -- Check if any `c ∈ C₄ ∩ Z` escapes `S`: if so, `CoreB` resets -> `State0`!
      by_cases hAllC4Z : ∀ c, inC4 w a c → Z c → c ∈ S
      · -- Every `c ∈ C₄ ∩ Z` is in `S`, AND `HasTwoC4` gives 2 distinct `u₁, u₂ ∈ C₄ ∩ Z`,
        -- saturating the 2 outside-`B` shots!
        rcases subset_B_minus_one_le_two_outside w a hw b0 hb0 S hS hBrest with ⟨s1, s2, hs12⟩
        rcases lemma1_pred2blk_c4_two w a p hw Z hP with ⟨u₁, u₂, hu₁, hu₂, hne, hZu₁, hZu₂⟩
        have hu₁S : u₁ ∈ S := hAllC4Z u₁ hu₁ hZu₁
        have hu₂S : u₂ ∈ S := hAllC4Z u₂ hu₂ hZu₂
        have hu₁₂ : ∀ v, ¬ inB w a v → v ∈ S → v = u₁ ∨ v = u₂ := by
          intro v hv hm
          have hnb1 : ¬ inB w a u₁ := by simp only [inB, inC4] at hu₁ ⊢; omega
          have hnb2 : ¬ inB w a u₂ := by simp only [inB, inC4] at hu₂ ⊢; omega
          rcases hs12 u₁ hnb1 hu₁S with h1 | h1 <;> rcases hs12 u₂ hnb2 hu₂S with h2 | h2
          · exact False.elim (hne (h1.trans h2.symm))
          · rcases hs12 v hv hm with rfl | rfl; exact Or.inl h1.symm; exact Or.inr h2.symm
          · rcases hs12 v hv hm with rfl | rfl; exact Or.inr h2.symm; exact Or.inl h1.symm
          · exact False.elim (hne (h1.trans h2.symm))
        have hOnlyC4 : ∀ v, ¬ inB w a v → v ∈ S → inC4 w a v := fun v hv hm => by
          rcases hu₁₂ v hv hm with rfl | rfl; exact hu₁; exact hu₂
        have hp : p < 2 := by rcases hP with ⟨_, _, hVA, _, _⟩ | ⟨_, _, _, _, hVB, _, _, _⟩; exact hVA.1; exact hVB.1
        let t0 := if p = a % 2 then a else a + 1
        -- At most 2 of `{t0, t0+2, t1, t1+2}` can be in `inA Z`!
        have hNoThree : ∀ (c1 c2 c3 : Fin (f1N w a a)),
            inC4 w a c1 → inC4 w a c2 → inC4 w a c3 →
            c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 → Z c1 → Z c2 → Z c3 → False := by
          intro c1 c2 c3 hc1 hc2 hc3 h12 h13 h23 hz1 hz2 hz3
          have hnb1 : ¬ inB w a c1 := by simp only [inB, inC4] at hc1 ⊢; omega
          have hnb2 : ¬ inB w a c2 := by simp only [inB, inC4] at hc2 ⊢; omega
          have hnb3 : ¬ inB w a c3 := by simp only [inB, inC4] at hc3 ⊢; omega
          rcases hu₁₂ c1 hnb1 (hAllC4Z c1 hc1 hz1) with rfl | rfl <;>
          rcases hu₁₂ c2 hnb2 (hAllC4Z c2 hc2 hz2) with h2 | h2 <;>
          rcases hu₁₂ c3 hnb3 (hAllC4Z c3 hc3 hz3) with h3 | h3 <;>
          first | exact h12 h2.symm | exact h13 h3.symm | exact h23 (h2.trans h3.symm)
        have hIff := inA_t_iff_c4 w a p hw hp Z
        -- Case split on whether `t1` or `t1 + 2` is in `inA Z`:
        by_cases hT1_none : ¬ inA w a hw Z (t0 + 2 * a + 6) ∧ ¬ inA w a hw Z (t0 + 2 * a + 8)
        · exact Or.inr (state0_mask3_to_state1 w a p hw ha hp b0 hb0 Z S hBrest hInf.1 hInf.2
            hOnlyC4 hAllC4Z u₁ u₂ hu₁₂ hP hT1_none)
        · by_cases hT0_none : ¬ inA w a hw Z t0 ∧ ¬ inA w a hw Z (t0 + 2)
          · -- Reflect `p ↦ 1 - p` so `{t1, t1+2}` maps to `{t0', t0'+2}`!
            have hP' := pred2Blk_reflect w a p hw Z hP
            have hp' : 1 - p < 2 := by omega
            have hnT1' : let t0' := if 1 - p = a % 2 then a else a + 1;
                ¬ inA w a hw Z (t0' + 2 * a + 6) ∧ ¬ inA w a hw Z (t0' + 2 * a + 8) := by
              dsimp only
              have h1 : 4 * a + 9 - ((if 1 - p = a % 2 then a else a + 1) + 2 * a + 6) = t0 + 2 := by
                dsimp [t0]; split <;> split <;> omega
              have h2 : 4 * a + 9 - ((if 1 - p = a % 2 then a else a + 1) + 2 * a + 8) = t0 := by
                dsimp [t0]; split <;> split <;> omega
              refine ⟨fun h => hT0_none.2 ?_, fun h => hT0_none.1 ?_⟩
              · rw [← h1]; exact (inA_reflect w a hw Z _ (by split <;> omega)).2 h
              · rw [← h2]; exact (inA_reflect w a hw Z _ (by split <;> omega)).2 h
            exact Or.inr (state0_mask3_to_state1 w a (1 - p) hw ha hp' b0 hb0 Z S hBrest hInf.1 hInf.2
              hOnlyC4 hAllC4Z u₁ u₂ hu₁₂ hP' hnT1')
          · -- Both `{t0, t0+2}` and `{t1, t1+2}` have at least 1 hit -> by `hNoThree`, EXACTLY 1 hit in each!
            have hEx0 : inA w a hw Z t0 ∨ inA w a hw Z (t0 + 2) :=
              Classical.byContradiction fun h => hT0_none ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
            have hEx1 : inA w a hw Z (t0 + 2 * a + 6) ∨ inA w a hw Z (t0 + 2 * a + 8) :=
              Classical.byContradiction fun h => hT1_none ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
            -- Since at most 2 of the 4 indices hold, prove `¬ inA Z t0 ∧ ¬ inA Z (t1 + 2)` or contradiction!
            have hNotBoth0 : ¬ (inA w a hw Z t0 ∧ inA w a hw Z (t0 + 2)) := by
              rintro ⟨hA0, hA1⟩
              by_cases hpa : p = a % 2
              · have hI := hIff.1 hpa
                have hz0 := hI.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA0)
                have hz2 := hI.2.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA1)
                rcases hEx1 with hA2 | hA3
                · have hz3 := hI.2.2.1.mp (by have : t0 + 2 * a + 6 = 3 * a + 6 := by dsimp [t0]; simp [hpa]; omega
                                              rwa [← this])
                  exact hNoThree _ _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz0 hz2 hz3
                · have hz1 := hI.2.2.2.mp (by have : t0 + 2 * a + 8 = 3 * a + 8 := by dsimp [t0]; simp [hpa]; omega
                                              rwa [← this])
                  exact hNoThree _ _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz0 hz2 hz1
              · have hI := hIff.2 hpa
                have hz1 := hI.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA0)
                have hz3 := hI.2.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA1)
                rcases hEx1 with hA2 | hA3
                · have hz2 := hI.2.2.1.mp (by have : t0 + 2 * a + 6 = 3 * a + 7 := by dsimp [t0]; simp [hpa]; omega
                                              rwa [← this])
                  exact hNoThree _ _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz1 hz3 hz2
                · have hz0 := hI.2.2.2.mp (by have : t0 + 2 * a + 8 = 3 * a + 9 := by dsimp [t0]; simp [hpa]; omega
                                              rwa [← this])
                  exact hNoThree _ _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inl rfl)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz1 hz3 hz0
            have hNotBoth1 : ¬ (inA w a hw Z (t0 + 2 * a + 6) ∧ inA w a hw Z (t0 + 2 * a + 8)) := by
              rintro ⟨hA2, hA3⟩
              by_cases hpa : p = a % 2
              · have hI := hIff.1 hpa
                have hz3 := hI.2.2.1.mp (by have : t0 + 2 * a + 6 = 3 * a + 6 := by dsimp [t0]; simp [hpa]; omega
                                            rwa [← this])
                have hz1 := hI.2.2.2.mp (by have : t0 + 2 * a + 8 = 3 * a + 8 := by dsimp [t0]; simp [hpa]; omega
                                            rwa [← this])
                rcases hEx0 with hA0 | hA1
                · have hz0 := hI.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA0)
                  exact hNoThree _ _ _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (Or.inl rfl)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz3 hz1 hz0
                · have hz2 := hI.2.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA1)
                  exact hNoThree _ _ _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz3 hz1 hz2
              · have hI := hIff.2 hpa
                have hz2 := hI.2.2.1.mp (by have : t0 + 2 * a + 6 = 3 * a + 7 := by dsimp [t0]; simp [hpa]; omega
                                            rwa [← this])
                have hz0 := hI.2.2.2.mp (by have : t0 + 2 * a + 8 = 3 * a + 9 := by dsimp [t0]; simp [hpa]; omega
                                            rwa [← this])
                rcases hEx0 with hA0 | hA1
                · have hz1 := hI.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA0)
                  exact hNoThree _ _ _ (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inl rfl))
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz2 hz0 hz1
                · have hz3 := hI.2.1.mp (by simpa only [t0, hpa, ↓reduceIte] using hA1)
                  exact hNoThree _ _ _ (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                    (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hz2 hz0 hz3
            -- Only `mask = 6` (`HasBlk Z (t0 + 4) (t0 + 2a + 4)`) can survive `ValidA`/`ValidB`!
            have hMid : HasBlk w a hw Z (t0 + 4) (t0 + 2 * a + 4) := by
              have ht0p : t0 % 2 = p := by dsimp [t0]; split <;> omega
              have ht0_lo : a ≤ t0 := by dsimp [t0]; split <;> omega
              have ht0_hi : t0 ≤ a + 1 := by dsimp [t0]; split <;> omega
              rcases hP with ⟨L, R, hVA, hBlk, _⟩ | ⟨L1, R1, L2, R2, hVB, hB1, hB2, _⟩
              · rcases hVA with ⟨_, hLp, hRp, hRN, hLen⟩
                by_cases h1 : L ≤ t0
                · exfalso
                  have hRge : t0 + 2 ≤ R := by omega
                  exact hNotBoth0 ⟨hBlk t0 h1 (by omega) (by omega), hBlk (t0 + 2) (by omega) hRge (by omega)⟩
                · by_cases h2 : t0 + 2 * a + 8 ≤ R
                  · exfalso
                    have hLle : L ≤ t0 + 2 * a + 6 := by omega
                    exact hNotBoth1 ⟨hBlk (t0 + 2 * a + 6) hLle (by omega) (by omega),
                      hBlk (t0 + 2 * a + 8) (by omega) h2 (by omega)⟩
                  · exact hasBlk_sub w a hw Z L R (t0 + 4) (t0 + 2 * a + 4) (by omega) (by omega) (by omega) hBlk
              · rcases hVB with ⟨_, hL1p, hR1p, hL2p, hR2p, hLR1, hGap, hLR2, hR2N,
                  hSing1, hSing2, hGapMax, hSpan, hRR, hLL, hProtL, hProtR⟩
                -- Neither `[L1, R1]` nor `[L2, R2]` can contain BOTH `t0, t0+2` or BOTH `t1, t1+2`.
                have hnB1_0 : t0 < L1 ∨ R1 < t0 + 2 := by
                  by_cases h1 : L1 ≤ t0
                  · exact Or.inr (Classical.byContradiction fun h2 =>
                      hNotBoth0 ⟨hB1 t0 h1 (by omega) (by omega), hB1 (t0 + 2) (by omega) (by omega) (by omega)⟩)
                  · exact Or.inl (by omega)
                have hnB2_0 : t0 < L2 ∨ R2 < t0 + 2 := by
                  by_cases h1 : L2 ≤ t0
                  · exact Or.inr (Classical.byContradiction fun h2 =>
                      hNotBoth0 ⟨hB2 t0 h1 (by omega) (by omega), hB2 (t0 + 2) (by omega) (by omega) (by omega)⟩)
                  · exact Or.inl (by omega)
                have hnB1_1 : t0 + 2 * a + 6 < L1 ∨ R1 < t0 + 2 * a + 8 := by
                  by_cases h1 : L1 ≤ t0 + 2 * a + 6
                  · exact Or.inr (Classical.byContradiction fun h2 =>
                      hNotBoth1 ⟨hB1 (t0 + 2 * a + 6) h1 (by omega) (by omega), hB1 (t0 + 2 * a + 8) (by omega) (by omega) (by omega)⟩)
                  · exact Or.inl (by omega)
                have hnB2_1 : t0 + 2 * a + 6 < L2 ∨ R2 < t0 + 2 * a + 8 := by
                  by_cases h1 : L2 ≤ t0 + 2 * a + 6
                  · exact Or.inr (Classical.byContradiction fun h2 =>
                      hNotBoth1 ⟨hB2 (t0 + 2 * a + 6) h1 (by omega) (by omega), hB2 (t0 + 2 * a + 8) (by omega) (by omega) (by omega)⟩)
                  · exact Or.inl (by omega)
                by_cases hIn1 : L1 ≤ t0 + 4 ∧ t0 + 2 * a + 4 ≤ R1
                · exact hasBlk_sub w a hw Z L1 R1 (t0 + 4) (t0 + 2 * a + 4) hIn1.1 hIn1.2 (by omega) hB1
                · by_cases hIn2 : L2 ≤ t0 + 4 ∧ t0 + 2 * a + 4 ≤ R2
                  · exact hasBlk_sub w a hw Z L2 R2 (t0 + 4) (t0 + 2 * a + 4) hIn2.1 hIn2.2 (by omega) hB2
                  · exfalso
                    have hN1 : t0 + 4 < L1 ∨ R1 < t0 + 2 * a + 4 := by
                      by_cases h : L1 ≤ t0 + 4
                      · exact Or.inr (Classical.byContradiction fun h2 => hIn1 ⟨h, by omega⟩)
                      · exact Or.inl (by omega)
                    have hN2 : t0 + 4 < L2 ∨ R2 < t0 + 2 * a + 4 := by
                      by_cases h : L2 ≤ t0 + 4
                      · exact Or.inr (Classical.byContradiction fun h2 => hIn2 ⟨h, by omega⟩)
                      · exact Or.inl (by omega)
                    clear hB1 hB2 hNotBoth0 hNotBoth1 hEx0 hEx1 hNoThree hIff hInf hCore hOnlyC4 hAllC4Z hu₁₂ hBrest hT0_none hT1_none hIn1 hIn2
                    rcases hnB1_0 with h1 | h1 <;> rcases hnB2_1 with h2 | h2 <;>
                      rcases hN1 with h3 | h3 <;> rcases hN2 with h4 | h4 <;>
                      rcases hRR with hRR | hRR <;> rcases hLL with hLL | hLL <;> omega
            exact Or.inr ⟨b0, p, hb0, hp, hInf.1, hInf.2, Or.inl (giant_block_of_mid w a p hw ha hp Z S hOnlyC4 hInf.2 hMid)⟩
      · -- Some `c ∈ C₄ ∩ Z` is NOT in `S`, so `c` infects all of `B` -> `CoreB` + `C₄` -> `State0`!
        have hexC : ∃ c, inC4 w a c ∧ Z c ∧ c ∉ S :=
          Classical.byContradiction fun h => hAllC4Z fun c hc hZc =>
            Classical.byContradiction fun hns => h ⟨c, hc, hZc, hns⟩
        rcases hexC with ⟨c, hc, hZc, hcS⟩
        exact Or.inl ⟨coreB_of_surviving_C4 w a hw Z S c hc hZc hcS, 0, lemma0_c4_pred2blk w a hw _ hInf.2⟩
    · -- Another `b1 ∈ B \ {b0}` is NOT in `S`, so `b1` infects `b0` -> `CoreB` + `C₄` -> `State0`!
      have hex2 : ∃ b1, inB w a b1 ∧ b1 ≠ b0 ∧ b1 ∉ S :=
        Classical.byContradiction fun h => hBrest fun b hb hne =>
          Classical.byContradiction fun hns => h ⟨b, hb, hne, hns⟩
      rcases hex2 with ⟨b1, hb1, hne, hb1S⟩
      have hCore' : CoreB w a (step (F1 w a a) Z S) := by
        intro b hb
        by_cases hbb0 : b = b0
        · subst hbb0
          exact ⟨b1, hCore b1 hb1, hb1S, B_adj_core w a hw b1 b hb1 (by simp only [inB, inCore] at hb ⊢; omega) hne⟩
        · exact hInf.1 b hb hbb0
      exact Or.inl ⟨hCore', 0, lemma0_c4_pred2blk w a hw _ hInf.2⟩

/-- **Main Diagonal Losing Theorem (`a ≥ 1`, all `ω ≥ 3`):**
`ω - 1` hunters can NEVER capture the rabbit on `F₁(ω; a, a)`. -/
theorem F1_diag_not_wins (w a : Nat) (hw : 3 ≤ w) (ha : 1 ≤ a) :
    ¬ Wins (F1 w a a) (w - 1) := by
  apply not_wins_of_invariant (F1 w a a) (w - 1) (Inv3 w a hw)
  · -- Initial state `fun _ => True` satisfies `State0`
    exact Or.inl ⟨fun _ _ => trivial, 0, lemma0_c4_pred2blk w a hw _ (fun _ _ => trivial)⟩
  · -- Step preservation of `Inv3`
    intro Z S hInv hS
    rcases hInv with h0 | h1 | h2
    · rcases state0_step w a hw ha Z h0 S hS with h0' | h1'
      · exact Or.inl h0'
      · exact Or.inr (Or.inl h1')
    · rcases state1_step w a hw ha Z h1 S hS with h0' | h2'
      · exact Or.inl h0'
      · exact Or.inr (Or.inr h2')
    · exact Or.inl (state2_step w a hw Z h2 S hS)
  · -- Non-emptiness of `Inv3`
    intro Z hInv
    rcases hInv with ⟨hCore, _⟩ | ⟨_, _, _, _, _, hC4, _⟩ | ⟨hCore, _⟩
    · refine ⟨⟨a + 2, by unfold f1N; omega⟩, hCore _ ?_⟩
      simp only [inB]; omega
    · exact ⟨⟨a, by unfold f1N; omega⟩, hC4 _ (Or.inl rfl)⟩
    · refine ⟨⟨a + 2, by unfold f1N; omega⟩, hCore _ ?_⟩
      simp only [inB]; omega


end F1Diag

/-! ## Section 6: Subgraph Monotonicity, Sharp `F₁` Characterization, and No Finite Forbidden Subgraphs -/

def findPreimage {m n : Nat} (f : Fin m → Fin n) (y : Fin n) : Option (Fin m) :=
  (List.finRange m).find? (fun x => decide (f x = y))

theorem findPreimage_of_inj {m n : Nat} (f : Fin m → Fin n)
    (hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) (x : Fin m) :
    findPreimage f (f x) = some x := by
  unfold findPreimage
  cases h : (List.finRange m).find? (fun z => decide (f z = f x)) with
  | none =>
    have hnone := List.find?_eq_none.mp h x (List.mem_finRange x)
    simp at hnone
  | some z =>
    have hz : f z = f x := of_decide_eq_true (List.find?_some (p := fun z => decide (f z = f x)) h)
    rw [hinj z x hz]

theorem length_filterMap_le {α β : Type} (g : α → Option β) (l : List α) :
    (l.filterMap g).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.filterMap_cons]
    cases g a with
    | none => exact Nat.le_trans ih (Nat.le_succ _)
    | some b => exact Nat.succ_le_succ ih

theorem wins_of_subgraph_embedding {m n k : Nat} (H : SGraph m) (G : SGraph n)
    (f : Fin m → Fin n)
    (hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂)
    (hadj : ∀ u v, H.adj u v = true → G.adj (f u) (f v) = true)
    (hWin : Wins G k) :
    Wins H k := by
  rcases hWin with ⟨strat, hlen, hclear⟩
  let pullShot : List (Fin n) → List (Fin m) := fun S => S.filterMap (findPreimage f)
  refine ⟨strat.map pullShot, ?_, ?_⟩
  · intro S' hS'
    rcases List.mem_map.mp hS' with ⟨S, hSm, rfl⟩
    exact Nat.le_trans (length_filterMap_le (findPreimage f) S) (hlen S hSm)
  · have hPull : ∀ (st : List (List (Fin n))) (ZH : Fin m → Prop) (ZG : Fin n → Prop),
        (∀ x, ZH x → ZG (f x)) →
        ∀ x, run H ZH (st.map pullShot) x → run G ZG st (f x) := by
      intro st
      induction st with
      | nil => intro ZH ZG hsub x hx; exact hsub x hx
      | cons S rest ih =>
        intro ZH ZG hsub
        apply ih
        intro v ⟨u, huH, huNotPull, hHuv⟩
        refine ⟨f u, hsub u huH, ?_, hadj u v hHuv⟩
        intro hfuS
        apply huNotPull
        rw [List.mem_filterMap]
        exact ⟨f u, hfuS, findPreimage_of_inj f hinj u⟩
    intro x hx
    exact hclear (f x) (hPull strat (fun _ => True) (fun _ => True) (fun _ _ => trivial) x hx)

theorem wins_of_disconnected_cover {m n1 n2 k : Nat}
    (H : SGraph m) (G1 : SGraph n1) (G2 : SGraph n2)
    (side : Fin m → Bool)
    (hDisconn : ∀ u v, H.adj u v = true → side u = side v)
    (f1 : Fin m → Fin n1) (f2 : Fin m → Fin n2)
    (hinj1 : ∀ x₁ x₂, side x₁ = true → side x₂ = true → f1 x₁ = f1 x₂ → x₁ = x₂)
    (hinj2 : ∀ x₁ x₂, side x₁ = false → side x₂ = false → f2 x₁ = f2 x₂ → x₁ = x₂)
    (hadj1 : ∀ u v, side u = true → side v = true → H.adj u v = true → G1.adj (f1 u) (f1 v) = true)
    (hadj2 : ∀ u v, side u = false → side v = false → H.adj u v = true → G2.adj (f2 u) (f2 v) = true)
    (hWin1 : Wins G1 k) (hWin2 : Wins G2 k) :
    Wins H k := by
  rcases hWin1 with ⟨st1, hlen1, hcl1⟩
  rcases hWin2 with ⟨st2, hlen2, hcl2⟩
  let pre1 : Fin n1 → Option (Fin m) := fun y => (List.finRange m).find? (fun x => side x && decide (f1 x = y))
  let pre2 : Fin n2 → Option (Fin m) := fun y => (List.finRange m).find? (fun x => !side x && decide (f2 x = y))
  have hpre1 : ∀ x, side x = true → pre1 (f1 x) = some x := by
    intro x hx
    unfold pre1
    cases h : (List.finRange m).find? (fun z => side z && decide (f1 z = f1 x)) with
    | none =>
      have hnone := List.find?_eq_none.mp h x (List.mem_finRange x)
      simp [hx] at hnone
    | some z =>
      have hz := List.find?_some (p := fun z => side z && decide (f1 z = f1 x)) h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      rw [hinj1 z x hz.1 hx hz.2]
  have hpre2 : ∀ x, side x = false → pre2 (f2 x) = some x := by
    intro x hx
    unfold pre2
    cases h : (List.finRange m).find? (fun z => !side z && decide (f2 z = f2 x)) with
    | none =>
      have hnone := List.find?_eq_none.mp h x (List.mem_finRange x)
      simp [hx] at hnone
    | some z =>
      have hz := List.find?_some (p := fun z => !side z && decide (f2 z = f2 x)) h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hz
      rw [hinj2 z x hz.1 hx hz.2]
  let st1' := st1.map (fun S => S.filterMap pre1)
  let st2' := st2.map (fun S => S.filterMap pre2)
  refine ⟨st1' ++ st2', ?_, ?_⟩
  · intro S hS
    rcases List.mem_append.mp hS with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨T, hT, rfl⟩
      exact Nat.le_trans (length_filterMap_le pre1 T) (hlen1 T hT)
    · rcases List.mem_map.mp h2 with ⟨T, hT, rfl⟩
      exact Nat.le_trans (length_filterMap_le pre2 T) (hlen2 T hT)
  · have hSide1 : ∀ (st : List (List (Fin n1))) (ZH : Fin m → Prop) (ZG : Fin n1 → Prop),
        (∀ x, side x = true → ZH x → ZG (f1 x)) →
        ∀ x, side x = true → run H ZH (st.map (fun S => S.filterMap pre1)) x → run G1 ZG st (f1 x) := by
      intro st
      induction st with
      | nil => intro ZH ZG hsub x hx hZx; exact hsub x hx hZx
      | cons S rest ih =>
        intro ZH ZG hsub
        apply ih
        intro v hv ⟨u, huH, huNotS, hHuv⟩
        have huSide : side u = true := (hDisconn u v hHuv).trans hv
        refine ⟨f1 u, hsub u huSide huH, ?_, hadj1 u v huSide hv hHuv⟩
        intro hfuS
        apply huNotS
        rw [List.mem_filterMap]
        exact ⟨f1 u, hfuS, hpre1 u huSide⟩
    have hSide1_stay : ∀ (st : List (List (Fin m))) (ZH : Fin m → Prop),
        (∀ x, side x = true → ¬ ZH x) →
        ∀ x, side x = true → ¬ run H ZH st x := by
      intro st
      induction st with
      | nil => intro ZH h0 x hx; exact h0 x hx
      | cons S rest ih =>
        intro ZH h0
        apply ih
        intro v hv ⟨u, huH, _, hHuv⟩
        exact h0 u ((hDisconn u v hHuv).trans hv) huH
    have hSide2 : ∀ (st : List (List (Fin n2))) (ZH : Fin m → Prop) (ZG : Fin n2 → Prop),
        (∀ x, side x = false → ZH x → ZG (f2 x)) →
        ∀ x, side x = false → run H ZH (st.map (fun S => S.filterMap pre2)) x → run G2 ZG st (f2 x) := by
      intro st
      induction st with
      | nil => intro ZH ZG hsub x hx hZx; exact hsub x hx hZx
      | cons S rest ih =>
        intro ZH ZG hsub
        apply ih
        intro v hv ⟨u, huH, huNotS, hHuv⟩
        have huSide : side u = false := (hDisconn u v hHuv).trans hv
        refine ⟨f2 u, hsub u huSide huH, ?_, hadj2 u v huSide hv hHuv⟩
        intro hfuS
        apply huNotS
        rw [List.mem_filterMap]
        exact ⟨f2 u, hfuS, hpre2 u huSide⟩
    intro x hx
    rw [run_append] at hx
    cases hs : side x with
    | true =>
      have hMid : ∀ y, side y = true → ¬ run H (fun _ => True) st1' y := fun y hy hZy =>
        hcl1 (f1 y) (hSide1 st1 (fun _ => True) (fun _ => True) (fun _ _ _ => trivial) y hy hZy)
      exact hSide1_stay st2' _ hMid x hs hx
    | false =>
      exact hcl2 (f2 x) (hSide2 st2 _ (fun _ => True) (fun _ _ _ => trivial) x hs hx)

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a (List.Mem.head t)
    have hnot : a ∉ t := (List.nodup_cons.mp hnd).1
    have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.Mem.tail a hx))
    have ih := nodup_length_le_of_subset hndt hsub'
    have her : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      cases l₂ with
      | nil => cases ha
      | cons _ _ => rfl
    simp only [List.length_cons]
    omega

theorem pigeonhole_miss_or_lt {m M N : Nat} (f : Fin m → Fin N)
    (_hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂)
    (hmM : m ≤ M) :
    (∃ v : Nat, v < M ∧ ∀ x : Fin m, (f x).val ≠ v) ∨
    (∀ x : Fin m, (f x).val < M) := by
  by_cases hAll : ∀ v : Nat, v < M → ∃ x : Fin m, (f x).val = v
  · right
    have hLen : ∀ (k : Nat), k ≤ M →
        ∃ L : List (Fin m), L.length = k ∧ L.Nodup ∧ ∀ x ∈ L, (f x).val < k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨[], rfl, List.nodup_nil, fun _ h => nomatch h⟩
      | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨L, hLlen, hLnd, hLlt⟩
        rcases hAll k hk with ⟨xk, hxk⟩
        have hxkNotMem : xk ∉ L := fun hm => by
          have := hLlt xk hm
          omega
        refine ⟨xk :: L, by simp [hLlen], List.nodup_cons.mpr ⟨hxkNotMem, hLnd⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxm
        · omega
        · exact Nat.lt_trans (hLlt x hxm) (Nat.lt_succ_self k)
    rcases hLen M (Nat.le_refl M) with ⟨L, hLlen, hLnd, hLlt⟩
    have hMemAll : ∀ x : Fin m, x ∈ L := by
      intro x
      by_cases hxm : x ∈ L
      · exact hxm
      · exfalso
        have hnd' : (x :: L).Nodup := List.nodup_cons.mpr ⟨hxm, hLnd⟩
        have hsub : ∀ y ∈ (x :: L), y ∈ List.finRange m := fun y _ => List.mem_finRange y
        have hle : (x :: L).length ≤ (List.finRange m).length :=
          nodup_length_le_of_subset hnd' hsub
        simp [hLlen] at hle
        omega
    intro x
    exact hLlt x (hMemAll x)
  · left
    exact Classical.byContradiction fun hno => hAll fun v hv =>
      Classical.byContradiction fun hnov => hno ⟨v, hv, fun x hx => hnov ⟨x, hx⟩⟩

def pathGraph (m : Nat) : SGraph m where
  adj u v := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)
  symm u v := by simp [Or.comm]
  loopless u := by simp

def pathSweep (m : Nat) : (k : Nat) → List (List (Fin m))
  | 0 => []
  | k + 1 =>
    let S : List (Fin m) :=
      (if h1 : k < m then [⟨k, h1⟩] else []) ++
      (if h2 : k + 1 < m then [⟨k + 1, h2⟩] else [])
    pathSweep m k ++ [S]

theorem pathSweep_len (m k : Nat) : ∀ S ∈ pathSweep m k, S.length ≤ 2 := by
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro S hS
    rcases List.mem_append.mp hS with h1 | h2
    · exact ih S h1
    · rcases List.mem_cons.mp h2 with rfl | h3
      · simp only [List.length_append]
        split <;> split <;> simp
      · cases h3

theorem pathSweep_run (m k : Nat) :
    ∀ v : Fin m, v.val < k → ¬ run (pathGraph m) (fun _ => True) (pathSweep m k) v := by
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv hrun
    simp only [pathSweep, run_append] at hrun
    rcases hrun with ⟨u, huZ, huNotS, hadj⟩
    simp only [pathGraph, decide_eq_true_eq] at hadj
    by_cases huk : u.val < k
    · exact ih u huk huZ
    · apply huNotS
      rw [List.mem_append]
      by_cases heq : u.val = k
      · left
        have hk : k < m := by omega
        simp only [hk, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]
        exact Fin.ext heq
      · right
        have heq1 : u.val = k + 1 := by omega
        have hk1 : k + 1 < m := by omega
        simp only [hk1, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]
        exact Fin.ext heq1

theorem pathGraph_wins_two (m : Nat) : Wins (pathGraph m) 2 :=
  ⟨pathSweep m m, pathSweep_len m m, fun v => pathSweep_run m m v v.isLt⟩

theorem wins_mono_k {n k1 k2 : Nat} (G : SGraph n) (hle : k1 ≤ k2) (h : Wins G k1) : Wins G k2 := by
  rcases h with ⟨st, hlen, hcl⟩
  exact ⟨st, fun S hS => Nat.le_trans (hlen S hS) hle, hcl⟩

theorem F1_shift_adj {w a1 a2 b u v : Nat} (hle : a1 ≤ a2)
    (h : f1AdjBool w a1 b u v = true) :
    f1AdjBool w a2 b (u + (a2 - a1)) (v + (a2 - a1)) = true := by
  simp only [f1AdjBool, decide_eq_true_eq] at h ⊢
  rcases h with ⟨hne, h1 | h2 | h3 | h4⟩
  · exact ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩
  · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩))⟩
  · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩

theorem F1_unShift_adj {w M d u v : Nat} (hd : d ≤ M) (hu : d ≤ u) (hv : d ≤ v)
    (h : f1AdjBool w M M u v = true) :
    f1AdjBool w (M - d) M (u - d) (v - d) = true := by
  simp only [f1AdjBool, decide_eq_true_eq] at h ⊢
  rcases h with ⟨hne, h1 | h2 | h3 | h4⟩
  · exact ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · exact ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)⟩
  · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩))⟩
  · exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩

theorem F1_left_adj_eq_one {w M u v : Nat} (hu : u < M) (h : f1AdjBool w M M u v = true) :
    u + 1 = v ∨ v + 1 = u := by
  simp only [f1AdjBool, decide_eq_true_eq] at h
  rcases h with ⟨_, h1 | h2 | h3 | h4⟩
  · exact h1.2.2
  · omega
  · omega
  · omega

theorem F1_small_subgraph_wins (w M m : Nat) (hw : 3 ≤ w) (hmM : m ≤ M)
    (hWinLt : ∀ a b, a < b → Wins (F1 w a b) (w - 1))
    (H : SGraph m) (f : Fin m → Fin (f1N w M M))
    (hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂)
    (hadj : ∀ u v, H.adj u v = true → (F1 w M M).adj (f u) (f v) = true) :
    Wins H (w - 1) := by
  rcases pigeonhole_miss_or_lt f hinj hmM with ⟨v, hvM, hmiss⟩ | hAllLt
  · let side : Fin m → Bool := fun x => decide ((f x).val < v)
    let f1 : Fin m → Fin (v + 1) := fun x =>
      if h : (f x).val < v then ⟨(f x).val, by omega⟩ else ⟨0, Nat.zero_lt_succ v⟩
    let f2 : Fin m → Fin (f1N w (M - (v + 1)) M) := fun x =>
      if h : v + 1 ≤ (f x).val then ⟨(f x).val - (v + 1), by have := (f x).isLt; unfold f1N at *; omega⟩
      else ⟨0, by unfold f1N; omega⟩
    have hDisconn : ∀ x y, H.adj x y = true → side x = side y := by
      intro x y hxy
      have hF := hadj x y hxy
      have hnx := hmiss x
      have hny := hmiss y
      by_cases hx : (f x).val < v
      · have h1 := F1_left_adj_eq_one (by omega : (f x).val < M) hF
        have hy : (f y).val < v := by omega
        simp [side, hx, hy]
      · by_cases hy : (f y).val < v
        · have hF' : (F1 w M M).adj (f y) (f x) = true := by rw [(F1 w M M).symm]; exact hF
          have h1 := F1_left_adj_eq_one (by omega : (f y).val < M) hF'
          omega
        · simp [side, hx, hy]
    refine wins_of_disconnected_cover H (pathGraph (v + 1)) (F1 w (M - (v + 1)) M) side hDisconn f1 f2 ?_ ?_ ?_ ?_ ?_ ?_
    · intro x₁ x₂ hx₁ hx₂ heq
      have h1 : (f x₁).val < v := of_decide_eq_true hx₁
      have h2 : (f x₂).val < v := of_decide_eq_true hx₂
      simp only [f1, h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq
      exact hinj x₁ x₂ (Fin.ext hv)
    · intro x₁ x₂ hx₁ hx₂ heq
      have h1' : ¬ (f x₁).val < v := of_decide_eq_false hx₁
      have h2' : ¬ (f x₂).val < v := of_decide_eq_false hx₂
      have h1 : v + 1 ≤ (f x₁).val := by have := hmiss x₁; omega
      have h2 : v + 1 ≤ (f x₂).val := by have := hmiss x₂; omega
      simp only [f2, h1, h2, ↓reduceDIte] at heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact hinj x₁ x₂ (Fin.ext (by omega))
    · intro x y hx hy hxy
      have h1 : (f x).val < v := of_decide_eq_true hx
      have h2 : (f y).val < v := of_decide_eq_true hy
      simp only [pathGraph, f1, h1, h2, ↓reduceDIte, decide_eq_true_eq]
      exact F1_left_adj_eq_one (by omega : (f x).val < M) (hadj x y hxy)
    · intro x y hx hy hxy
      have h1' : ¬ (f x).val < v := of_decide_eq_false hx
      have h2' : ¬ (f y).val < v := of_decide_eq_false hy
      have h1 : v + 1 ≤ (f x).val := by have := hmiss x; omega
      have h2 : v + 1 ≤ (f y).val := by have := hmiss y; omega
      simp only [F1, f2, h1, h2, ↓reduceDIte]
      exact F1_unShift_adj (by omega : v + 1 ≤ M) h1 h2 (hadj x y hxy)
    · exact wins_mono_k (pathGraph (v + 1)) (by omega) (pathGraph_wins_two (v + 1))
    · exact hWinLt (M - (v + 1)) M (by omega)
  · let g : Fin m → Fin (M + 1) := fun x => ⟨(f x).val, Nat.lt_succ_of_lt (hAllLt x)⟩
    refine wins_of_subgraph_embedding H (pathGraph (M + 1)) g ?_ ?_
      (wins_mono_k (pathGraph (M + 1)) (by omega) (pathGraph_wins_two (M + 1)))
    · intro x₁ x₂ heq
      have hv := congrArg Fin.val heq
      exact hinj x₁ x₂ (Fin.ext hv)
    · intro x y hxy
      simp only [pathGraph, g, decide_eq_true_eq]
      exact F1_left_adj_eq_one (hAllLt x) (hadj x y hxy)


/-- **Diagonal Losing Theorem (all `ω ≥ 3`, all `a ∈ ℕ`):**
`ω - 1` hunters can never capture the rabbit on `F₁(ω; a, a)`. -/
theorem F1_diag_not_wins (w a : Nat) (hw : 3 ≤ w) :
    ¬ Wins (F1 w a a) (w - 1) := by
  cases a with
  | zero => exact F1_zero_not_wins w hw
  | succ k => exact F1Diag.F1_diag_not_wins w (k + 1) hw (Nat.succ_le_succ (Nat.zero_le k))

/-- **Induced-Subgraph Monotonicity for `F₁(ω; a, b)` (`b ≤ a`):**
Since `F₁(ω; b, b)` embeds as an induced subgraph of `F₁(ω; a, b)` via shifting indices
by `a - b`, `ω - 1` hunters cannot win whenever `b ≤ a`. -/
theorem F1_not_wins_of_ge (w a b : Nat) (hw : 3 ≤ w) (hba : b ≤ a) :
    ¬ Wins (F1 w a b) (w - 1) := by
  intro hWin
  apply F1_diag_not_wins w b hw
  let f : Fin (f1N w b b) → Fin (f1N w a b) :=
    fun u => ⟨u.val + (a - b), by have := u.isLt; unfold f1N at *; omega⟩
  refine wins_of_subgraph_embedding (F1 w b b) (F1 w a b) f ?_ ?_ hWin
  · intro x₁ x₂ heq
    have hv := congrArg Fin.val heq
    dsimp [f] at hv
    exact Fin.ext (by omega)
  · intro u v huv
    exact F1_shift_adj hba huv

/-- **Complete Sharp Light-Cone Characterization (all `ω ≥ 3`, all `a, b ∈ ℕ`):**
`ω - 1` hunters win on the unit interval graph `F₁(ω; a, b)` if and only if `a < b`. -/
theorem F1_wins_iff (w a b : Nat) (hw : 3 ≤ w) :
    Wins (F1 w a b) (w - 1) ↔ a < b := by
  constructor
  · intro hWin
    exact Classical.byContradiction fun h =>
      F1_not_wins_of_ge w a b hw (Nat.le_of_not_lt h) hWin
  · exact F1_wins_of_lt w a b hw

/-- **Theorem 4 — No Finite Forbidden (Induced) Subgraph Characterization (all `ω ≥ 3`):**
For every fixed `ω ≥ 3` and every vertex bound `M : Nat`, `F₁(ω; M, M)` is a unit interval
graph on which `ω - 1` hunters cannot win, yet EVERY subgraph (and in particular every
induced subgraph) `H` on `m ≤ M` vertices satisfies `Wins H (ω - 1)`. -/
theorem F1_no_finite_forbidden_induced (w M : Nat) (hw : 3 ≤ w) :
    IsUnitIntervalGraph (F1 w M M) ∧
    ¬ Wins (F1 w M M) (w - 1) ∧
    ∀ (m : Nat), m ≤ M → ∀ (H : SGraph m) (f : Fin m → Fin (f1N w M M)),
      (∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) →
      (∀ u v, H.adj u v = true → (F1 w M M).adj (f u) (f v) = true) →
      Wins H (w - 1) :=
  ⟨F1_isUnitInterval w M M hw,
   F1_diag_not_wins w M hw,
   fun m hm H f hinj hadj =>
     F1_small_subgraph_wins w M m hw hm (fun a b hab => F1_wins_of_lt w a b hw hab) H f hinj hadj⟩

end HunterNumberInterval

#print axioms HunterNumberInterval.pathPower_isUnitInterval
#print axioms HunterNumberInterval.pathPower_wins_le
#print axioms HunterNumberInterval.pathPower_not_wins_ge
#print axioms HunterNumberInterval.pathPower_not_monotoneWins
#print axioms HunterNumberInterval.pathPower_phase_transition
#print axioms HunterNumberInterval.split_interval_wins_clique_sub_one
#print axioms HunterNumberInterval.F1_isUnitInterval
#print axioms HunterNumberInterval.F1_wins_of_lt
#print axioms HunterNumberInterval.F1_zero_not_wins
#print axioms HunterNumberInterval.F1_diag_not_wins
#print axioms HunterNumberInterval.F1_not_wins_of_ge
#print axioms HunterNumberInterval.F1_wins_iff
#print axioms HunterNumberInterval.F1_no_finite_forbidden_induced
