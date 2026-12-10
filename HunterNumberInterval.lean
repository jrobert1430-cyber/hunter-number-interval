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

  3. Universal Light-Cone Family F₁(ω; a, b) (`F1_isUnitInterval`,
     `F1_wins_of_lt`, `F1_zero_not_wins`):
     For every ω ≥ 3 and a, b : Nat, F₁(ω; a, b) := P_a - P_{ω+2}^{ω-1} - P_b - K_ω
     is a unit interval graph (explicit strictly increasing integer intervals) satisfying:
     - `Wins (F1 ω a b) (ω - 1)` for ALL ω ≥ 3 and ALL 0 ≤ a < b
       (explicit (2a + 2b + 8)-round palindromic V-sweep strategy),
     - `¬ Wins (F1 ω 0 0) (ω - 1)` for ALL ω ≥ 3 (exact 3-clause closed invariant).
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
