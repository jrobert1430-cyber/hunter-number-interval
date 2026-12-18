import F2Win

/- The three infinite losing diagonals of F₂. See HunterF2Proof.md for
   the arm accounting. In this file V may overestimate the open neighborhood. -/
namespace HunterNumberInterval.F2Loss
open F2Win

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

def tip (f : Nat → Nat) (a : Nat) : Nat :=
  if a = 0 then max (f 0) (f 1) else f (a+1)

structure Arm (h p q x y : Nat) (miss back : Prop) : Prop where
  cap : x ≤ h
  pm : p ≤ 1
  qm : q ≤ 1
  absent : miss → x < h
  floor : x + q ≤ y + 1
  full : y < x + q → p = 1 ∧ q = 1 ∧ x = h
  empty : y = x + q → p = 0 → q = 0 → x = 0
  cost : miss → back → x + q + 2 ≤ y + p + q
  near : miss → back → y = x + q → x + 1 = h
  twins : back → 2 ≤ y

theorem arm (u v : Nat → Nat) (hu : ∀ i, u i ≤ 1) (a : Nat)
    (t0 : u 1 ≤ v 0) (t1 : u 0 ≤ v 1)
    (s0 : u 2 ≤ v 0) (s1 : u 2 ≤ v 1)
    (hi : ∀ i < a, tip u i ≤ v (i+2))
    (lo : ∀ i < a, u (i+3) ≤ v (i+2)) :
    Arm (a+2) (tip u a) (u (a+2)) (total u (a+2)) (total v (a+2))
        (u 0 + u 1 < 2) (2 ≤ v 0 + v 1) := by
  induction a with
  | zero =>
    have := hu 0
    have h1 := hu 1
    have h2 := hu 2
    simp only [total, tip, ite_true, Nat.zero_add]
    constructor <;> intros <;> omega
  | succ a ih =>
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ :=
      ih (fun i h => hi i (by omega)) (fun i h => lo i (by omega))
    have hab := hi a (by omega)
    have hcd := lo a (by omega)
    have := hu (a+3)
    rw [show a+1+2 = a+3 by omega, show tip u (a+1) = u (a+2) by simp [tip], total.eq_2 u (a+2), total.eq_2 v (a+2)]
    constructor <;> intros <;> omega

def Bound (L R z : Nat) (miss : Prop) : Prop :=
  L+3 ≤ z ∨ (L = R+2 ∧ L+2 ≤ z ∧ miss)

private theorem noMiddle {L p q x y : Nat} {M B : Prop}
    (a : Arm L p q x y M B) :
    x + q ≤ y + p ∧ (x + q = y + p → x = 0 ∨ q = 1) := by
  have := a.floor
  have h := a.full
  have e := a.empty
  have := a.qm
  omega

private theorem expansion {L R p q t d x y X Y j z : Nat} {M B M' B' : Prop}
    (ll : 2 ≤ R) (lr : R ≤ L) (rl : L ≤ R + 2)
    (a : Arm L p q x y M B) (b : Arm R d t X Y M' B') (hj : j ≤ 2)
    (start : L+1 ≤ x + q + j + t + X ∨
      (L = R+2 ∧ L ≤ x + q + j + t + X ∧ M))
    (c0 : j = 0 → y + Y + p + d + 2 * max q t ≤ z)
    (c1 : j = 1 → y + Y + 3 + max q t ≤ z)
    (c2 : j = 2 → y + Y + 4 ≤ z) :
    Bound L R z (¬ B) := by
  unfold Bound
  have af := a.floor
  have ai := a.twins
  have bf := b.floor
  have ah := a.full
  have bh := b.full
  have an := a.near
  have ac := a.cost
  have am := a.absent
  have aq := a.qm
  have bt := b.qm
  have ap := a.pm
  have ax := a.cap
  have bx := b.cap
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · have A := noMiddle a
    have D := noMiddle b
    specialize c0 hj0
    clear c1 c2
    by_cases h : q+t=0
    · by_cases hm : M <;> by_cases hb : B <;> simp [hm,hb] at * <;> omega
    · by_cases hm : M <;> by_cases hb : B <;> simp [hm,hb] at * <;> omega
  · by_cases h : j = 1
    · specialize c1 h
      clear c0 c2
      by_cases hm : M <;> by_cases hb : B <;> simp [hm,hb] at * <;> omega
    · specialize c2 (by omega)
      clear c0 c1
      by_cases hm : M <;> by_cases hb : B <;> simp [hm,hb] at * <;> omega

def Jump (m c : Nat) (u v : Nat → Nat) : Prop :=
  ∀ i j, i < c+3 → j < c+3 → edge m c i j → u i ≤ v j

def rev (c : Nat) (f : Nat → Nat) (i : Nat) := f (c+2-i)

private theorem reflect {m c : Nat} {u v : Nat → Nat} (_hm : 2 ≤ m) (hc : m+3 ≤ c)
    (h : Jump m c u v) : Jump (c-1-m) c (rev c u) (rev c v) := by
  intro i j hi hj e
  unfold rev
  unfold edge at e
  apply h <;> first | omega | (unfold edge; omega)

private theorem flank {m c : Nat} {u v : Nat → Nat} (hc : m+3 ≤ c)
    (h : Jump m c u v) (hu : ∀ i, u i ≤ 1) (a : Nat) (ha : a+2 = m) :
    Arm (a+2) (tip u a) (u (a+2)) (total u (a+2)) (total v (a+2))
        (u 0 + u 1 < 2) (2 ≤ v 0 + v 1) ∧ tip u a ≤ v m := by
  have hi : ∀ i ≤ a, tip u i ≤ v (i+2) := by
    intro i hi
    unfold tip
    split
    · apply Nat.max_le.mpr
      constructor <;> apply h <;> first | omega | (unfold edge; omega)
    · apply h <;> first | omega | (unfold edge; omega)
  refine ⟨arm u v hu a ?_ ?_ ?_ ?_ (fun i h => hi i (by omega)) ?_, by rw [← ha]; exact hi a (by omega)⟩
  all_goals intros; apply h <;> first | omega | (unfold edge; omega)

private theorem partition (f : Nat → Nat) (c k : Nat) (hk : k ≤ c+3) :
    total f (c+3) = total f (c+3-k) + total (rev c f) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [ih (by omega), show c+3-k = c+3-(k+1)+1 by omega,
        total.eq_2 f (c+3-(k+1)), total.eq_2 (rev c f) k]
    unfold rev
    rw [show c+2-k = c+3-(k+1) by omega]
    omega

private theorem splitTotal (f : Nat → Nat) (m c b : Nat) (hc : m+3+b=c) :
    total f (c+3) = total f m + f m + (f (m+1) + f (m+2)) + f (m+3) +
       total (rev c f) (b+2) := by
  rw [partition f c (b+2) (by omega), show c+3-(b+2)=m+4 by omega]
  simp only [total]
  omega

private theorem jump_bound {a b m c : Nat} {u v : Nat → Nat}
    (hm : a+2=m) (hc : m+3+b=c) (hab : b ≤ a) (hba : a ≤ b+2)
    (h : Jump m c u v) (hu : ∀ i, u i ≤ 1)
    (hs : m+1 ≤ total u (c+3) ∨ (m = b+2+2 ∧ m ≤ total u (c+3) ∧ u 0 + u 1 < 2)) :
    Bound m (b+2) (total v (c+3)) (v 0 + v 1 < 2) := by
  obtain ⟨A,ha⟩ := flank (by omega) h hu a hm
  obtain ⟨B,hb⟩ := flank (by omega) (reflect (by omega) (by omega) h)
    (fun i => hu _) b (by omega)
  rw [hm] at A
  rw [show rev c u (b+2) = u (m+3) by unfold rev; rw [show c+2-(b+2)=m+3 by omega]] at B
  rw [show rev c v (c-1-m) = v (m+3) by unfold rev; rw [show c+2-(c-1-m)=m+3 by omega]] at hb
  rw [splitTotal u m c b hc] at hs
  rw [splitTotal v m c b hc, show v 0 + v 1 < 2 ↔ ¬ 2 ≤ v 0 + v 1 by omega]
  have h1 := hu (m+1)
  have h2 := hu (m+2)
  have h01 := h m (m+1) (by omega) (by omega) (by unfold edge; omega)
  have h02 := h m (m+2) (by omega) (by omega) (by unfold edge; omega)
  have h10 := h (m+1) m (by omega) (by omega) (by unfold edge; omega)
  have h12 := h (m+1) (m+2) (by omega) (by omega) (by unfold edge; omega)
  have h13 := h (m+1) (m+3) (by omega) (by omega) (by unfold edge; omega)
  have h20 := h (m+2) m (by omega) (by omega) (by unfold edge; omega)
  have h21 := h (m+2) (m+1) (by omega) (by omega) (by unfold edge; omega)
  have h23 := h (m+2) (m+3) (by omega) (by omega) (by unfold edge; omega)
  have h31 := h (m+3) (m+1) (by omega) (by omega) (by unfold edge; omega)
  have h32 := h (m+3) (m+2) (by omega) (by omega) (by unfold edge; omega)
  refine expansion (by omega) (by omega) (by omega) A B (j := u (m+1) + u (m+2))
    (by omega) hs ?_ ?_ ?_ <;> intros <;> omega

open Classical in
noncomputable def mark {n : Nat} (Z : Fin n → Prop) (i : Nat) :=
  if h : i < n then if Z ⟨i,h⟩ then 1 else 0 else 0

private theorem one {n : Nat} (Z : Fin n → Prop) (i : Nat) : mark Z i ≤ 1 := by
  unfold mark
  split
  · split <;> omega
  · omega

private theorem hide {n : Nat} (Z : Fin n → Prop) (S : List (Fin n)) :
    total (mark Z) n ≤ total (mark (fun i => Z i ∧ i ∉ S)) n + S.length := by
  induction S with
  | nil => simp
  | cons x s ih =>
    let f := mark (fun i => Z i ∧ i ∉ s)
    let g := mark (fun i => Z i ∧ i ∉ x :: s)
    have aux (k : Nat) : total f k ≤ total g k + 1 ∧
        (k ≤ x.val → total f k ≤ total g k) := by
      induction k with
      | zero => simp [total]
      | succ k h =>
        rw [total.eq_2 f k, total.eq_2 g k]
        by_cases eq : k = x.val
        · have hx : f k ≤ 1 := one _ _
          omega
        · have he : f k = g k := by
            unfold f g mark
            split
            · split <;> split <;> simp_all [List.mem_cons, Fin.ext_iff]
            · rfl
          omega
    have hh := (aux n).1
    unfold f g at hh
    rw [List.length_cons]
    omega

private theorem move {m c : Nat} (Z : Fin (c+3) → Prop) (S : List (Fin (c+3))) :
    Jump m c (mark (fun i => Z i ∧ i ∉ S)) (mark (step (graph m c) Z S)) := by
  intro i j hi hj e
  by_cases h : Z ⟨i,hi⟩ ∧ (⟨i,hi⟩ : Fin (c+3)) ∉ S
  · have k : step (graph m c) Z S ⟨j,hj⟩ :=
      ⟨⟨i,hi⟩, h.1, h.2, decide_eq_true e⟩
    simp [mark, hi, hj, k, h.1, h.2]
  · simp only [mark, dite_eq_left hi, ite_eq_right h]
    omega

private theorem submark {n : Nat} (Z : Fin n → Prop) (S : List (Fin n)) (i : Nat) :
    mark (fun i => Z i ∧ i ∉ S) i ≤ mark Z i := by
  unfold mark
  split
  · split
    · next h => simp [h.1]
    · omega
  · omega

private theorem preserve {a b m c : Nat} (hm : a+2=m) (hc : m+3+b=c)
    (hab : b ≤ a) (hba : a ≤ b+2)
    (Z : Fin (c+3) → Prop) (S : List (Fin (c+3))) (hS : S.length ≤ 2)
    (hz : Bound m (b+2) (total (mark Z) (c+3)) (mark Z 0 + mark Z 1 < 2)) :
    let W := step (graph m c) Z S
    Bound m (b+2) (total (mark W) (c+3)) (mark W 0 + mark W 1 < 2) := by
  apply jump_bound hm hc hab hba (move Z S) (one _)
  have h := hide Z S
  have h0 := submark Z S 0
  have h1 := submark Z S 1
  unfold Bound at hz
  omega

private theorem fullTotal (n k : Nat) (hk : k ≤ n) :
    total (mark (fun _ : Fin n => True)) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, ih (by omega)]; simp [mark, show k < n by omega]

private theorem noneTotal {n : Nat} {Z : Fin n → Prop} (h : ∀ i, ¬ Z i) (k : Nat) :
    total (mark Z) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total, ih]
    unfold mark
    split <;> simp [h]

private theorem never {a b m c : Nat} (hm : a+2=m) (hc : m+3+b=c)
    (hab : b ≤ a) (hba : a ≤ b+2)
    (s : List (List (Fin (c+3)))) (hs : ∀ S ∈ s, S.length ≤ 2)
    (Z : Fin (c+3) → Prop)
    (hz : Bound m (b+2) (total (mark Z) (c+3)) (mark Z 0 + mark Z 1 < 2)) :
    ¬ (∀ i, ¬ run (graph m c) Z s i) := by
  induction s generalizing Z with
  | nil =>
    intro h
    change ∀ i, ¬ Z i at h
    rw [noneTotal h] at hz
    unfold Bound at hz
    omega
  | cons S s ih =>
    exact ih (fun T ht => hs T (by simp [ht])) _
      (preserve hm hc hab hba Z S (hs S (by simp)) hz)

/-- Balanced arms, including the two near-diagonals, resist every word of pairs. -/
theorem losing (a b : Nat) (hab : b ≤ a) (hba : a ≤ b+2) : ¬ Wins (F2 a b) 2 := by
  rintro ⟨s,hs,h⟩
  refine never (a := a) (b := b) rfl rfl hab hba s hs (fun _ => True) ?_ h
  rw [fullTotal _ _ (by omega)]
  left
  omega

end HunterNumberInterval.F2Loss
