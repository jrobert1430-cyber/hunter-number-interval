import HunterNumberInterval
/- Two hunters suffice on F₂(a,b) for a ≥ max(4,b+3).
   Use the original game's step, run and Wins. All vertices are zero based.
   m = a+2, r = m+3, c = r+b. Edges are consecutive pairs and four chords.
   This file needs Lean 4.36 and the sibling HunterNumberInterval.olean. -/
namespace HunterNumberInterval.F2Win

def edge (m c x y : Nat) : Prop :=
  x+1 = y ∨ y+1 = x ∨
  (x+2 = y ∧ (x = 0 ∨ x = m ∨ x = m+1 ∨ x = c)) ∨
  (y+2 = x ∧ (y = 0 ∨ y = m ∨ y = m+1 ∨ y = c))

instance (m c x y : Nat) : Decidable (edge m c x y) := by
  unfold edge
  infer_instance

def graph (m c : Nat) : SGraph (c+3) where
  adj u v := decide (edge m c u.val v.val)
  symm u v := by
    have h : edge m c u.val v.val ↔ edge m c v.val u.val := by unfold edge; grind
    exact decide_eq_decide.mpr h
  loopless u := by simp [edge]

def F2 (a b : Nat) := graph (a+2) (a+2+3+b)

/-- Clear any subset of an envelope P, using a single fixed word of pairs. -/
def Clear (m c : Nat) (P : Nat → Prop) : Prop :=
  ∃ strat : List (List (Fin (c+3))),
    (∀ S ∈ strat, S.length ≤ 2) ∧
    ∀ v, ¬ run (graph m c) (fun x => P x.val) strat v

private theorem shot {m c : Nat} {P : Nat → Prop} (u v : Nat) (Q : Nat → Prop)
    (hu : u < c+3) (hv : v < c+3) (_huv : u ≠ v)
    (move : ∀ x y : Nat, x < c+3 → y < c+3 → P x → x ≠ u → x ≠ v →
            edge m c x y → Q y)
    (rest : Clear m c Q) : Clear m c P := by
  obtain ⟨s, hs, h⟩ := rest
  let S : List (Fin (c+3)) := [⟨u,hu⟩, ⟨v,hv⟩]
  refine ⟨S :: s, ?_, ?_⟩
  · intro T ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [S]
    · exact hs T ht
  · intro z hz
    apply h z
    refine run_mono (graph m c) (Z1 := step (graph m c) (fun x => P x.val) S) ?_ s z hz
    rintro y ⟨x, hx, hS, he⟩
    simp [S, Fin.ext_iff] at hS
    exact move x.val y.val x.isLt y.isLt hx hS.1 hS.2 (of_decide_eq_true he)

set_option maxHeartbeats 1600000

private theorem start {m c : Nat} (hm : 6 ≤ m) (hc : m+3 ≤ c)
    (rest : Clear m c (fun x => m ≤ x)) : Clear m c (fun _ => True) := by
  have sweep (p : Nat) (hp : p+2 ≤ m) : Clear m c (fun x => m ≤ x+p) := by
    induction p with
    | zero => exact rest
    | succ p ih =>
      refine shot (m-(p+1)) (m-p) (fun x => m ≤ x+p) (by omega) (by omega) (by omega)
        ?_ (ih (by omega))
      unfold edge
      intros
      omega
  refine shot 0 2 (fun x => x ≠ 1) (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot 0 2 (fun x => m ≤ x+(m-2)) (by omega) (by omega) (by omega)
    ?_ (sweep (m-2) (by omega))
  unfold edge; intros; omega

private theorem finish {m c : Nat} (hm : 6 ≤ m) (hc : m+3 ≤ c) :
    Clear m c (fun x => x ≤ m+1) := by
  have sweep (p : Nat) (hp : p+2 ≤ m) : Clear m c (fun x => x ≤ p+3) := by
    induction p with
    | zero =>
      refine shot 2 3 (fun x => x ≤ 2) (by omega) (by omega) (by omega) ?_ ?_
      · unfold edge; intros; omega
      refine shot 0 2 (fun x => x = 0 ∨ x = 2) (by omega) (by omega) (by omega) ?_ ?_
      · unfold edge; intros; omega
      refine shot 0 2 (fun _ => False) (by omega) (by omega) (by omega) ?_ ?_
      · intros; omega
      exact ⟨[], by simp, fun _ h => h⟩
    | succ p ih =>
      refine shot (p+3) (p+4) (fun x => x ≤ p+3) (by omega) (by omega) (by omega)
        ?_ (ih (by omega))
      unfold edge; intros; omega
  have h := sweep (m-2) (by omega)
  rwa [show m-2+3 = m+1 by omega] at h

/-- Two shots at the right triangle and the return sweep. -/
private theorem cap {m c : Nat} (hm : 6 ≤ m) (hc : m+3 ≤ c) :
    Clear m c (fun x => x+2 ≤ m ∨ c ≤ x) := by
  refine shot c (c+1) (fun x => x+1 ≤ m ∨ x = c ∨ x = c+1)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot c (c+1) (fun x => x ≤ m+1) (by omega) (by omega) (by omega)
    ?_ (finish hm hc)
  unfold edge; intros; omega

/-- Sweep the remaining p edges into the right triangle. -/
private theorem cross {m c : Nat} (hm : 6 ≤ m) (hc : m+3 ≤ c)
    (p : Nat) (hp : p+m+3 ≤ c) (hs : p+5 ≤ m) :
    Clear m c (fun x => x+p+2 ≤ m ∨ c ≤ x+p) := by
  induction p with
  | zero => exact cap hm hc
  | succ p ih =>
    refine shot (c-(p+1)) (c-p) (fun x => x+p+2 ≤ m ∨ c ≤ x+p)
      (by omega) (by omega) (by omega) ?_ (ih (by omega) (by omega))
    unfold edge; intros; omega

/-- The fourth disjunct accounts for the chord 2 → 0 once t reaches 6. -/
private def front (m t x : Nat) : Prop :=
  x+4=t ∨ x+2=t ∨ x=t ∨ x+t ≤ 5 ∨ m+3 ≤ x

private theorem retreat {m c b : Nat} (hm : 6 ≤ m) (hc : c = m+3+b)
    (hb : 0 < b) (hs : b+5 ≤ m) (p : Nat) (hp : p ≤ b+2) :
    Clear m c (front m (m-(b+2)+p)) := by
  induction p with
  | zero =>
    refine shot (m+3) (m+4) (fun x => x+(b-1)+2 ≤ m ∨ c ≤ x+(b-1))
      (by omega) (by omega) (by omega) ?_ (cross hm (by omega) (b-1) (by omega) (by omega))
    unfold edge front; intros; omega
  | succ p ih =>
    refine shot (m-(b+2)+(p+1)) (m+3) (front m (m-(b+2)+p))
      (by omega) (by omega) (by omega) ?_ (ih (by omega))
    unfold edge front; intros; omega

private theorem positive {m c b : Nat} (hm : 6 ≤ m) (hc : c = m+3+b)
    (hb : 0 < b) (hs : b+5 ≤ m) : Clear m c (fun x => m ≤ x) := by
  refine shot (m+1) (m+2) (fun x => x+1=m ∨ m+1 ≤ x)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot (m+1) (m+3) (fun x => x+2=m ∨ x=m ∨ x=m+1 ∨ m+3 ≤ x)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot (m+1) (m+4) (fun x => x+3=m ∨ x+1=m ∨ x=m+1 ∨ x=m+2 ∨ m+4 ≤ x)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot (m+1) (m+2) (front m m) (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge front; intros; omega
  have h := retreat hm hc hb hs (b+2) (by omega)
  rwa [Nat.sub_add_cancel (show b+2 ≤ m by omega)] at h

/-- When b=0, the diamond and right triangle share a vertex. -/
private theorem shared {m c : Nat} (hm : 6 ≤ m) (hc : c = m+3) :
    Clear m c (fun x => m ≤ x) := by
  refine shot (m+1) (m+2) (fun x => x+1=m ∨ m+1 ≤ x)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot c (c+1) (fun x => x+2=m ∨ (m ≤ x ∧ x ≤ c+1))
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot c (c+1) (fun x => x+3=m ∨ x+1=m ∨ (m ≤ x ∧ x ≤ c))
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot m c (fun x => x+4=m ∨ x+2=m ∨ (m ≤ x ∧ x ≤ c))
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot (m+1) (m+2)
    (fun x => x+5 ≤ m ∨ x+3=m ∨ x+1=m ∨ x=m+1 ∨ x=m+2 ∨ c+1 ≤ x)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot (m+1) (m+2) (fun x => x+4 ≤ m ∨ x+2=m ∨ x=m ∨ c ≤ x)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot m c (fun x => x+3 ≤ m ∨ x+1=m ∨ c ≤ x)
    (by omega) (by omega) (by omega) ?_ ?_
  · unfold edge; intros; omega
  refine shot (m-1) c (fun x => x+2 ≤ m ∨ c ≤ x)
    (by omega) (by omega) (by omega) ?_ (cap hm (by omega))
  unfold edge; intros; omega

theorem wins (a b : Nat) (h4 : 4 ≤ a) (hgap : b+3 ≤ a) : Wins (F2 a b) 2 := by
  apply start (by omega) (by omega)
  by_cases h : b = 0
  · exact shared (by omega) (by omega)
  · exact positive (b := b) (by omega) rfl (by omega) (by omega)

#print axioms wins
end HunterNumberInterval.F2Win
