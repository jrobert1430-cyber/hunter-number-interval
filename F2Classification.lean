import F2Bounds
import F2Loss
import F2Reflect
import F2Small
import F2Unit

/- Exact non-monotone hunter number of every member of the two-armed family. -/
namespace HunterNumberInterval.F2Win

private theorem sorted (a b : Nat) (h : b ≤ a) :
    Wins (F2 a b) 2 ↔ 4 ≤ a ∧ b+3 ≤ a := by
  constructor
  · intro w
    have gap : b+3 ≤ a := by
      refine Classical.byContradiction fun hf => ?_
      exact F2Loss.losing a b h (by omega) w
    refine ⟨?_, gap⟩
    refine Classical.byContradiction fun hf => ?_
    have ha : a = 3 := by omega
    have hb : b = 0 := by omega
    subst a b
    exact small w
  · exact fun ⟨h4, hg⟩ => wins a b h4 hg

theorem two_iff (a b : Nat) :
    Wins (F2 a b) 2 ↔ 4 ≤ max a b ∧ min a b + 3 ≤ max a b := by
  rcases Nat.le_total b a with h | h
  · rw [sorted a b h]
    omega
  · rw [reflect a b 2, sorted b a h]
    omega

def hunterNumber (a b : Nat) : Nat :=
  if 4 ≤ max a b ∧ min a b + 3 ≤ max a b then 2 else 3

/-- Exact answer for every budget, including zero, in either orientation. -/
theorem classification (a b k : Nat) :
    IsUnitIntervalGraph (F2 a b) ∧ (Wins (F2 a b) k ↔ hunterNumber a b ≤ k) := by
  refine ⟨unit a b, ?_⟩
  unfold hunterNumber
  split
  · next h =>
    constructor
    · intro w
      exact Nat.le_of_not_lt fun hk => one a b (wins_mono_k _ (by omega) w)
    · intro hk
      exact wins_mono_k _ hk ((two_iff a b).mpr h)
  · next h =>
    constructor
    · intro w
      exact Nat.le_of_not_lt fun hk => h ((two_iff a b).mp (wins_mono_k _ (by omega) w))
    · intro hk
      exact wins_mono_k _ hk (three a b)

/-- Subdivide the long arm once and then the short arm once.
    The final pair is the first pair with n incremented, so this repeats. -/
theorem alternation (n : Nat) (hn : 1 ≤ n) :
    ¬ Wins (F2 (n+2) n) 2 ∧ Wins (F2 (n+3) n) 2 ∧ ¬ Wins (F2 (n+3) (n+1)) 2 := by
  simp only [two_iff]
  omega

end HunterNumberInterval.F2Win
