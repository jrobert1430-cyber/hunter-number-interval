import F2Win
/- Unit-interval realization. Consecutive left endpoints have gaps 1,3
   in the first triangle, 2,2,2 in the diamond, 3,1 in the last
   triangle, and 3 along each bridge. All intervals have length 4.
   At a zero-length bridge the adjacent gaps still sum to 5. -/
namespace HunterNumberInterval.F2Win

private def coordinate (m c x : Nat) : Nat :=
  if x = 0 then 0
  else if x ≤ m then 3*x-2
  else if x ≤ m+3 then 2*x+m-2
  else if x ≤ c+1 then 3*x-5
  else 3*x-7

set_option maxHeartbeats 3000000

private theorem edge_iff (m c x y : Nat) (hm : 2 ≤ m) (hc : m+3 ≤ c)
    (hx : x < c+3) (hy : y < c+3) :
    edge m c x y ↔ x ≠ y ∧
      coordinate m c x ≤ coordinate m c y + 4 ∧
      coordinate m c y ≤ coordinate m c x + 4 := by
  unfold edge coordinate
  repeat' split
  all_goals omega

theorem unit (a b : Nat) : IsUnitIntervalGraph (F2 a b) := by
  refine ⟨4, fun x => coordinate (a+2) (a+2+3+b) x.val, ?_⟩
  intro u v
  simp only [F2, graph, decide_eq_true_eq, ne_eq, Fin.ext_iff]
  exact edge_iff _ _ _ _ (by omega) (by omega) u.isLt v.isLt

#print axioms unit
end HunterNumberInterval.F2Win
