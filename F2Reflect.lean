import F2Win

namespace HunterNumberInterval.F2Win

private theorem reverseWins (a b k : Nat) (h : Wins (F2 a b) k) : Wins (F2 b a) k := by
  refine wins_of_inj_adj_preserving (F2 b a) (F2 a b) k
    (fun u => ⟨a+b+7-u.val, by omega⟩) ?_ ?_ h
  · intro u v he
    have hval := congrArg Fin.val he
    simp only at hval
    exact Fin.ext (by omega)
  · intro u v he
    simp only [F2, graph, decide_eq_true_eq, edge] at he ⊢
    omega

theorem reflect (a b k : Nat) : Wins (F2 a b) k ↔ Wins (F2 b a) k :=
  ⟨reverseWins a b k, reverseWins b a k⟩

#print axioms reflect
end HunterNumberInterval.F2Win
