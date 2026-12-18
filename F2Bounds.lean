import F2Win

namespace HunterNumberInterval.F2Win

/-- One hunter cannot clear the left triangle. -/
theorem one (a b : Nat) : ¬ Wins (F2 a b) 1 := by
  intro h
  have g : Wins (pathPower 3 3) 1 := by
    refine wins_of_inj_adj_preserving _ _ _ (fun u => ⟨u.val, by omega⟩) ?_ ?_ h
    · intro u v he
      have heq := congrArg Fin.val he
      exact Fin.ext heq
    · intro u v he
      simp only [F2, graph, edge, pathPower, decide_eq_true_eq] at he ⊢
      omega
  refine not_wins_of_invariant (pathPower 3 3) 1
    (fun Z => ∃ x, ∀ y, y ≠ x → Z y) ?_ ?_ ?_ g
  · exact ⟨0, by simp⟩
  · rintro Z S ⟨x,hx⟩ hS
    have pad : ∃ y : Fin 3, ∀ z, z ≠ y → z ∉ S := by
      match S with
      | [] => exact ⟨0, by simp⟩
      | [y] => exact ⟨y, by simp⟩
      | _ :: _ :: _ => simp at hS
    obtain ⟨y,hy⟩ := pad
    have choices : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide +kernel
    obtain ⟨z,hzx,hzy⟩ := choices x y
    refine ⟨z, fun t ht => ⟨z,hx z hzx,hy z hzy,?_⟩⟩
    simp only [pathPower, decide_eq_true_eq]
    omega
  · rintro Z ⟨x,hx⟩
    have choices : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i := by decide +kernel
    obtain ⟨y,hy⟩ := choices x
    exact ⟨y,hx y hy⟩

/-- Sweep consecutive triples. No edge spans more than two places. -/
private theorem sweep (m c p : Nat) (hp : p ≤ c) :
    ∃ s : List (List (Fin (c+3))), (∀ S ∈ s, S.length ≤ 3) ∧
      ∀ v, ¬ run (graph m c) (fun x => c ≤ x.val+p) s v := by
  induction p with
  | zero =>
    let S : List (Fin (c+3)) := [⟨c, by omega⟩, ⟨c+1, by omega⟩, ⟨c+2, by omega⟩]
    refine ⟨[S], by simp [S], ?_⟩
    rintro v ⟨x,hx,hn,_⟩
    simp [S, Fin.ext_iff] at hn
    omega
  | succ p ih =>
    obtain ⟨s,hs,h⟩ := ih (by omega)
    let i := c-(p+1)
    let S : List (Fin (c+3)) := [⟨i, by omega⟩, ⟨i+1, by omega⟩, ⟨i+2, by omega⟩]
    refine ⟨S :: s, ?_, ?_⟩
    · intro T ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [S]
      · exact hs T ht
    · intro v hv
      apply h v
      refine run_mono (graph m c)
        (Z1 := step (graph m c) (fun x => c ≤ x.val+(p+1)) S) ?_ s v hv
      rintro y ⟨x,hx,hn,he⟩
      simp [S, i, Fin.ext_iff] at hn
      simp only [graph, decide_eq_true_eq, edge] at he
      omega

theorem three (a b : Nat) : Wins (F2 a b) 3 := by
  have h := sweep (a+2) (a+2+3+b) (a+2+3+b) (Nat.le_refl _)
  simpa only [Nat.le_add_left, F2, Wins] using h

#print axioms one
#print axioms three
end HunterNumberInterval.F2Win
