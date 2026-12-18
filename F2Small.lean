import F2Win
/- The exceptional losing pair. The certificate is a fixed antichain of lower
   bounds on possible rabbit positions, encoded as masks with bit zero on
   the left. All finite facts below reduce in the Lean kernel. -/
namespace HunterNumberInterval.F2Win

private abbrev Vertex := Fin 11

private def masks : List Nat :=
  [500, 504, 1000, 1512, 1896, 1960, 1008, 1520, 2000, 2016,
   491, 1908, 1972, 255, 383, 447, 831, 1343, 1823, 879,
   1391, 943, 1455, 1839, 1751, 1788, 991, 1503, 1999, 1787]

private def nbr (x : Vertex) : Nat :=
  [6, 5, 11, 20, 40, 208, 416, 352, 1728, 1280, 768][x.val]!

set_option maxHeartbeats 6000000

private theorem neighbors : ∀ x y : Vertex,
    (nbr x).testBit y.val = true ↔ (F2 3 0).adj x y = true := by
  decide +kernel

private def image (z : Nat) (a b : Vertex) : List Vertex → Nat
  | [] => 0
  | x :: xs => (if z.testBit x.val && x != a && x != b then nbr x else 0) |||
               image z a b xs

private theorem image_sound {z : Nat} {a b y : Vertex} (xs : List Vertex)
    (h : (image z a b xs).testBit y.val = true) :
    ∃ x : Vertex, z.testBit x.val = true ∧ x ≠ a ∧ x ≠ b ∧ (F2 3 0).adj x y = true := by
  induction xs with
  | nil => simp [image] at h
  | cons x xs ih =>
    rw [image, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        exact ⟨x, hcond.1.1, hcond.1.2, hcond.2, (neighbors x y).mp h⟩
      · simp at h
    · exact ih h

private def contains (z : Nat) : Bool :=
  masks.any (fun w => w &&& z == w)

private theorem closed : masks.all (fun z => (List.finRange 11).all (fun a =>
    (List.finRange 11).all (fun b => contains (image z a b (List.finRange 11))))) = true := by
  decide +kernel

private theorem inhabited : masks.all (fun z =>
    (List.finRange 11).any (fun x => z.testBit x.val)) = true := by
  decide +kernel

private theorem pad (S : List Vertex) (h : S.length ≤ 2) :
    ∃ a b : Vertex, ∀ x : Vertex, x ≠ a → x ≠ b → x ∉ S := by
  match S with
  | [] => exact ⟨0, 0, by simp⟩
  | [a] => exact ⟨a, a, by simp⟩
  | [a,b] => exact ⟨a, b, by simp +contextual⟩
  | _ :: _ :: _ :: _ => simp at h

private def invariant (Z : Vertex → Prop) : Prop :=
  ∃ z ∈ masks, ∀ x : Vertex, z.testBit x.val = true → Z x

theorem small : ¬ Wins (F2 3 0) 2 := by
  apply not_wins_of_invariant (F2 3 0) 2 invariant
  · exact ⟨500, List.Mem.head _, fun _ _ => trivial⟩
  · rintro Z S ⟨z,hz,hZ⟩ hS
    obtain ⟨a,b,hab⟩ := pad S hS
    have c := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp closed z hz) a (List.mem_finRange a)) b (List.mem_finRange b)
    unfold contains at c
    obtain ⟨w,hw,hle⟩ := List.any_eq_true.mp c
    have he := eq_of_beq hle
    refine ⟨w, hw, ?_⟩
    intro y hy
    have hh := congrArg (fun i : Nat => i.testBit y.val) he
    simp only [Nat.testBit_and, hy, Bool.true_and] at hh
    obtain ⟨x,hx,hxa,hxb,hxy⟩ := image_sound (y := y) (List.finRange 11) hh
    exact ⟨x,hZ x hx,hab x hxa hxb,hxy⟩
  · rintro Z ⟨z,hz,hZ⟩
    obtain ⟨x,_,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp inhabited z hz)
    exact ⟨x,hZ x hx⟩

#print axioms small
end HunterNumberInterval.F2Win
