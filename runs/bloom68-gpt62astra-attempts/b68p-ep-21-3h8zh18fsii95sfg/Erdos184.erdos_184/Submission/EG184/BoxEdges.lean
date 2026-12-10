import Submission.EG184.Jobs

/-! # Exact multiset partition of a box by its used edges -/

open SimpleGraph

namespace EG184

variable {V : Type*} [Fintype V]

open Classical in
/-- The used subgraph lies in the box. Every edge left after subtracting it
has both ends in `P`, so lifting from the induced graph loses no edges. -/
theorem box_edgeFinset_partition {G U : SimpleGraph V} {S P : Finset V} (hSP : S ⊆ P)
    (hUG : U ≤ G) (hUS : ∀ x y, U.Adj x y → x ∈ S ∧ y ∈ S) :
    let J := ((box G S P) \ U).induce (P : Set V)
    (box G S P).edgeFinset.val = J.edgeFinset.val.map (Sym2.map (Subtype.val : P → V)) +
      U.edgeFinset.val := by
  classical
  let B := box G S P
  have hUB : U ≤ B := by
    intro x y hxy
    obtain ⟨hx, hy⟩ := hUS x y hxy
    exact ⟨hUG hxy, hSP hx, hSP hy, Or.inl hx⟩
  have hP : (B \ U).edgeFinset ⊆ P.sym2 := by
    intro e
    induction e using Sym2.ind with
    | h x y =>
      intro he
      have hxy : (B \ U).Adj x y := mem_edgeFinset.mp he
      exact Finset.mk_mem_sym2_iff.mpr ⟨hxy.1.2.1, hxy.1.2.2.1⟩
  change B.edgeFinset.val = (shoreLeft (B \ U) P).edgeFinset.val.map _ + U.edgeFinset.val
  rw [edgeFinset_induce_lift, Finset.inter_eq_left.mpr hP, edgeFinset_sdiff, Finset.sdiff_val,
    tsub_add_cancel_of_le (Finset.val_le_iff.mpr (edgeFinset_mono hUB))]

end EG184
