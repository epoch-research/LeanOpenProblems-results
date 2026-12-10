import Submission.ER

/-! Choosing three points from a homogeneous embedding for pairs. -/
namespace Erdos595.Sizes

theorem large_triangle.{u} : ∃ (A : Type u) (_ : LinearOrder A), WellFoundedLT A ∧
    ∀ q : A → A → ℕ, ∃ a b c : A, a < b ∧ b < c ∧ q c b = q b a ∧ q b a = q c a := by
  obtain ⟨A, hA, hwf, hpart⟩ :=
    Erdos595.ER.exists_tuple_partition 2 (ULift.{u} ℕ) (ULift.{u} (Fin 3))
  let _ := hA
  refine ⟨A, hA, hwf, fun q ↦ ?_⟩
  let d (t : Fin 2 ↪o A) : ULift.{u} ℕ := ⟨q (t 1) (t 0)⟩
  obtain ⟨f, i, hf⟩ := hpart d
  let g : Fin 3 ↪o ULift.{u} (Fin 3) := ULift.orderIso.symm.toOrderEmbedding
  let h : Fin 3 ↪o A := g.trans f
  refine ⟨h 0, h 1, h 2, h.strictMono (by decide), h.strictMono (by decide), ?_, ?_⟩
  · exact (congrArg ULift.down (hf ((Fin.succAboveOrderEmb 0).trans g))).trans
      (congrArg ULift.down (hf ((Fin.succAboveOrderEmb 2).trans g))).symm
  · exact (congrArg ULift.down (hf ((Fin.succAboveOrderEmb 2).trans g))).trans
      (congrArg ULift.down (hf ((Fin.succAboveOrderEmb 1).trans g))).symm

end Erdos595.Sizes
