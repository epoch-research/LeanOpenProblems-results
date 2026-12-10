import Submission.LowPoly

/-! Finite grids of distinct marked coordinates. -/
namespace E571.Low
noncomputable section
open MvPolynomial Finset Function

/-- Avoiding the diagonals allows one to take arms with pairwise different labels. -/
theorem distinct_grid {K T U : Type} [Field K] [Fintype T] [Fintype U]
    (R : MvPolynomial (T ⊕ U) K) (hn : R ≠ 0) :
    ∃ D Q : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F],
      Q < Fintype.card F → ∃ c : U → F, ∀ s : Finset F,
      D < s.card → ∃ w : T → F, Injective w ∧ (∀ i, w i ∈ s) ∧ aeval (Sum.elim w c) R ≠ 0 := by
  classical
  let b (i : T × T) : MvPolynomial (T ⊕ U) K :=
    if i.1 = i.2 then 1 else X (Sum.inl i.1) - X (Sum.inl i.2)
  have hb (i) : b i ≠ 0 := by by_cases hi : i.1 = i.2 <;> simp [b,hi,sub_eq_zero,X_inj]
  let P := R * ∏ i, b i
  have hp : P ≠ 0 := mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hb i))
  obtain ⟨D,hD⟩ := specialize_grid P hp
  refine ⟨D,P.totalDegree,fun F _ _ _ hq ↦ ?_⟩
  obtain ⟨c,hc⟩ := hD F hq
  refine ⟨c,fun s hs ↦ ?_⟩
  obtain ⟨w,hw,hh⟩ := hc (fun _ ↦ s) (fun _ ↦ hs)
  simp only [P, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hh
  refine ⟨w, fun {i j} he ↦ ?_, hw, hh.1⟩
  by_contra hij
  exact hh.2 (i,j) (mem_univ _) (by simp [b,hij,he])

end
end E571.Low
