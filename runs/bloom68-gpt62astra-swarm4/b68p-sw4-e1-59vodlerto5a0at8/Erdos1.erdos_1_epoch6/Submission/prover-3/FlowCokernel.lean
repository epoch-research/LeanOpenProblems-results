import Mathlib

namespace DSSCounter.Flow

/-- Pass a clearance bound for the image of an integer matrix to relations among
its coordinate generators in the finite cokernel. -/
theorem exists_cokernel_group (ι : Type) [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hdet : C.det ≠ 0) (D : ℤ)
    (h : ∀ c : ι → ℤ, (∀ i, |(C.mulVec c) i| ≤ 1) →
      C.mulVec c = 0 ∨ D ≤ |∑ i, (C.mulVec c) i|) :
    ∃ (G : Type) (_ : Fintype G) (_ : AddCommGroup G) (b : ι → G),
      Fintype.card G = C.det.natAbs ∧
        ∀ z : ι → ℤ, (∀ i, |z i| ≤ 1) → (∑ i, z i • b i) = 0 →
          z = 0 ∨ D ≤ |∑ i, z i| := by
  classical
  let f := Matrix.toLin' C
  let N := LinearMap.range f
  let G := (ι → ℤ) ⧸ N
  have hf : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero hdet
  have hcard : Nat.card G = C.det.natAbs := calc
    Nat.card G = (LinearMap.det f).natAbs :=
      (Submodule.natAbs_det_equiv N (LinearEquiv.ofInjective f hf)).symm
    _ = C.det.natAbs := congrArg Int.natAbs (LinearMap.det_toLin' C)
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr hdet)
  let _ := Fintype.ofFinite G
  let b : ι → G := fun i => N.mkQ (Pi.basisFun ℤ ι i)
  refine ⟨G, inferInstance, inferInstance, b, ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card] using hcard
  · intro z hz hrel
    have hrepr : (∑ i, z i • Pi.basisFun ℤ ι i) = z := by
      simpa only [Pi.basisFun_repr] using (Pi.basisFun ℤ ι).sum_repr z
    have hq : N.mkQ z = 0 := calc
      N.mkQ z = N.mkQ (∑ i, z i • Pi.basisFun ℤ ι i) := congrArg N.mkQ hrepr.symm
      _ = 0 := by simpa only [b, map_sum, map_smul] using hrel
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero N).mp hq)
    exact h c hz

end DSSCounter.Flow
