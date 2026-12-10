import Mathlib

/-!
A concrete generic-point avoidance lemma. Once Chevalley has presented the bad
coefficient locus by `ConstructibleSetData`, proving that it misses the generic
point produces a single nonzero exceptional polynomial. No point-count or
quantitative elimination theorem is hidden in this step.
-/

open scoped BigOperators
open PrimeSpectrum

namespace Submission.Lower.Geometry

/-- A constructible subset of the spectrum of a domain that misses the generic
point is contained in the zero locus of a nonzero element. In the application
`R` is the polynomial ring of edge-equation coefficients over `ZMod 2`. -/
theorem exists_nonzero_vanishing_of_generic_notMem {R : Type*}
    [CommRing R] [IsDomain R] (S : ConstructibleSetData R)
    (hη : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∉ S.toSet) :
    ∃ h : R, h ≠ 0 ∧ ∀ P ∈ S.toSet, h ∈ P.asIdeal := by
  classical
  have hbasic (C : {C // C ∈ S}) :
      ∃ h : R, h ≠ 0 ∧ ∀ P ∈ C.val.toSet, h ∈ P.asIdeal := by
    by_cases hf : C.val.f = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      intro P hP
      simp [BasicConstructibleSetData.toSet, hf] at hP
    · have hg : ∃ i, C.val.g i ≠ 0 := by
        by_contra! hz
        apply hη
        apply Set.mem_iUnion.mpr
        refine ⟨C.val, Set.mem_iUnion.mpr ⟨C.property, ?_⟩⟩
        simp [BasicConstructibleSetData.toSet, mem_zeroLocus, hz, hf]
      obtain ⟨i, hi⟩ := hg
      refine ⟨C.val.g i, hi, ?_⟩
      intro P hP
      exact hP.1 (Set.mem_range_self i)
  choose h hne hmem using hbasic
  refine ⟨∏ C, h C, Finset.prod_ne_zero_iff.mpr (fun C _ => hne C), ?_⟩
  intro P hP
  obtain ⟨C, hC, hPC⟩ : ∃ C ∈ S, P ∈ C.toSet := by
    simpa only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] using hP
  apply Ideal.IsPrime.prod_mem_iff.mpr
  exact ⟨⟨C, hC⟩, Finset.mem_univ _, hmem ⟨C, hC⟩ P hPC⟩

end Submission.Lower.Geometry
