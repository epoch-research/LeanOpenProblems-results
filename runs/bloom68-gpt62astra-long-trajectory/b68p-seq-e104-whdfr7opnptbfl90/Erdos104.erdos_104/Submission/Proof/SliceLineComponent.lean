import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations

/-! # A principal open selecting the generic component

The selector is not an extra input equation. The power used to discard nilpotents
is unbounded; nothing in this file changes the degrees of a defining system.
-/
namespace Audit104.SliceLine

/-- On `q ≠ 0`, the equations of `I` force all equations of the specified
minimal prime. The same `q` works for the *whole* prime. -/
theorem exists_component_open {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I P : Ideal R} (hP : I.IsMinimalPrime P) :
    ∃ q ∉ P, ∀ a ∈ P, q * a ∈ I.radical := by
  classical
  let S := (I.finite_minimalPrimes_of_isNoetherianRing R).toFinset.erase P
  have hS (Q : Ideal R) : Q ∈ S ↔ Q ≠ P ∧ Q ∈ I.minimalPrimes := by simp [S]
  have step (Q : S) : ∃ r ∈ Q.val, r ∉ P := by
    apply SetLike.not_le_iff_exists.mp
    intro h
    obtain ⟨hne, hQ⟩ := (hS _).mp Q.2
    exact hne (le_antisymm h (hP.2 hQ.1 h))
  choose r hr hrP using step
  refine ⟨∏ Q, r Q, ?_, fun a ha ↦ ?_⟩
  · rw [hP.isPrime.prod_mem_iff]; aesop
  · rw [← I.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    rcases eq_or_ne Q P with rfl | hn
    · exact Q.mul_mem_left _ ha
    · let i : S := ⟨Q,(hS _).mpr ⟨hn,hQ⟩⟩
      exact Q.mul_mem_right _ ((hQ.isPrime.prod_mem_iff).mpr ⟨i,Finset.mem_univ i,hr i⟩)

/-- Field-valued consequence of the single open, valid after any coefficient extension. -/
theorem vanishes_on_component_open {R Ω : Type*} [CommRing R] [Field Ω]
    {I P : Ideal R} {q : R} (hq : ∀ a ∈ P, q * a ∈ I.radical)
    (w : R →+* Ω) (hw : I ≤ RingHom.ker w) (hn : w q ≠ 0) : P ≤ RingHom.ker w := by
  intro a ha
  obtain ⟨n,hn'⟩ := Ideal.mem_radical_iff.mp (hq a ha)
  have h : w ((q * a)^n) = 0 := hw hn'
  rw [map_pow, map_mul] at h
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h)).resolve_left hn

end Audit104.SliceLine
