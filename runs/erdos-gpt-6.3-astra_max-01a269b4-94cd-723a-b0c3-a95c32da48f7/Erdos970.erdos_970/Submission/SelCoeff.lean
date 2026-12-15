import Submission.SelCoeffNorm
import Submission.SelCoeffSq

/-!
# Upper sieve for a general finite set of squarefree indices

The key point for the coefficient bound is that we may take the divisor closure
before applying Selberg's construction. It does not enlarge the allowed support
of the square. `SelCoeff.exists_normalized` lets us use the original mass both
for the value on clean integers (before squaring) and for the formal main term
(after squaring), even if the mass increased on taking the closure.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset SelCoeff

/-- Existence of an upper weight with main term mass^-1 and support & size control. -/
theorem sieveCoeffs (T : Finset ℕ) (h1 : 1 ∈ T) (ht : ∀ d ∈ T, Squarefree d) :
    ∃ w : ℕ → ℝ,
      (∀ m : ℕ, w m ≠ 0 → ∃ d ∈ T, ∃ e ∈ T, m ∣ Nat.lcm d e) ∧
      (∀ m : ℕ, |w m| ≤ (m.divisors.card:ℝ)^2 * (mass T)^2) ∧
      (∀ (x : ℝ) (a : ℤ) (d z : ℕ),
        (∀ i ∈ T, ∀ p ∈ i.primeFactors, p < z) →
        (∀ p ∈ Nat.primesBelow z, ¬ p ∣ d) →
        ∀ U : Finset ℕ, (∀ m : ℕ, w m ≠ 0 → m ∈ U) →
        (mass T)^2 * col x a d z ≤ ∑ m ∈ U, w m * countMod x a (d*m)) ∧
      (∀ U : Finset ℕ, (∀ m : ℕ, w m ≠ 0 → m ∈ U) →
        ∑ m ∈ U, w m / m = mass T)
    := by
  let S := T.biUnion Nat.divisors
  have hsub : T ⊆ S := fun i hi ↦ mem_biUnion.mpr
    ⟨i, hi, Nat.mem_divisors_self i (ht i hi).ne_zero⟩
  have hdvd {i : ℕ} (hi : i ∈ S) : ∃ d ∈ T, i ∣ d := by
    obtain ⟨d, hd, hid⟩ := mem_biUnion.mp hi
    exact ⟨d, hd, Nat.dvd_of_mem_divisors hid⟩
  have hS : Family S := by
    refine ⟨hsub h1, ?_, ?_⟩
    · intro i hi
      obtain ⟨d, hd, hid⟩ := hdvd hi
      exact Squarefree.squarefree_of_dvd hid (ht d hd)
    · intro i j hi hji
      obtain ⟨d, hd, hid⟩ := hdvd hi
      exact mem_biUnion.mpr ⟨d, hd, Nat.mem_divisors.mpr ⟨hji.trans hid, (ht d hd).ne_zero⟩⟩
  have hM : 1 ≤ mass T := by
    simpa [mass] using single_le_sum (f := fun i : ℕ ↦ 1 / (i.totient : ℝ))
      (fun _ _ ↦ by positivity) h1
  have hMS : mass T ≤ mass S := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  obtain ⟨u, hu, hub, hq⟩ := exists_normalized hS hM hMS
  refine ⟨weights S u, ?_, weights_size hS hub, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, hi, j, hj, rfl⟩ := weights_support hm
    obtain ⟨d, hd, hid⟩ := hdvd hi
    obtain ⟨e, he, hje⟩ := hdvd hj
    exact ⟨d, hd, e, he, Nat.lcm_dvd (Nat.dvd_lcm_of_dvd_left hid e)
      (Nat.dvd_lcm_of_dvd_right hje d)⟩
  · intro x a d z hz hd U hU
    refine col_le hS.one hu x a d z ?_ hd U hU
    intro i hi p hp hpi
    obtain ⟨r, hr, hir⟩ := hdvd hi
    have hpr := Nat.mem_primeFactors.mpr ⟨hp, hpi.trans hir, (ht r hr).ne_zero⟩
    exact Nat.mem_primesBelow.mpr ⟨hz r hr p hpr, hp⟩
  · intro U hU
    exact (weights_mean U hU).trans hq

end E970
