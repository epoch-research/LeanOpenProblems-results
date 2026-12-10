import Submission.Proof.Work6.Step
import Submission.Proof.Work6.Group

/-! # A weighted finite fundamental lemma, with a single summed divisor error

No independence of local conditions in the sample of positions is assumed. The function `err`
may bound the deviations of the corresponding single divisibility row sums, uniformly on the
squarefree divisors of the product of the selected primes. The proof propagates errors on
*disjoint* subset supports, so there is no multiplicity factor when summing `err`.
-/
namespace LocalBrun6
open Finset

/-- The level needed in this elementary form of the fundamental lemma. -/
def localLevel (z : ℕ) : ℕ := (4 * (z+2)^2)^7000

/-- More precise form: the error sum uses only actual squarefree subset products. -/
lemma local_sieve_subsets {X : Type*} (T : Finset X) (w : X → ℝ) (H : X → Finset ℕ)
    (S : Finset ℕ) (g err : ℕ → ℝ) (m : ℝ) (z : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hz : ∀ p ∈ S, p ≤ z) (hw : ∀ t ∈ T, 0 ≤ w t) (hm : 0 ≤ m)
    (hg : ∀ p ∈ S, 0 ≤ g p) (hg' : ∀ p ∈ S, g p ≤ 3/4) (hdim : ∀ p ∈ S, g p ≤ 4/(p : ℝ))
    (he : ∀ d, 0 ≤ err d) (hrows : ∀ J ⊆ S, |count T w H ∅ J - m * mass g J| ≤ err (modProd J)) :
    |count T w H S ∅ - m * volume g S| ≤ m * volume g S * eps 0 +
      ∑ J ∈ S.powerset with modProd J ≤ localLevel z, err (modProd J) := by
  classical
  have hb (j : ℕ) : Approx T w H m g err S ∅ j 1 := by
    intro U hU hdis
    have hu := hrows U hU
    have hnn : 0 ≤ m * mass g U * eps j := mul_nonneg
      (mul_nonneg hm (mass_nonneg g U fun p h => hg p (hU h))) (eps_nonneg j)
    have heq : errSum err ∅ U 1 = err (modProd U) := by
      have hf : (∅ : Finset ℕ).powerset.filter (fun J => modProd J ≤ 1) = {∅} := by
        ext J; simp only [mem_filter, mem_powerset, mem_singleton, subset_empty]; constructor
        · exact And.left
        · rintro rfl; simp [modProd]
      simp only [errSum, hf, sum_singleton, union_empty]
    rw [heq]
    simpa [volume] using (hu.trans (le_add_of_nonneg_left hnn))
  obtain ⟨D, hD, hA⟩ := groupBound (Approx T w H m g err S) S g z hp hz hdim hb
    (approx_step T w H hm hw g err S hg hg' he)
  have h := hA ∅ (empty_subset S) (by simp)
  simp only [mass, prod_empty, mul_one, errSum, empty_union] at h
  apply h.trans
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (fun J hJ => mem_filter.mpr ⟨(mem_filter.mp hJ).1, ((mem_filter.mp hJ).2).trans hD⟩)
    fun _ _ _ => he _

/-- Absolute counting estimate, in terms of an unweighted sum of row-error bounds. -/
lemma local_sieve {X : Type*} (T : Finset X) (w : X → ℝ) (H : X → Finset ℕ)
    (S : Finset ℕ) (g err : ℕ → ℝ) (m : ℝ) (z : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hz : ∀ p ∈ S, p ≤ z) (hw : ∀ t ∈ T, 0 ≤ w t) (hm : 0 ≤ m)
    (hg : ∀ p ∈ S, 0 ≤ g p) (hg' : ∀ p ∈ S, g p ≤ 3/4) (hdim : ∀ p ∈ S, g p ≤ 4/(p : ℝ))
    (he : ∀ d, 0 ≤ err d) (hrows : ∀ J ⊆ S, |count T w H ∅ J - m * mass g J| ≤ err (modProd J)) :
    |count T w H S ∅ - m * volume g S| ≤ m * volume g S / 2 + ∑ d ∈ Icc 1 (localLevel z), err d := by
  classical
  apply (local_sieve_subsets T w H S g err m z hp hz hw hm hg hg' hdim he hrows).trans
  apply add_le_add
  · rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hm (volume_nonneg g S hg'))
    simpa only [one_div] using eps_le_half 0
  · let F := S.powerset.filter (fun J => modProd J ≤ localLevel z)
    have hprod (J : Finset ℕ) (hJ : J ∈ F) : (modProd J).primeFactors = J :=
      Nat.primeFactors_prod fun p h => hp p ((mem_powerset.mp (mem_filter.mp hJ).1) h)
    have hi : Set.InjOn modProd (↑F) := fun J hJ K hK h => by
      rw [← hprod J hJ, h, hprod K hK]
    have hs : F.image modProd ⊆ Icc 1 (localLevel z) := by
      intro d hd
      obtain ⟨J,hJ,rfl⟩ := mem_image.mp hd
      exact mem_Icc.mpr ⟨prod_pos (fun p h => (hp p ((mem_powerset.mp (mem_filter.mp hJ).1) h)).pos),
        (mem_filter.mp hJ).2⟩
    calc
      _ = ∑ d ∈ F.image modProd, err d := (sum_image (f := err) hi).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun d _ _ => he d

end LocalBrun6
