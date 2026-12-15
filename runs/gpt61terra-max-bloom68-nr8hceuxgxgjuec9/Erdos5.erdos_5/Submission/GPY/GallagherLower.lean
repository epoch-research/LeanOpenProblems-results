import Submission.GPY.SingularLower

/-!
# The lower half of Gallagher's singular-series mean

Combining the exact finite-cutoff mean with a uniform lower bound for the
Euler-product tail proves that the normalized singular-series subset mean
has liminf at least `1/k!`.  This is unconditional and axiom-clean.  It is
not the full Gallagher theorem: an upper bound controlling collision-heavy
tuples is still required.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.GallagherLower

open GPY.SingularSubsets GPY.SingularConvergence GPY.SingularLower

/-- The primes strictly below a fixed finite cutoff. -/
noncomputable def primesBelow (Y : ℕ) : Finset ℕ :=
  (Finset.range Y).filter Nat.Prime

/-- The finite cutoff product coincides with the finite Euler product used
in the previously proved subset mean. -/
theorem cutoff_eq_setEulerProduct (S : Finset ℕ) (Y : ℕ) :
    cutoff S Y = setEulerProduct (fun p : primesBelow Y => p.val) S := by
  classical
  unfold cutoff primeFactor setEulerProduct
  rw [← Finset.prod_filter]
  symm
  exact Finset.prod_coe_sort (primesBelow Y) (fun q => setLocalFactor q S)

/-- For each fixed prime cutoff, the mean of the cutoff product over window
subsets is `1/k!`. -/
theorem tendsto_cutoff_subset_mean (Y k : ℕ) :
    Tendsto (fun H : ℕ =>
      (∑ S ∈ (Finset.Icc 1 H).powersetCard k, cutoff S Y) / (H : ℝ) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  classical
  let q : primesBelow Y → ℕ := fun p => p.val
  have hp (p : primesBelow Y) : (q p).Prime := (Finset.mem_filter.mp p.property).2
  have hq : ∀ p, 2 ≤ q p := fun p => (hp p).two_le
  have hpair : Pairwise (fun p r => Nat.Coprime (q p) (q r)) := by
    intro p r hne
    apply (Nat.coprime_primes (hp p) (hp r)).2
    intro heq
    apply hne
    exact Subtype.ext heq
  have h := tendsto_window_subsets_finiteEulerProduct_mean q hq hpair k
  simpa only [cutoff_eq_setEulerProduct] using h

/-- The full singular-series mean over the GPY subset window. -/
noncomputable def singularSubsetMean (H k : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Icc 1 H).powersetCard k, singularSeries S) / (H : ℝ) ^ k

/-- The normalized mean is bounded below by the cutoff mean times a uniform
large-prime tail factor. -/
theorem cutoff_mean_le_singular_mean (H k Y : ℕ) (hY2 : 2 ≤ Y) (hYk : k ≤ Y) :
    (1 - ((2 : ℝ) ^ k * (k : ℝ) ^ 2) * reciprocalSquareTail Y) *
      ((∑ S ∈ (Finset.Icc 1 H).powersetCard k, cutoff S Y) / (H : ℝ) ^ k) ≤
    singularSubsetMean H k := by
  classical
  let a : ℝ := 1 - ((2 : ℝ) ^ k * (k : ℝ) ^ 2) * reciprocalSquareTail Y
  let P := (Finset.Icc 1 H).powersetCard k
  have heach : ∀ S ∈ P, cutoff S Y * a ≤ singularSeries S := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hb := singularSeries_lower_cutoff S Y hY2 (by simpa [hcard] using hYk)
    simpa only [hcard, a] using hb
  have hsum := Finset.sum_le_sum heach
  have hdiv := div_le_div_of_nonneg_right hsum (pow_nonneg (Nat.cast_nonneg H) k)
  change a * ((∑ S ∈ P, cutoff S Y) / (H : ℝ) ^ k) ≤
    (∑ S ∈ P, singularSeries S) / (H : ℝ) ^ k
  calc
    _ = (∑ S ∈ P, cutoff S Y * a) / (H : ℝ) ^ k := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := hdiv

/-- **Unconditional lower half of Gallagher:** for every fixed `k`, the
singular-series mean over `k`-subsets of `{1,...,H}` is eventually greater
than any constant strictly below `1/k!`. -/
theorem eventually_singularSubsetMean_gt (k : ℕ) (c : ℝ)
    (hc : c < 1 / (k.factorial : ℝ)) :
    ∀ᶠ H : ℕ in atTop, c < singularSubsetMean H k := by
  let a : ℝ := 1 / (k.factorial : ℝ)
  let C : ℝ := (2 : ℝ) ^ k * (k : ℝ) ^ 2
  have hlim : Tendsto (fun Y : ℕ => (1 - C * reciprocalSquareTail Y) * a)
      atTop (𝓝 a) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := (h1.sub (tendsto_reciprocalSquareTail_zero.const_mul C)).mul_const a
    simpa using h
  have hgood := hlim.eventually (Ioi_mem_nhds hc)
  obtain ⟨Y, hgoodY, hlarge⟩ := (hgood.and (eventually_ge_atTop (max 2 k))).exists
  have hY2 : 2 ≤ Y := (le_max_left 2 k).trans hlarge
  have hYk : k ≤ Y := (le_max_right 2 k).trans hlarge
  let b : ℝ := 1 - C * reciprocalSquareTail Y
  have hcut := tendsto_cutoff_subset_mean Y k
  have hlower : Tendsto (fun H : ℕ => b *
      ((∑ S ∈ (Finset.Icc 1 H).powersetCard k, cutoff S Y) / (H : ℝ) ^ k))
      atTop (𝓝 (b * a)) := hcut.const_mul b
  have hevent := hlower.eventually (Ioi_mem_nhds hgoodY)
  filter_upwards [hevent] with H hH
  exact hH.trans_le (cutoff_mean_le_singular_mean H k Y hY2 hYk)

#print axioms cutoff_eq_setEulerProduct
#print axioms tendsto_cutoff_subset_mean
#print axioms cutoff_mean_le_singular_mean
#print axioms eventually_singularSubsetMean_gt

end GPY.GallagherLower
