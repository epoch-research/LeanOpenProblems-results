import Submission.GPY.SingularSecondMoment

/-!
# Uniform second-moment control for every fixed cutoff

The exact first local mean and a pointwise `O_k(1/p)` estimate imply that
the second local mean is `1 + O_k(1/p²)`.  The finite CRT and the convergent
reciprocal-square series therefore give one constant, independent of the
prime cutoff, controlling its mean square in sufficiently large boxes.
-/

open Filter Real Finset
open scoped Topology BigOperators

namespace GPY.SingularSecondCRT

open GPY.SingularLocal GPY.SingularCRT GPY.SingularBoxes GPY.SingularDistinct
open GPY.SubsetCounting GPY.SingularSubsets GPY.SingularConvergence GPY.SingularLower
open GPY.GallagherLower GPY.SingularSecondMoment

/-- The exact local second mean, including repeated residue coordinates. -/
noncomputable def localSecond (k q : ℕ) : ℝ :=
  (∑ x : Fin k → Fin q, localFactor k x ^ 2) / (q : ℝ) ^ k

theorem localSecond_nonneg (k q : ℕ) : 0 ≤ localSecond k q := by
  unfold localSecond
  exact div_nonneg (Finset.sum_nonneg (fun x hx => sq_nonneg _))
    (pow_nonneg (Nat.cast_nonneg q) k)

theorem localSecond_le (k q : ℕ) (hq : 2 ≤ q) :
    localSecond k q ≤ 1 + (localConstant k / (q : ℝ)) ^ 2 := by
  have hp : (0 : ℝ) < (q : ℝ) ^ k := pow_pos (by exact_mod_cast (show 0 < q by omega)) _
  apply (div_le_iff₀ hp).2
  have h := sum_localFactor_sq_le k q hq
  nlinarith

/-- The complete-CRT-period second mean factors into the local second means. -/
theorem complete_period_square_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hpair : Pairwise (fun i j => Nat.Coprime (q i) (q j))) (k : ℕ) :
    (∑ x : Fin k → Fin (∏ i, q i),
      finiteEulerProduct q hq k (∏ i, q i) x ^ 2) /
        ((∏ i, q i : ℕ) : ℝ) ^ k = ∏ i, localSecond k (q i) := by
  classical
  let hp : ∀ i, 0 < q i := fun i => by have := hq i; omega
  let e := tupleResidueEquiv q hp hpair k
  let F : (∀ i, Fin k → Fin (q i)) → ℝ := fun y =>
    ∏ i, localFactor k (y i) ^ 2
  have hsum : (∑ x : Fin k → Fin (∏ i, q i), F (e x)) =
      ∑ y : ∀ i, Fin k → Fin (q i), F y := e.sum_comp F
  have hlocal : (∑ y : ∀ i, Fin k → Fin (q i), F y) =
      ∏ i, (∑ y : Fin k → Fin (q i), localFactor k y ^ 2) := by
    symm
    exact Fintype.prod_sum (fun i y => localFactor k y ^ 2)
  have hnum : (∑ x : Fin k → Fin (∏ i, q i),
      finiteEulerProduct q hq k (∏ i, q i) x ^ 2) =
      ∏ i, (∑ y : Fin k → Fin (q i), localFactor k y ^ 2) := by
    calc
      _ = ∑ x : Fin k → Fin (∏ i, q i), F (e x) := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [finiteEulerProduct, F]
        rw [Finset.prod_pow]
        congr 1
      _ = ∑ y : ∀ i, Fin k → Fin (q i), F y := hsum
      _ = _ := hlocal
  have hden : ((∏ i, q i : ℕ) : ℝ) ^ k = ∏ i, (q i : ℝ) ^ k := by
    rw [Finset.prod_pow, Nat.cast_prod]
  rw [hnum, hden]
  simp only [localSecond, Finset.prod_div_distrib]

/-- A finite, positive bound independent of the cutoff. -/
noncomputable def secondBound (k : ℕ) : ℝ :=
  Real.exp ((localConstant k) ^ 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)

theorem secondBound_pos (k : ℕ) : 0 < secondBound k := Real.exp_pos _

/-- Every finite family of distinct positive moduli has a uniformly bounded
product of local second moments. -/
theorem prod_localSecond_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (hinj : Function.Injective q) (k : ℕ) :
    (∏ i, localSecond k (q i)) ≤ secondBound k := by
  classical
  let c : ℝ := localConstant k
  let s : Finset ℕ := Finset.univ.image q
  have hsum : (∑ i, (c / (q i : ℝ)) ^ 2) ≤
      c ^ 2 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
    have hseries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hmajor := hseries.sum_le_tsum s (fun n hn => by positivity)
    have heq : (∑ i, (c / (q i : ℝ)) ^ 2) =
        c ^ 2 * ∑ n ∈ s, 1 / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      change (∑ i, (c / (q i : ℝ)) ^ 2) =
        ∑ n ∈ Finset.univ.image q, c ^ 2 * (1 / (n : ℝ) ^ 2)
      rw [Finset.sum_image hinj.injOn]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmajor (sq_nonneg c)
  calc
    _ ≤ ∏ i, (1 + (c / (q i : ℝ)) ^ 2) := by
      apply Finset.prod_le_prod (fun i hi => localSecond_nonneg k (q i))
      intro i hi
      exact localSecond_le k (q i) (hq i)
    _ ≤ ∏ i, Real.exp ((c / (q i : ℝ)) ^ 2) := by
      apply Finset.prod_le_prod (fun i hi => by positivity)
      intro i hi
      simpa only [add_comm] using Real.add_one_le_exp ((c / (q i : ℝ)) ^ 2)
    _ = Real.exp (∑ i, (c / (q i : ℝ)) ^ 2) := (Real.exp_sum _ _).symm
    _ ≤ secondBound k := Real.exp_le_exp.mpr hsum

/-- The complete-period second mean of the prime cutoff is bounded by a
constant which depends on `k` but not on the cutoff. -/
theorem cutoff_period_square_mean_le (Y k : ℕ) :
    let q : primesBelow Y → ℕ := fun p => p.val
    let hq : ∀ p, 2 ≤ q p := fun p => (Finset.mem_filter.mp p.property).2.two_le
    (∑ x : Fin k → Fin (∏ p, q p),
      finiteEulerProduct q hq k (∏ p, q p) x ^ 2) /
        ((∏ p, q p : ℕ) : ℝ) ^ k ≤ secondBound k := by
  classical
  dsimp only
  let q : primesBelow Y → ℕ := fun p => p.val
  have hq : ∀ p, 2 ≤ q p := fun p => (Finset.mem_filter.mp p.property).2.two_le
  have hinj : Function.Injective q := fun p r h => Subtype.ext h
  have hpair : Pairwise (fun p r => Nat.Coprime (q p) (q r)) := by
    intro p r hne
    have hp : (q p).Prime := (Finset.mem_filter.mp p.property).2
    have hr : (q r).Prime := (Finset.mem_filter.mp r.property).2
    exact (Nat.coprime_primes hp hr).2 (fun h => hne (hinj h))
  rw [complete_period_square_mean q hq hpair k]
  exact prod_localSecond_le q hq hinj k

/-- The normalized sum of squared cutoffs over actual GPY window subsets. -/
noncomputable def cutoffSquareSubsetMean (H k Y : ℕ) : ℝ :=
  (∑ S ∈ (Finset.Icc 1 H).powersetCard k, cutoff S Y ^ 2) / (H : ℝ) ^ k

/-- The cutoff-square subset mean is eventually bounded by one constant
independent of `Y` (although the threshold may depend on `Y`). -/
theorem eventually_cutoffSquareSubsetMean_le (Y k : ℕ) :
    ∀ᶠ H : ℕ in atTop, cutoffSquareSubsetMean H k Y ≤ 2 * secondBound k := by
  classical
  let q : primesBelow Y → ℕ := fun p => p.val
  have hq : ∀ p, 2 ≤ q p := fun p => (Finset.mem_filter.mp p.property).2.two_le
  let Q : ℕ := ∏ p, q p
  have hQ : 0 < Q := Finset.prod_pos (by intro p hp; have := hq p; omega)
  let F : (Fin k → Fin Q) → ℝ := fun x => (finiteEulerProduct q hq k Q x) ^ 2
  let M : ℝ := (∑ x : Fin k → Fin Q, F x) / (Q : ℝ) ^ k
  have hM : M ≤ secondBound k := by
    exact cutoff_period_square_mean_le Y k
  have hMlt : M < 2 * secondBound k := by linarith [secondBound_pos k]
  have hlim := tendsto_mean_box hQ k F
  change Tendsto (fun H : ℕ =>
    (∑ x : Fin k → Fin H, F (reduceTuple hQ x)) / (H : ℝ) ^ k) atTop (𝓝 M) at hlim
  have hevent := hlim.eventually (Iio_mem_nhds hMlt)
  filter_upwards [hevent] with H hH
  let P := (Finset.Icc 1 H).powersetCard k
  let D := distinctTuples H k
  let Fbox : (Fin k → Fin H) → ℝ := fun x => (finiteEulerProduct q hq k H x) ^ 2
  have hreduction (x : Fin k → Fin H) : F (reduceTuple hQ x) = Fbox x := by
    dsimp [F, Fbox]
    rw [finiteEulerProduct_reduce q hq k H x]
  have hsum : (∑ x : Fin k → Fin H, F (reduceTuple hQ x)) = ∑ x, Fbox x := by
    exact Finset.sum_congr rfl (fun x hx => hreduction x)
  rw [hsum] at hH
  have hsubset0 : 0 ≤ ∑ S ∈ P, cutoff S Y ^ 2 :=
    Finset.sum_nonneg (fun S hS => sq_nonneg _)
  have hfact : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hordered := sum_distinct_eq_factorial_sum_window H k (fun S => cutoff S Y ^ 2)
  have hrestrict : (∑ x ∈ D, Fbox x) ≤ ∑ x : Fin k → Fin H, Fbox x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro x hx hnot
    exact sq_nonneg _
  have heq : (∑ x ∈ D, cutoff ((tupleSet x).map (windowEmbedding H)) Y ^ 2) =
      ∑ x ∈ D, Fbox x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxin : Function.Injective x := (Finset.mem_filter.mp hx).2
    dsimp [Fbox]
    rw [cutoff_eq_setEulerProduct, setEulerProduct_window_tuple q hq H k x hxin]
  have hcompare : (∑ S ∈ P, cutoff S Y ^ 2) ≤ ∑ x : Fin k → Fin H, Fbox x := by
    have hprod : (∑ S ∈ P, cutoff S Y ^ 2) ≤
        (k.factorial : ℝ) * ∑ S ∈ P, cutoff S Y ^ 2 := by nlinarith
    rw [← hordered, heq] at hprod
    exact hprod.trans hrestrict
  have hdiv := div_le_div_of_nonneg_right hcompare (pow_nonneg (Nat.cast_nonneg H) k)
  change (∑ S ∈ P, cutoff S Y ^ 2) / (H : ℝ) ^ k ≤ 2 * secondBound k
  exact hdiv.trans hH.le

#print axioms localSecond_le
#print axioms complete_period_square_mean
#print axioms prod_localSecond_le
#print axioms cutoff_period_square_mean_le
#print axioms eventually_cutoffSquareSubsetMean_le

end GPY.SingularSecondCRT
