import Submission.GPY.SingularConvergence

/-!
# A uniform lower bound for the singular-series tail

For primes beyond the tuple size, collisions can only increase the local
factor relative to the distinct-residue factor.  The distinct factors have a
summable `O_k(p⁻²)` deficit, giving a uniform lower bound for the full Euler
product in terms of any fixed finite cutoff.  This is one half of Gallagher's
mean-value argument; controlling the upward effect of collisions remains.
-/

open Filter Real Finset
open scoped BigOperators Topology

namespace GPY.SingularLower

open GPY.SingularSubsets GPY.SingularConvergence

/-- The tail of the reciprocal-square series, including `Y`. -/
noncomputable def reciprocalSquareTail (Y : ℕ) : ℝ :=
  ∑' q : ℕ, if Y ≤ q then 1 / (q : ℝ) ^ 2 else 0

theorem reciprocalSquareTail_nonneg (Y : ℕ) : 0 ≤ reciprocalSquareTail Y := by
  unfold reciprocalSquareTail
  apply tsum_nonneg
  intro q
  split_ifs <;> positivity

/-- The reciprocal-square tails vanish. -/
theorem tendsto_reciprocalSquareTail_zero :
    Tendsto reciprocalSquareTail atTop (𝓝 0) := by
  have hs : Summable (fun q : ℕ => 1 / (q : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hterm (q : ℕ) : Tendsto (fun Y : ℕ => if Y ≤ q then 1 / (q : ℝ) ^ 2 else 0)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (q + 1)] with Y hY
    simp [show ¬ Y ≤ q by omega]
  have hdom : ∀ᶠ Y : ℕ in atTop, ∀ q : ℕ,
      ‖if Y ≤ q then 1 / (q : ℝ) ^ 2 else 0‖ ≤ 1 / (q : ℝ) ^ 2 := by
    filter_upwards [] with Y q
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (q : ℝ) ^ 2)]
  have h := tendsto_tsum_of_dominated_convergence hs hterm hdom
  change Tendsto (fun Y : ℕ => ∑' q : ℕ, if Y ≤ q then 1 / (q : ℝ) ^ 2 else 0) atTop (𝓝 0)
  simpa using h

/-- Every finite reciprocal-square tail is bounded by the infinite tail. -/
theorem finite_reciprocalSquare_tail_le (Y N : ℕ) :
    (∑ q ∈ Finset.Ico Y N, 1 / (q : ℝ) ^ 2) ≤ reciprocalSquareTail Y := by
  classical
  let g : ℕ → ℝ := fun q => if Y ≤ q then 1 / (q : ℝ) ^ 2 else 0
  have hs : Summable g := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).indicator
      {q : ℕ | Y ≤ q}
    exact h.congr (fun q => by simp [Set.indicator_apply, g])
  have h := hs.sum_le_tsum (Finset.Ico Y N) (fun q hq => by dsimp [g]; split_ifs <;> positivity)
  have heq : (∑ q ∈ Finset.Ico Y N, g q) =
      ∑ q ∈ Finset.Ico Y N, 1 / (q : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro q hq
    simp [g, (Finset.mem_Ico.mp hq).1]
  rw [heq] at h
  exact h

/-- Every local singular-series factor is nonnegative for modulus at least 2. -/
theorem setLocalFactor_nonneg (q : ℕ) (S : Finset ℕ) (hq : 2 ≤ q) :
    0 ≤ setLocalFactor q S := by
  classical
  have hq0 : 0 < q := by omega
  have hsub : setResidues q S ⊆ Finset.range q := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.mod_lt n hq0)
  have hcard : (setResidues q S).card ≤ q := by
    simpa using Finset.card_le_card hsub
  have hcardR : ((setResidues q S).card : ℝ) ≤ q := by exact_mod_cast hcard
  unfold setLocalFactor
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 ≤ (1 - 1 / (q : ℝ)) ^ S.card := by
    apply pow_nonneg
    have : 1 / (q : ℝ) ≤ 1 := by
      simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ q))
    linarith
  exact div_nonneg (div_nonneg (sub_nonneg.mpr hcardR) hqR.le) hden

theorem primeFactor_nonneg (S : Finset ℕ) (q : ℕ) : 0 ≤ primeFactor S q := by
  unfold primeFactor
  split_ifs with hp
  · exact setLocalFactor_nonneg q S hp.two_le
  · norm_num

/-- Collisions reduce the number of occupied classes, hence can only increase
the local factor relative to the distinct-residue factor. -/
theorem distinctFactor_le_setLocalFactor (S : Finset ℕ) (q : ℕ) (hq : 2 ≤ q) :
    distinctFactor S.card q ≤ setLocalFactor q S := by
  classical
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqp : (0 : ℝ) < q := by linarith
  have hρ : ((setResidues q S).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (Finset.card_image_le (s := S) (f := fun h => h % q))
  have hden : 0 ≤ (1 - 1 / (q : ℝ)) ^ S.card := by
    apply pow_nonneg
    have : 1 / (q : ℝ) ≤ 1 := by
      simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hqR.le)
    linarith
  unfold distinctFactor setLocalFactor
  apply div_le_div_of_nonneg_right _ hden
  apply (le_div_iff₀ hqp).2
  field_simp
  linarith

/-- The prime-masked factor also dominates the distinct-residue factor, for
moduli beyond the tuple size. -/
theorem distinctFactor_le_primeFactor (S : Finset ℕ) (q : ℕ)
    (hq : 2 ≤ q) (hkq : S.card ≤ q) :
    distinctFactor S.card q ≤ primeFactor S q := by
  unfold primeFactor
  split_ifs with hp
  · exact distinctFactor_le_setLocalFactor S q hq
  · exact (distinctFactor_bounds S.card q hq hkq).2.1

/-- General product lower bound for factors in `[0,1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := by
      intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, (1 - f i) :=
      Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hfs i hi).2)
    have hprod := ih hfs
    have hmul := mul_le_mul_of_nonneg_left hprod hfa.1
    have hextra := mul_nonneg hsum (sub_nonneg.mpr hfa.2)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith

/-- The cutoff product over prime moduli less than `Y`. -/
noncomputable def cutoff (S : Finset ℕ) (Y : ℕ) : ℝ :=
  ∏ q ∈ Finset.range Y, primeFactor S q

theorem cutoff_nonneg (S : Finset ℕ) (Y : ℕ) : 0 ≤ cutoff S Y :=
  Finset.prod_nonneg (fun q hq => primeFactor_nonneg S q)

/-- Every finite tail product is bounded below by `1` minus a reciprocal-square
tail, uniformly over all sets of a fixed cardinality. -/
theorem finite_prime_tail_lower (S : Finset ℕ) (Y N : ℕ)
    (hY2 : 2 ≤ Y) (hYk : S.card ≤ Y) :
    1 - ((2 : ℝ) ^ S.card * (S.card : ℝ) ^ 2) * reciprocalSquareTail Y ≤
      ∏ q ∈ Finset.Ico Y N, primeFactor S q := by
  let C : ℝ := (2 : ℝ) ^ S.card * (S.card : ℝ) ^ 2
  let T := Finset.Ico Y N
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbase (q : ℕ) (hq : q ∈ T) :
      0 ≤ distinctFactor S.card q ∧ distinctFactor S.card q ≤ 1 ∧
        1 - distinctFactor S.card q ≤ C / (q : ℝ) ^ 2 := by
    have hq' := Finset.mem_Ico.mp hq
    exact distinctFactor_bounds S.card q (hY2.trans hq'.1) (hYk.trans hq'.1)
  have hprod : (∏ q ∈ T, distinctFactor S.card q) ≤ ∏ q ∈ T, primeFactor S q := by
    apply Finset.prod_le_prod (fun q hq => (hbase q hq).1)
    intro q hq
    have hq' := Finset.mem_Ico.mp hq
    exact distinctFactor_le_primeFactor S q (hY2.trans hq'.1) (hYk.trans hq'.1)
  have hsum : (∑ q ∈ T, (1 - distinctFactor S.card q)) ≤
      C * reciprocalSquareTail Y := by
    calc
      _ ≤ ∑ q ∈ T, C / (q : ℝ) ^ 2 := Finset.sum_le_sum (fun q hq => (hbase q hq).2.2)
      _ = C * ∑ q ∈ T, 1 / (q : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ ≤ C * reciprocalSquareTail Y :=
        mul_le_mul_of_nonneg_left (finite_reciprocalSquare_tail_le Y N) hC
  have hprod0 := one_sub_sum_le_prod T (distinctFactor S.card)
    (fun q hq => ⟨(hbase q hq).1, (hbase q hq).2.1⟩)
  linarith

/-- Uniform lower bound for the full singular series in terms of a fixed
cutoff, valid for every finite set of shifts. -/
theorem singularSeries_lower_cutoff (S : Finset ℕ) (Y : ℕ)
    (hY2 : 2 ≤ Y) (hYk : S.card ≤ Y) :
    cutoff S Y * (1 - ((2 : ℝ) ^ S.card * (S.card : ℝ) ^ 2) * reciprocalSquareTail Y) ≤
      singularSeries S := by
  apply ge_of_tendsto (tendsto_singularSeries_product S)
  filter_upwards [eventually_ge_atTop Y] with N hN
  have htail := finite_prime_tail_lower S Y N hY2 hYk
  have hprod := mul_le_mul_of_nonneg_left htail (cutoff_nonneg S Y)
  have hsplit := Finset.prod_Ico_consecutive (primeFactor S)
    (show 0 ≤ Y by omega) hN
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hsplit
  change cutoff S Y * (1 - ((2 : ℝ) ^ S.card * (S.card : ℝ) ^ 2) *
    reciprocalSquareTail Y) ≤ ∏ q ∈ Finset.range N, primeFactor S q
  rw [← hsplit]
  exact hprod

/-- Nonnegativity of the full singular series. -/
theorem singularSeries_nonneg (S : Finset ℕ) : 0 ≤ singularSeries S := by
  apply ge_of_tendsto (tendsto_singularSeries_product S)
  filter_upwards [] with N
  exact Finset.prod_nonneg (fun q hq => primeFactor_nonneg S q)

#print axioms tendsto_reciprocalSquareTail_zero
#print axioms setLocalFactor_nonneg
#print axioms distinctFactor_le_setLocalFactor
#print axioms one_sub_sum_le_prod
#print axioms finite_prime_tail_lower
#print axioms singularSeries_lower_cutoff
#print axioms singularSeries_nonneg

end GPY.SingularLower
