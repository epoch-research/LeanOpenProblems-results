import Submission.Dyadic371
import Submission.CofactorSieve371
import Submission.Unconditional371

/-!
# Cofactor matching reduction for Erdős 371

This file groups the signed comparisons by the cofactor of the larger prime
factor.  Cancellation within every group would suffice for the density
conjecture, but the required asymptotic cancellation is not proved here.
-/

namespace Erdos371CofactorMatching

/-- Cofactor of the larger of the two consecutive greatest prime factors. -/
def label (n : ℕ) : ℕ :=
  if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then
    (n + 1) / Nat.maxPrimeFac (n + 1)
  else n / Nat.maxPrimeFac n

/-- Signed excess of rises over falls with a fixed cofactor label. -/
def row (N a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 N, if label n = a then (Erdos371Dyadic.sign n : ℝ) else 0

/-- The number of vertices left unmatched by pairing opposite signs within
    each cofactor class, expressed as a finite sum of absolute row biases. -/
noncomputable def defect (N : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Ico 1 N).image label, |row N a|

/-- Grouping by cofactor preserves the total signed comparison sum. -/
theorem sum_rows (N : ℕ) :
    (∑ a ∈ (Finset.Ico 1 N).image label, row N a) =
      (Erdos371Dyadic.signSum N : ℝ) := by
  classical
  unfold row Erdos371Dyadic.signSum
  rw [Int.cast_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  simp [Finset.sum_ite_eq, Finset.mem_image_of_mem label hn]

/-- The total sign bias is bounded by the unmatched cofactor-class mass. -/
theorem abs_signSum_le_defect (N : ℕ) :
    |(Erdos371Dyadic.signSum N : ℝ)| ≤ defect N := by
  rw [← sum_rows N]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Sublinear matching defect would imply the conjectured ordinary density.
    The hypothesis is not established in this file. -/
theorem hasDensity_of_defect_sublinear
    (h : Filter.Tendsto (fun N : ℕ => defect N / (N : ℝ)) Filter.atTop (nhds 0)) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) := by
  apply Erdos371Dyadic.hasDensity_iff_sign_mean.mpr
  have hneg : Filter.Tendsto (fun N : ℕ => -(defect N / (N : ℝ)))
      Filter.atTop (nhds 0) := by simpa using h.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg h ?_ ?_
  · intro N
    have hb : |(Erdos371Dyadic.signSum N : ℝ) / (N : ℝ)| ≤ defect N / (N : ℝ) := by
      rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)]
      exact div_le_div_of_nonneg_right (abs_signSum_le_defect N) (Nat.cast_nonneg N)
    exact (abs_le.mp hb).1
  · intro N
    have hb : |(Erdos371Dyadic.signSum N : ℝ) / (N : ℝ)| ≤ defect N / (N : ℝ) := by
      rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)]
      exact div_le_div_of_nonneg_right (abs_signSum_le_defect N) (Nat.cast_nonneg N)
    exact (abs_le.mp hb).2


/-- Except for the initial exceptional cases, the winning-prime cofactor is
    the smaller of the two consecutive cofactors. -/
theorem label_eq_min (n : ℕ) (hn : 3 ≤ n) :
    label n = min (n / Nat.maxPrimeFac n) ((n + 1) / Nat.maxPrimeFac (n + 1)) := by
  by_cases h : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)
  · have hh := (Erdos371CofactorSieve.max_prime_order_iff_cofactor_order n hn).mp h
    simp [label, h, min_eq_right hh.le]
  · have hne := Erdos371Aux.maxPrimeFac_succ_ne n
    have hfall : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
    have hh := (Erdos371CofactorSieve.max_prime_fall_iff_cofactor_rise n hn).mp hfall
    simp [label, h, min_eq_left hh.le]

/-- Counts of rises and falls in the cofactor class. -/
def riseRow (N a : ℕ) : ℕ :=
  ((Finset.Ico 1 N).filter (fun n => label n = a ∧
    Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1))).card

def fallRow (N a : ℕ) : ℕ :=
  ((Finset.Ico 1 N).filter (fun n => label n = a ∧
    Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n)).card

/-- Each row is exactly its rise count minus its fall count. -/
theorem row_eq_rises_sub_falls (N a : ℕ) :
    row N a = (riseRow N a : ℝ) - (fallRow N a : ℝ) := by
  classical
  unfold row riseRow fallRow
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Erdos371Dyadic.sign_real]
  by_cases ha : label n = a <;> simp [ha]


/-- Removing the largest prime factor produces a cofactor whose own largest
    prime factor is no larger than the one removed. -/
lemma cofactor_product_le (n : ℕ) (hn : 1 < n) :
    (n / Nat.maxPrimeFac n) * Nat.maxPrimeFac (n / Nat.maxPrimeFac n) ≤ n := by
  let p := Nat.maxPrimeFac n
  let a := n / p
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt n hn
  have ha : 0 < a := Nat.div_pos Nat.maxPrimeFac_le hp.pos
  have hprod : a * p = n := Nat.div_mul_cancel Nat.maxPrimeFac_dvd
  have heq : max (Nat.maxPrimeFac a) p = p := by
    calc
      _ = Nat.maxPrimeFac (a * p) := by
        rw [Nat.maxPrimeFac_mul (by omega : a ≠ 0) hp.ne_zero, hp.maxPrimeFac_eq_self]
      _ = Nat.maxPrimeFac n := by rw [hprod]
      _ = p := rfl
  have hle : Nat.maxPrimeFac a ≤ p := by
    rw [← heq]
    exact le_max_left _ _
  calc
    _ = a * Nat.maxPrimeFac a := rfl
    _ ≤ a * p := Nat.mul_le_mul_left a hle
    _ = n := hprod

/-- Each label occurring before `N` satisfies the arithmetic constraint
    `a * P(a) ≤ N`. This gives a concrete target for bounding the label count. -/
theorem occurring_label_product_le (N a : ℕ)
    (ha : a ∈ (Finset.Ico 1 N).image label) : a * Nat.maxPrimeFac a ≤ N := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
  have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hnN : n < N := (Finset.mem_Ico.mp hn).2
  by_cases h : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)
  · have hb := cofactor_product_le (n + 1) (by omega)
    simp only [label, if_pos h]
    omega
  · have hne := Erdos371Aux.maxPrimeFac_succ_ne n
    have hfall : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
    have h2 : 1 < n := by
      by_contra hnot
      have hn_eq : n = 1 := by omega
      subst n
      norm_num [Nat.maxPrimeFac_one, Nat.prime_two.maxPrimeFac_eq_self] at hfall
    have hb := cofactor_product_le n h2
    simp only [label, if_neg h]
    omega


lemma label_le_succ (n : ℕ) : label n ≤ n + 1 := by
  unfold label
  split_ifs
  · exact Nat.div_le_self _ _
  · exact (Nat.div_le_self _ _).trans (Nat.le_succ n)

/-- For each fixed `B`, only `N/B` labels can be large with a prime factor
    above `B`; all other labels are `B`-smooth. -/
theorem label_count_bound (N B : ℕ) (hB : 0 < B) :
    ((Finset.Ico 1 N).image label).card ≤
      N / B + 2 + 2 ^ (B + 1).primesBelow.card * (N + 1).sqrt := by
  classical
  let A := (Finset.Ico 1 N).image label
  let T := (Finset.range (N + 1)).filter (fun a => Nat.maxPrimeFac a ≤ B)
  have hsub : A ⊆ Finset.range (N / B + 1) ∪ T := by
    intro a ha
    by_cases hs : a ≤ N / B
    · simp [hs]
    · have hp : Nat.maxPrimeFac a ≤ B := by
        have hab := occurring_label_product_le N a ha
        have hlarge : N < a * B := (Nat.div_lt_iff_lt_mul hB).mp (by omega)
        by_contra hp
        have hm := Nat.mul_le_mul_left a (show B ≤ Nat.maxPrimeFac a by omega)
        omega
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      have hnN := (Finset.mem_Ico.mp hn).2
      have hle := label_le_succ n
      simp [T, hp, show label n < N + 1 by omega]
  have hcard : T.card =
      ({a : ℕ | Nat.maxPrimeFac a ≤ B} ∩ Set.Iio (N + 1)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp [T, and_comm]
  calc
    _ ≤ (Finset.range (N / B + 1) ∪ T).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (N / B + 1)).card + T.card := Finset.card_union_le _ _
    _ = N / B + 1 + T.card := by simp
    _ ≤ N / B + 2 + 2 ^ (B + 1).primesBelow.card * (N + 1).sqrt := by
      rw [hcard]
      have hcount := Erdos371Partial.bounded_maxPrimeFac_count (N + 1) B
      omega

/-- The number of cofactor classes occurring below `N` is sublinear. -/
theorem label_count_density_zero :
    Filter.Tendsto (fun N : ℕ =>
      (((Finset.Ico 1 N).image label).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [] with N
    have hnon : 0 ≤ (((Finset.Ico 1 N).image label).card : ℝ) / (N : ℝ) := by positivity
    linarith
  · intro x hx
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt (show 0 < x / 2 by linarith)
    let B := b + 1
    have hB : 0 < B := by omega
    have hsmall : (1 : ℝ) / B < x / 2 := by simpa [B, Nat.cast_add] using hb
    let C : ℝ := (2 ^ (B + 1).primesBelow.card : ℕ)
    have hone : Filter.Tendsto (fun N : ℕ => (2 + C) / (N : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have hroot : Filter.Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have htail : Filter.Tendsto (fun N : ℕ => (2 + C) / (N : ℝ) +
        C * (Real.sqrt (N : ℝ))⁻¹) Filter.atTop (nhds 0) := by
      simpa using hone.add (tendsto_const_nhds.mul hroot)
    filter_upwards [htail.eventually_lt_const (show (0 : ℝ) < x / 2 by linarith),
      Filter.eventually_ge_atTop (1 : ℕ)] with N htailN hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
    have hcard : (((Finset.Ico 1 N).image label).card : ℝ) ≤
        (N : ℝ) / B + 2 + C * (Real.sqrt (N : ℝ) + 1) := by
      calc
        _ ≤ ((N / B + 2 + 2 ^ (B + 1).primesBelow.card * (N + 1).sqrt : ℕ) : ℝ) := by
          exact_mod_cast label_count_bound N B hB
        _ = (N / B : ℕ) + 2 + C * ((N + 1).sqrt : ℝ) := by simp [C]
        _ ≤ (N : ℝ) / B + 2 + C * (Real.sqrt (N : ℝ) + 1) := by
          gcongr
          · exact Nat.cast_div_le
          · have hh := Nat.sqrt_succ_le_succ_sqrt N
            have hh' : (((N + 1).sqrt : ℕ) : ℝ) ≤ (N.sqrt : ℝ) + 1 := by exact_mod_cast hh
            exact hh'.trans (by gcongr; exact Real.nat_sqrt_le_real_sqrt)
    have hupper := div_le_div_of_nonneg_right hcard (le_of_lt hNpos)
    have hNe : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have heq : ((N : ℝ) / B + 2 + C * (Real.sqrt (N : ℝ) + 1)) / N =
        1 / B + ((2 + C) / N + C * (Real.sqrt (N : ℝ))⁻¹) := by
      rw [← Real.sqrt_div_self]
      field_simp
      ring
    rw [heq] at hupper
    linarith

/-- Quadratic energy of the cofactor-class signed biases. -/
noncomputable def energy (N : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Ico 1 N).image label, (row N a)^2

/-- Cauchy--Schwarz bounds the squared matching defect by the number of
    occurring labels times the quadratic energy. -/
theorem defect_sq_le_card_mul_energy (N : ℕ) :
    (defect N)^2 ≤ (((Finset.Ico 1 N).image label).card : ℝ) * energy N := by
  classical
  simpa only [defect, energy, sq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := (Finset.Ico 1 N).image label)
      (f := fun a => |row N a|))

/-- A sufficient variance criterion for the density conjecture. The
    normalized energy bound is not proved in this file. -/
theorem hasDensity_of_normalized_energy
    (h : Filter.Tendsto (fun N : ℕ =>
      (((Finset.Ico 1 N).image label).card : ℝ) * energy N / (N : ℝ)^2)
      Filter.atTop (nhds 0)) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) := by
  apply hasDensity_of_defect_sublinear
  have hs : Filter.Tendsto (fun N : ℕ =>
      Real.sqrt ((((Finset.Ico 1 N).image label).card : ℝ) * energy N / (N : ℝ)^2))
      Filter.atTop (nhds 0) := by simpa using h.sqrt
  refine squeeze_zero ?_ ?_ hs
  · intro N
    apply div_nonneg _ (Nat.cast_nonneg N)
    unfold defect
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · intro N
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    exact div_le_div_of_nonneg_right (defect_sq_le_card_mul_energy N) (sq_nonneg _)


/-- The energy is nonnegative. -/
lemma energy_nonneg (N : ℕ) : 0 ≤ energy N := by
  unfold energy
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Since the number of labels is `o(N)`, an eventual linear upper bound for
    the squared row biases would suffice for the density conjecture. No such
    energy bound is established here. -/
theorem hasDensity_of_linear_energy (C : ℝ)
    (h : ∀ᶠ N : ℕ in Filter.atTop, energy N ≤ C * (N : ℝ)) :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.HasDensity (1 / 2) := by
  apply hasDensity_of_normalized_energy
  have ht : Filter.Tendsto (fun N : ℕ =>
      C * ((((Finset.Ico 1 N).image label).card : ℝ) / (N : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using label_count_density_zero.const_mul C
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [] with N
    positivity [energy_nonneg N]
  · filter_upwards [h, Filter.eventually_ge_atTop (1 : ℕ)] with N hN hpos
    have hposR : 0 < (N : ℝ) := by exact_mod_cast hpos
    have hdiv : energy N / (N : ℝ) ≤ C :=
      (div_le_iff₀ hposR).2 (by simpa [mul_comm] using hN)
    calc
      (((Finset.Ico 1 N).image label).card : ℝ) * energy N / (N : ℝ)^2 =
          ((((Finset.Ico 1 N).image label).card : ℝ) / (N : ℝ)) *
            (energy N / (N : ℝ)) := by ring
      _ ≤ ((((Finset.Ico 1 N).image label).card : ℝ) / (N : ℝ)) * C := by
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = C * ((((Finset.Ico 1 N).image label).card : ℝ) / (N : ℝ)) := by ring


/-- In the lowest cofactor class, the signed comparison is a discrete
    derivative, apart from the first two exceptional indices. -/
theorem row_one_point_telescope (n : ℕ) (hn : 3 ≤ n) :
    (if label n = 1 then (Erdos371Dyadic.sign n : ℝ) else 0) =
      (if (n + 1) / Nat.maxPrimeFac (n + 1) = 1 then 1 else 0) -
      (if n / Nat.maxPrimeFac n = 1 then 1 else 0) := by
  have hp : (Nat.maxPrimeFac n).Prime := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hq : (Nat.maxPrimeFac (n + 1)).Prime :=
    Nat.prime_maxPrimeFac_of_one_lt (n + 1) (by omega)
  have ha : 0 < n / Nat.maxPrimeFac n := Nat.div_pos Nat.maxPrimeFac_le hp.pos
  have hb : 0 < (n + 1) / Nat.maxPrimeFac (n + 1) :=
    Nat.div_pos Nat.maxPrimeFac_le hq.pos
  by_cases h : Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)
  · have hfall : ¬ Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
    have hco := (Erdos371CofactorSieve.max_prime_order_iff_cofactor_order n hn).mp h
    have han : n / Nat.maxPrimeFac n ≠ 1 := by omega
    simp [label, h, Erdos371Dyadic.sign_real, hfall, han]
  · have hne := Erdos371Aux.maxPrimeFac_succ_ne n
    have hfall : Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by omega
    have hco := (Erdos371CofactorSieve.max_prime_fall_iff_cofactor_rise n hn).mp hfall
    have hbn : (n + 1) / Nat.maxPrimeFac (n + 1) ≠ 1 := by omega
    simp [label, h, Erdos371Dyadic.sign_real, hfall, hbn]
    split_ifs <;> norm_num


/-- The lowest cofactor class has only a boundary contribution after the
    first two indices. -/
theorem row_one_tail_sum (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Ico 3 N, if label n = 1 then (Erdos371Dyadic.sign n : ℝ) else 0) =
      (if N / Nat.maxPrimeFac N = 1 then 1 else 0) -
      (if 3 / Nat.maxPrimeFac 3 = 1 then 1 else 0) := by
  let f : ℕ → ℝ := fun n => if n / Nat.maxPrimeFac n = 1 then 1 else 0
  change _ = f N - f 3
  calc
    _ = ∑ n ∈ Finset.Ico 3 N, (f (n + 1) - f n) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact row_one_point_telescope n (Finset.mem_Ico.mp hn).1
    _ = f N - f 3 := by
      rw [Finset.sum_Ico_eq_sub _ hN]
      simp only [Finset.sum_range_sub]
      ring

end Erdos371CofactorMatching

#print axioms Erdos371CofactorMatching.row_one_tail_sum
#print axioms Erdos371CofactorMatching.row_one_point_telescope
#print axioms Erdos371CofactorMatching.hasDensity_of_linear_energy
#print axioms Erdos371CofactorMatching.label_count_density_zero
#print axioms Erdos371CofactorMatching.occurring_label_product_le
#print axioms Erdos371CofactorMatching.label_eq_min
#print axioms Erdos371CofactorMatching.row_eq_rises_sub_falls
#print axioms Erdos371CofactorMatching.defect_sq_le_card_mul_energy
#print axioms Erdos371CofactorMatching.hasDensity_of_normalized_energy
#print axioms Erdos371CofactorMatching.sum_rows
#print axioms Erdos371CofactorMatching.abs_signSum_le_defect
#print axioms Erdos371CofactorMatching.hasDensity_of_defect_sublinear
