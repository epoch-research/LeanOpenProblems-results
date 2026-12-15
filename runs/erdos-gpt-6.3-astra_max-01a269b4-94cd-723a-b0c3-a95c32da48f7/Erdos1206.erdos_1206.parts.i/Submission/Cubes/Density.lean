import Submission.Cubes.Block

/-!
# A lower bound for the totient density of a factorial

Shift the Euler product from exponent `1` to `1 + 1 / log k`. Legendre's
formula bounds the cost of the shift, and the integral test bounds the
shifted product.
-/

namespace CubeTransfer

open Finset Real

/-- The first term of Legendre's formula suffices, since we only consider
primes which actually occur in the factorial. -/
private lemma factorial_multiplicity_bound {k p : ℕ} (hp : p ∈ k.factorial.primeFactors) :
    k ≤ 4 * k.factorial.factorization p * (p - 1) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < k.factorial.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hdiv : k / p ≤ k.factorial.factorization p := by
    rw [Nat.factorization_factorial hpr (show Nat.log p k < Nat.log p k + 2 by omega)]
    simpa only [pow_one] using
      (single_le_sum (f := fun i : ℕ ↦ k / p ^ i) (fun _ _ ↦ Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p k + 2) by simp))
  calc
    k ≤ (k.factorial.factorization p + 1) * p :=
      ((Nat.div_lt_iff_lt_mul hpr.pos).mp (Nat.lt_succ_of_le hdiv)).le
    _ ≤ 2 * k.factorial.factorization p * (2 * (p - 1)) :=
      Nat.mul_le_mul (by omega) (by have := hpr.two_le; omega)
    _ = _ := by ring

lemma weighted_prime_sum {k : ℕ} (hk : 0 < k) :
    ∑ p ∈ k.factorial.primeFactors, log p / ((p : ℝ) - 1) ≤ 4 * log k := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by exact_mod_cast hk)
  calc
    (k : ℝ) * ∑ p ∈ k.factorial.primeFactors, log p / ((p : ℝ) - 1)
        ≤ 4 * log k.factorial := by
      rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, mul_sum, mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp' : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have hb : (k : ℝ) ≤ 4 * (k.factorial.factorization p : ℝ) * ((p : ℝ) - 1) := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hpr.one_le]
        exact_mod_cast factorial_multiplicity_bound hp
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hp')]
      exact (mul_le_mul_of_nonneg_right hb (log_nonneg hp'.le)).trans_eq (by ring)
    _ ≤ 4 * log ((k : ℝ) ^ k) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact log_le_log (by exact_mod_cast k.factorial_pos) (by exact_mod_cast k.factorial_le_pow)
    _ = (k : ℝ) * (4 * log k) := by rw [log_pow]; ring

/-- The integral test, after removing the terms at zero and one. -/
private lemma zeta_bound {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (n : ℝ) ^ (-1 - t)) ≤ 1 + t⁻¹ := by
  have he : -1 - t < -1 := by linarith
  have ha : AntitoneOn (fun x : ℝ ↦ x ^ (-1 - t)) (Set.Ici (↑(1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx) hxy (by linarith)
  have h := AntitoneOn.tsum_comp_add_le_integral 1 ha
    (integrableOn_Ioi_rpow_of_lt he (by norm_num))
    (fun x hx ↦ rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
  rw [integral_Ioi_rpow_of_lt he (by norm_num), Nat.cast_one, one_rpow,
    show -1 - t + 1 = -t by ring, neg_div_neg_eq, one_div] at h
  rw [← (summable_nat_rpow.mpr he).sum_add_tsum_nat_add 2]
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, zero_rpow (show -1 - t ≠ 0 by linarith),
    zero_add, Nat.cast_one, one_rpow]
  exact add_le_add le_rfl h

/-- Any finite Euler product at exponent `1+t` is bounded by the full series. -/
private lemma shifted_product_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ (-1 - t))⁻¹ ≤ 1 + t⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun m ↦ (m : ℝ) ^ (-1 - t)
      map_one' := by simp
      map_mul' := fun m l ↦ by rw [Nat.cast_mul, Real.mul_rpow m.cast_nonneg l.cast_nonneg] }
  have hs : Summable f := summable_nat_rpow.mpr (show -1 - t < -1 by linarith)
  have h := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hs n.primeFactors
  rw [filter_eq_self.mpr (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)] at h
  change (∏ p ∈ n.primeFactors, (1 - f p)⁻¹) ≤ _
  rw [h]
  exact (hs.tsum_subtype_le f _ (fun m ↦ rpow_nonneg m.cast_nonneg _)).trans (zeta_bound ht)

/-- Compare each Euler factor to its value at exponent `1+t`. -/
private lemma compare_factor {x t : ℝ} (hx : 1 < x) (ht : 0 < t) :
    (1 - x⁻¹)⁻¹ ≤ exp (t * (log x / (x - 1))) * (1 - x ^ (-1 - t))⁻¹ := by
  have hx0 := zero_lt_one.trans hx
  have hx1 := sub_pos.mpr hx
  have hx2 := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have hx3 := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg hx (show -1 - t < 0 by linarith))
  rw [← div_eq_mul_inv, le_div_iff₀ hx3, inv_mul_eq_div, div_le_iff₀ hx2,
    sub_eq_add_neg (-1 : ℝ), Real.rpow_add hx0, Real.rpow_neg_one, Real.rpow_def_of_pos hx0]
  have h : 1 - exp (log x * -t) ≤ t * log x := by
    linarith [Real.add_one_le_exp (log x * -t)]
  calc
    _ = 1 - x⁻¹ + x⁻¹ * (1 - exp (log x * -t)) := by ring
    _ ≤ 1 - x⁻¹ + x⁻¹ * (t * log x) := by gcongr
    _ = (t * (log x / (x - 1)) + 1) * (1 - x⁻¹) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx2.le

private lemma factorial_product_bound {k : ℕ} (hk : 2 ≤ k) :
    ∏ p ∈ k.factorial.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ≤ 3 * exp 4 * log k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < log k := log_pos (by linarith)
  let t := (log k)⁻¹
  have ht : 0 < t := inv_pos.mpr hlog
  have hprime (p : ℕ) (hp : p ∈ k.factorial.primeFactors) : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  calc
    ∏ p ∈ k.factorial.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹
        ≤ exp (t * ∑ p ∈ k.factorial.primeFactors, log p / ((p : ℝ) - 1)) *
          ∏ p ∈ k.factorial.primeFactors, (1 - (p : ℝ) ^ (-1 - t))⁻¹ := by
      rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
      exact prod_le_prod
        (fun p hp ↦ inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (hprime p hp)).le))
        (fun p hp ↦ compare_factor (hprime p hp) ht)
    _ ≤ exp (t * ∑ p ∈ k.factorial.primeFactors, log p / ((p : ℝ) - 1)) * (1 + t⁻¹) :=
      mul_le_mul_of_nonneg_left (shifted_product_bound _ ht) (exp_pos _).le
    _ ≤ exp 4 * (1 + t⁻¹) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left (weighted_prime_sum (by omega : 0 < k)) ht.le).trans_eq
        (by unfold t; field_simp)
    _ ≤ exp 4 * (3 * log k) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      unfold t
      rw [inv_inv]
      linarith [log_le_log zero_lt_two hk', Real.log_two_gt_d9]
    _ = _ := by ring

/-- The totient density of `k!` is bounded below by a constant times `1 / log k`. -/
lemma totient_log_bound : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
    c ≤ ((k.factorial.totient : ℝ) / (k.factorial : ℝ)) * Real.log k := by
  refine ⟨(3 * exp 4)⁻¹, by positivity, ?_⟩
  intro k hk
  have hprod : (k.factorial.totient : ℝ) / k.factorial =
      ∏ p ∈ k.factorial.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors k.factorial)
    push_cast at h
    rw [h, mul_div_cancel_left₀ _ (by positivity)]
  have hp : 0 < (k.factorial.totient : ℝ) / k.factorial := by positivity
  have hb := factorial_product_bound hk
  rw [prod_inv_distrib, ← hprod, inv_le_iff_one_le_mul₀ hp] at hb
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  exact hb.trans_eq (by ring)

end CubeTransfer

/-
# Limit formula for a fixed smoothness cutoff

The increments of the optimum over smooth roots give an absolutely
summable expansion for the limiting size of the local relaxation.
-/
namespace CubeTransfer
open Finset Filter Topology
noncomputable section

def rate (k : ℕ) : ℝ := k.factorial.totient / (k.factorial : ℝ)

lemma rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

lemma rough_mono (k : ℕ) : Monotone (rough k) := by
  intro n m h x hx
  obtain ⟨hp, hn, hc⟩ := mem_rough.mp hx
  exact mem_rough.mpr ⟨hp, hn.trans h, hc⟩

lemma rough_le (k n : ℕ) : #(rough k n) ≤ n := by
  have h : #(rough k n) ≤ #(Icc 1 n) := card_filter_le ..
  simpa using h

lemma rough_blocks (k j : ℕ) :
    #(rough k (j * k.factorial)) = j * k.factorial.totient := by
  let m := k.factorial
  let f (i : ℕ) : ℕ := if m.Coprime i then 1 else 0
  have hR (l : ℕ) : #(rough k l) = ∑ i ∈ range l, f (i + 1) := by
    have e : Icc 1 l = Ico 1 (l + 1) := by ext; simp
    unfold rough
    rw [e]
    have h := sum_boole (R := ℕ) (Nat.Coprime m) (Ico 1 (l+1))
    rw [Nat.cast_id] at h
    change #((Ico 1 (l+1)).filter (Nat.Coprime m)) = _
    rw [← h, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
    rfl
  have hS : ∑ i ∈ range m, f (i + 1) = m.totient := by
    have e : f m = f 0 := by simp [f, Nat.coprime_zero_right, Nat.coprime_self]
    have h : ∑ i ∈ range m, f i = m.totient := by
      simp only [f, sum_boole, Nat.cast_id, Nat.totient_eq_card_coprime]
    have eq := (sum_range_succ' f m).symm.trans (sum_range_succ f m)
    rw [e, h] at eq
    exact Nat.add_right_cancel eq
  change #(rough k (j * m)) = j * m.totient
  rw [hR]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Nat.succ_mul, sum_range_add, ih, ← hS]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show j * m + i + 1 = i + 1 + j * m by omega]
    simp only [f, Nat.coprime_add_mul_right_right]

lemma div_nat_ratio {a : ℕ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ ((n / a : ℕ) : ℝ) / n) atTop (𝓝 (1 / (a : ℝ))) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hl : Tendsto (fun n : ℕ ↦ 1 / (a : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (a : ℝ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / (a : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hh : (n : ℝ) < ((n / a : ℕ) : ℝ) * a + a := by exact_mod_cast Nat.lt_div_mul_add ha
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_div_iff₀ (by positivity) ha', one_mul]
    exact_mod_cast Nat.div_mul_le_self _ _

lemma tendsto_rough (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (#(rough k n) : ℝ) / n) atTop (𝓝 (rate k)) := by
  let m := k.factorial
  have hm : 0 < m := Nat.factorial_pos _
  have hl : Tendsto (fun n : ℕ ↦ ((n / m * m.totient : ℕ) : ℝ) / n) atTop
      (𝓝 (rate k)) := by
    simpa [rate, m, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv]
      using (div_nat_ratio hm).mul_const (m.totient : ℝ)
  have hu : Tendsto (fun n : ℕ ↦ (((n / m + 1) * m.totient : ℕ) : ℝ) / n) atTop
      (𝓝 (rate k)) := by
    simpa only [add_mul, one_mul, Nat.cast_add, add_div, add_zero] using hl.add
      ((tendsto_const_nhds (x := (m.totient : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro n
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [show n / m * m.totient = #(rough k (n / m * m)) from (rough_blocks k _).symm]
    exact card_le_card (rough_mono k (Nat.div_mul_le_self _ _))
  · intro n
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [show (n / m + 1) * m.totient = #(rough k ((n / m + 1) * m)) from
      (rough_blocks k _).symm]
    exact card_le_card (rough_mono k (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hm).le))

lemma rough_ratio_limit (k a : ℕ) :
    Tendsto (fun n : ℕ ↦ (#(rough k (n / a)) : ℝ) / n) atTop (𝓝 (rate k / a)) := by
  by_cases ha : a = 0
  · have hz : #(rough k 0) = 0 := Nat.eq_zero_of_le_zero (rough_le ..)
    simp [ha, hz]
  have hp := Nat.pos_of_ne_zero ha
  have ht : Tendsto (fun n : ℕ ↦ n / a) atTop atTop := by
    refine tendsto_atTop.2 (fun b ↦ ?_)
    filter_upwards [eventually_ge_atTop (b * a)] with n hn
    exact (Nat.le_div_iff_mul_le hp).mpr hn
  rw [← mul_one_div (rate k)]
  refine (((tendsto_rough k).comp ht).mul (div_nat_ratio hp)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_apply] at *
  exact div_mul_div_cancel₀ (by positivity : ((n / a : ℕ) : ℝ) ≠ 0)
/-- Rank increment when the single root `a` is admitted into the box. -/
def gain (k a : ℕ) := best (box k a) - best (box k (a - 1))

lemma gain_nonneg (k a : ℕ) : 0 ≤ gain k a := by
  apply sub_nonneg.mpr
  apply best_mono
  intro b hb
  obtain ⟨h1, h2⟩ := mem_box.mp hb
  exact mem_box.mpr ⟨h1.trans (Nat.sub_le _ _), h2⟩

lemma gain_le_one (k a : ℕ) : gain k a ≤ 1 := by
  unfold gain
  rw [sub_le_iff_le_add']
  apply best_le_add_one
  intro b hb
  obtain ⟨h1,h2⟩ := mem_box.mp hb
  by_cases e : b = a
  · exact mem_insert.mpr (Or.inl e)
  exact mem_insert.mpr (Or.inr (mem_box.mpr ⟨by omega, h2⟩))

lemma gain_of_not_smooth {a k : ℕ} (h : a ∉ (k+1).smoothNumbers) : gain k a = 0 := by
  unfold gain
  have e : box k a = box k (a - 1) := by
    ext x
    simp only [mem_box]
    constructor
    · rintro ⟨hx, hs⟩
      have hne : x ≠ a := by rintro rfl; contradiction
      exact ⟨by omega, hs⟩
    · exact fun he ↦ ⟨he.1.trans (Nat.sub_le _ _), he.2⟩
  rw [e, sub_self]

lemma sum_gain (k n : ℕ) : ∑ a ∈ Icc 1 n, gain k a = best (box k n) := by
  have h0 : box k 0 = ∅ := by rw [box_eq (Nat.zero_le _)]; simp
  rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [add_comm 1, gain, Nat.add_sub_cancel]
  rw [sum_range_sub (fun i ↦ best (box k i)), h0, best_empty, sub_zero]

lemma sum_gain_upto (k n m : ℕ) (hm : m ≤ n) :
    best (box k m) = ∑ a ∈ Icc 1 n, if a ≤ m then gain k a else 0 := by
  rw [← sum_filter, ← sum_gain]
  congr 1
  ext x
  simp only [mem_filter, mem_Icc]
  omega

lemma rough_filter {k n a : ℕ} (ha : 0 < a) :
    ((rough k n).filter (fun b ↦ a ≤ n / b)) = rough k (n / a) := by
  ext b
  simp only [mem_filter, mem_rough]
  refine ⟨fun h ↦ ⟨h.1.1, ?_, h.1.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1.trans (Nat.div_le_self n a),
    h.2.2⟩, ?_⟩⟩
  · rw [Nat.le_div_iff_mul_le ha, mul_comm]
    exact (Nat.le_div_iff_mul_le h.1.1).mp h.2
  · rw [Nat.le_div_iff_mul_le h.1, mul_comm]
    exact (Nat.le_div_iff_mul_le ha).mp h.2.1

lemma relax_formula (k n : ℕ) :
    relax k n = ∑ a ∈ Icc 1 n, gain k a * #(rough k (n / a)) := by
  calc
    _ = ∑ b ∈ rough k n, ∑ a ∈ Icc 1 n, if a ≤ n / b then gain k a else 0 :=
      sum_congr rfl (fun _ _ ↦ sum_gain_upto _ _ _ (Nat.div_le_self ..))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [← sum_filter, rough_filter (mem_Icc.mp ha).1, sum_const, nsmul_eq_mul, mul_comm]

lemma relax_series (k n : ℕ) :
    relax k n / n = ∑' a, gain k a * (#(rough k (n / a)) / (n : ℝ)) := by
  rw [tsum_eq_sum (s := Icc 1 n), relax_formula, sum_div]
  · simp only [mul_div_assoc]
  · intro a ha
    have e : n / a = 0 := Nat.div_eq_zero_iff.mpr (by simp only [mem_Icc] at ha; omega)
    rw [e, Nat.eq_zero_of_le_zero (rough_le k 0)]
    simp

lemma summable_smooth (k : ℕ) :
    Summable ((k+1).smoothNumbers.indicator (fun n : ℕ ↦ (n : ℝ)⁻¹)) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n ↦ (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p h
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  rw [← summable_subtype_iff_indicator]
  exact (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hp
    (k+1)).2.summable

/-- The asymptotic density within the `k`-prime relaxation. -/
def density (k : ℕ) := ∑' a, gain k a * (rate k / (a : ℝ))

lemma tendsto_relax (k : ℕ) :
    Tendsto (fun n : ℕ ↦ relax k n / n) atTop (𝓝 (density k)) := by
  simp only [relax_series]
  refine tendsto_tsum_of_dominated_convergence (summable_smooth k)
    (fun a ↦ (rough_ratio_limit k a).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn a
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Set.indicator_apply]
  by_cases h : a ∈ (k+1).smoothNumbers
  · have ha' : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero h.1
    rw [if_pos h, Real.norm_of_nonneg (mul_nonneg (gain_nonneg ..) (by positivity))]
    calc
      _ ≤ 1 * (#(rough k (n / a)) / (n : ℝ)) := by gcongr; apply gain_le_one
      _ ≤ _ := by
        rw [one_mul, ← one_div, div_le_div_iff₀ hn' ha', one_mul]
        exact_mod_cast (Nat.mul_le_mul_right a (rough_le k _)).trans (Nat.div_mul_le_self ..)
  · rw [if_neg h, gain_of_not_smooth h, zero_mul, norm_zero]

lemma density_anti : Antitone density := by
  intro s t hst
  exact le_of_tendsto_of_tendsto (tendsto_relax t) (tendsto_relax s)
    (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right (relax_anti n hst) (Nat.cast_nonneg _))

lemma density_nonneg (k : ℕ) : 0 ≤ density k :=
  ge_of_tendsto (tendsto_relax k) (Eventually.of_forall fun _ ↦
    div_nonneg ((best_nonneg _).trans (opt_le_relax ..)) (Nat.cast_nonneg _))

/-- The limiting local density. -/
def D := ⨅ k, density k

lemma D_nonneg : 0 ≤ D := le_ciInf density_nonneg

lemma D_le (k : ℕ) : D ≤ density k := ciInf_le ⟨0, Set.forall_mem_range.mpr density_nonneg⟩ k

lemma tendsto_density : Tendsto density atTop (𝓝 D) :=
  tendsto_atTop_ciInf density_anti ⟨0, Set.forall_mem_range.mpr density_nonneg⟩

end
end CubeTransfer

/-
# Comparing the local and full optima

In the difference between the relaxations at `s` and `t`, retain just
components `b` whose rough part gives `m = n / b ≤ t`. This gives a
logarithmically weighted sum of gaps for actual Sidon optima. In particular,
those optima have a limiting relative size on logarithmic average, and their
limsup equals this same limit.
-/
namespace CubeTransfer
open Finset Filter Topology
noncomputable section

lemma count_level (k n m : ℕ) (hm : 0 < m) :
    (∑ b ∈ rough k n, if n / b = m then (1:ℝ) else 0) =
      (#(rough k (n / m)) : ℝ) - #(rough k (n / (m + 1))) := by
  rw [← rough_filter hm, ← rough_filter (Nat.succ_pos m), ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases h : n / b = m
  · simp [h]
  by_cases hl : m ≤ n / b
  · have hu : m + 1 ≤ n / b := by omega
    simp [h, hl, hu]
  have hu : ¬m + 1 ≤ n / b := by omega
  simp [h, hl, hu]

lemma level_limit (k m : ℕ) (hm : 0 < m) :
    Tendsto (fun n ↦ (∑ b ∈ rough k n, if n / b = m then (1:ℝ) else 0) / n)
      atTop (𝓝 (rate k / m / (m + 1))) := by
  have h : (rate k / m / (m + 1)) = rate k / m - rate k / (↑(m+1:ℕ)) := by
    push_cast
    field_simp
    ring
  simp only [fun n ↦ count_level k n m hm, h, sub_div]
  exact (rough_ratio_limit k m).sub (rough_ratio_limit k (m+1))

/-- Quantitative comparison of the loss from the cutoffs `s` to `t`. -/
lemma density_gap {s t : ℕ} (hst : s ≤ t) :
    ∑ m ∈ Icc 1 t, (relax s m - opt m) * (rate t / m / (m + 1)) ≤
      density s - density t := by
  let F := fun (m n : ℕ) ↦ (relax s m - opt m) *
    ((∑ b ∈ rough t n, if n / b = m then (1 : ℝ) else 0) / n)
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum (f := F) (Icc 1 t)
      (fun m hm ↦ (level_limit t m (mem_Icc.mp hm).1).const_mul _))
    ((tendsto_relax s).sub (tendsto_relax t)) ?_
  refine Eventually.of_forall fun n ↦ ?_
  simp only [F, ← mul_div_assoc, ← sum_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  conv_rhs => rw [regroup hst, relax, ← sum_sub_distrib]
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun b _ ↦ ?_
  rw [sum_ite_eq]
  split
  next h => rw [localCap_eq (mem_Icc.mp h).2, box_eq (mem_Icc.mp h).2]; exact le_rfl
  next => exact sub_nonneg.mpr (best_box_le ..)

/-- Logarithmic mean with normalization `log t`. -/
def logMean (f : ℕ → ℝ) (t : ℕ) : ℝ := (∑ m ∈ Icc 1 t, f m / m) / Real.log t

lemma logMean_sub (f g : ℕ → ℝ) (t : ℕ) :
    logMean (fun n ↦ f n - g n) t = logMean f t - logMean g t := by
  simp only [logMean, sub_div, sum_sub_distrib]

lemma logMean_mono {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (t : ℕ) (ht : 2 ≤ t) :
    logMean f t ≤ logMean g t := by
  unfold logMean
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast le_trans (by decide) ht))
  exact sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (h i) (Nat.cast_nonneg _)

lemma tendsto_logMean_const (c : ℝ) :
    Tendsto (logMean fun _ ↦ c) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_harmonic_sub_log.div_atTop ht).const_mul c).add_const c
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hh : (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  simp only [hh, logMean, div_eq_mul_inv, ← mul_sum]
  field_simp
  ring

lemma logMean_eventually_le {f g : ℕ → ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in atTop, logMean f t ≤ logMean g t + e := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  let h₀ := fun i : ℕ ↦ max (f i - g i) 0 / i
  let C := ∑ i ∈ Icc 1 b, h₀ i
  have cpos (i) : 0 ≤ h₀ i := div_nonneg (le_max_right ..) (Nat.cast_nonneg _)
  have ht : Tendsto (fun t : ℕ ↦ C / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_lt_const he, eventually_ge_atTop 2] with t hte ht'
  rw [← sub_le_iff_le_add', ← logMean_sub]
  refine le_trans ?_ hte.le
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t)))
  calc
    _ ≤ ∑ i ∈ Icc 1 t, h₀ i := sum_le_sum fun i _ ↦
      div_le_div_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)
    _ = ∑ i ∈ (Icc 1 t).filter (· ≤ b), h₀ i := by
      symm
      apply sum_subset (filter_subset ..)
      intro i hi hi'
      have l : b ≤ i := (not_le.mp fun h ↦ hi' (mem_filter.mpr ⟨hi,h⟩)).le
      simp [h₀, max_eq_right (sub_nonpos.mpr (hb i l))]
    _ ≤ C := sum_le_sum_of_subset_of_nonneg (fun _ h ↦
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩) (fun i _ _ ↦ cpos i)

lemma tendsto_logMean {f : ℕ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 c)) :
    Tendsto (logMean f) atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨b, hab, hbc⟩ := exists_between ha
    obtain ⟨d, had, hdb⟩ := exists_between hab
    filter_upwards [(tendsto_logMean_const b).eventually_const_lt hdb,
      logMean_eventually_le (f := fun _ ↦ b) (g := f)
        ((h.eventually_const_lt hbc).mono (fun _ hx ↦ hx.le)) (sub_pos.mpr had)] with t h₁ h₂
    linarith
  · intro a ha
    obtain ⟨b, hcb, hba⟩ := exists_between ha
    obtain ⟨d, hbd, hda⟩ := exists_between hba
    filter_upwards [(tendsto_logMean_const b).eventually_lt_const hbd,
      logMean_eventually_le (f := f) (g := fun _ ↦ b)
        ((h.eventually_lt_const hcb).mono (fun _ hx ↦ hx.le)) (sub_pos.mpr hda)] with t h₁ h₂
    linarith
/-- Proportion attained by the optimum in `[1,n]`. -/
def ratio (n : ℕ) : ℝ := opt n / n

lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n :=
  div_nonneg (best_nonneg _) (Nat.cast_nonneg _)

lemma ratio_le_relax (s n : ℕ) : ratio n ≤ relax s n / n :=
  div_le_div_of_nonneg_right (opt_le_relax ..) (Nat.cast_nonneg _)

lemma ratio_le_one (n : ℕ) : ratio n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, ratio]
  rw [ratio, div_le_iff₀ (by positivity), one_mul]
  exact opt_le n

lemma logMean_gap {s t : ℕ} (hst : s ≤ t) (ht : 2 ≤ t) {c : ℝ}
    (hc : c ≤ rate t * Real.log t) :
    c * logMean (fun n ↦ relax s n / n - ratio n) t ≤ 2 * (density s - density t) := by
  have hlog : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  have hgap : 0 ≤ logMean (fun n ↦ relax s n / n - ratio n) t :=
    div_nonneg (sum_nonneg (fun n _ ↦ div_nonneg (sub_nonneg.mpr (ratio_le_relax s n))
      (Nat.cast_nonneg _))) hlog.le
  refine (mul_le_mul_of_nonneg_right hc hgap).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_gap hst) (by norm_num : (0:ℝ) ≤ 2))
  rw [logMean, mul_assoc, mul_div_cancel₀ _ hlog.ne', mul_sum, mul_sum]
  apply sum_le_sum
  intro m hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
  have hmp : (0:ℝ) < m := by linarith
  rw [ratio, ← sub_div]
  field_simp
  nlinarith [mul_nonneg (rate_pos t).le (sub_nonneg.mpr (opt_le_relax s m)),
    mul_nonneg (mul_nonneg (rate_pos t).le (sub_nonneg.mpr (opt_le_relax s m)))
      (sub_nonneg.mpr hm1)]

lemma logMean_add (f g : ℕ → ℝ) (t : ℕ) :
    logMean (fun n ↦ f n + g n) t = logMean f t + logMean g t := by
  simp only [logMean, add_div, sum_add_distrib]

/-- Logarithmic concentration at the infimum of the local optima. -/
theorem tendsto_log_deviation :
    Tendsto (logMean (fun n ↦ |ratio n - D|)) atTop (𝓝 0) := by
  obtain ⟨c,hc,hbound⟩ := totient_log_bound
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with t ht
    have hl : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
    exact ha.trans_le (div_nonneg (sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _)
      (Nat.cast_nonneg i)) hl)
  intro e he
  have hlim : Tendsto (fun s ↦ 2 * (density s - D) + c * |density s - D|) atTop (𝓝 0) := by
    have h := tendsto_density.sub_const D
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using
      (h.const_mul 2).add (h.abs.const_mul c)
  obtain ⟨s,hs⟩ := (hlim.eventually_lt_const (mul_pos hc he)).exists
  let g := fun n : ℕ ↦ |relax s n / n - D|
  have hsm : Tendsto (fun t ↦ 2 * (density s - D) + c * logMean g t) atTop
      (𝓝 (2 * (density s - D) + c * |density s - D|)) :=
    tendsto_const_nhds.add ((tendsto_logMean ((tendsto_relax s).sub_const D).abs).const_mul c)
  filter_upwards [hsm.eventually_lt_const hs, eventually_ge_atTop s,
    eventually_ge_atTop 2] with t ht hst ht'
  have hgm := logMean_gap hst ht' (hbound t ht')
  have h := logMean_mono (f := fun n ↦ |ratio n - D|)
      (g := fun n ↦ relax s n / n - ratio n + g n) (fun n ↦ by
        have := abs_sub_le (ratio n) (relax s n / n) D
        rw [abs_sub_comm (ratio n) (relax s n / n), abs_of_nonneg (sub_nonneg.mpr (ratio_le_relax s n))] at this
        exact this) t ht'
  rw [logMean_add] at h
  apply lt_of_mul_lt_mul_left _ hc.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hc.le) (by rw [mul_add]; linarith [D_le t])

lemma eventually_lt_above_D {a : ℝ} (h : D < a) :
    ∀ᶠ n in atTop, ratio n < a := by
  obtain ⟨s, hs⟩ := (tendsto_density.eventually_lt_const h).exists
  filter_upwards [(tendsto_relax s).eventually_lt_const hs] with n hn
  exact lt_of_le_of_lt (ratio_le_relax ..) hn

lemma frequently_gt_below_D {a : ℝ} (h : a < D) :
    ∃ᶠ n in atTop, a < ratio n := by
  by_contra! hab
  have hf : ∀ᶠ n in atTop, D - a ≤ |ratio n - D| := by
    filter_upwards [hab] with n hn
    linarith [neg_le_abs (ratio n - D)]
  have hp := sub_pos.mpr h
  have e : 0 < (D - a) / 2 := half_pos hp
  have h₁ := logMean_eventually_le (f := fun _ ↦ D - a) (g := fun n ↦ |ratio n - D|) hf e
  have := le_of_tendsto_of_tendsto (tendsto_logMean_const (D - a))
    (tendsto_log_deviation.add_const ((D-a)/2)) h₁
  linarith

/-- The infimum of limiting relaxed densities is the true limsup. -/
theorem limsup_ratio : limsup ratio atTop = D := by
  have h₁ := isCoboundedUnder_le_of_le atTop ratio_nonneg
  have h₂ := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall ratio_le_one)
  exact le_antisymm ((limsup_le_iff h₁ h₂).mpr (fun _ ↦ eventually_lt_above_D))
    ((le_limsup_iff h₁ h₂).mpr (fun _ ↦ frequently_gt_below_D))

/-- In particular the *strong* negative answer amounts to checking arbitrarily
small limiting densities one prime cutoff at a time. -/
theorem density_zero_iff : D = 0 ↔ Tendsto ratio atTop (𝓝 0) := by
  constructor
  · intro h
    exact tendsto_order.mpr ⟨fun _ h' ↦ Eventually.of_forall (fun n ↦ h'.trans_le (ratio_nonneg n)),
      fun _ h' ↦ eventually_lt_above_D (h ▸ h')⟩
  · intro h
    rw [← limsup_ratio]
    exact h.limsup_eq

end
end CubeTransfer

/-
# Occupation measures for smooth factors

Use the best possible limiting density on a restricted set of rough
numbers. Near an optimizing cutoff, subsequent prime blocks admit
occupation measures of almost the same density on almost every smooth
part, in harmonic measure.
-/
namespace CubeTransfer
open Finset Filter Topology
noncomputable section

/-- Allowed prime factors are in `(s,t]`. -/
def block (s t : ℕ) : Set ℕ := {a | a ∈ (t+1).smoothNumbers ∧ s.factorial.Coprime a}

instance (s t : ℕ) : DecidablePred (· ∈ block s t) := by
  unfold block
  intro a
  change Decidable (a ∈ (t+1).smoothNumbers ∧ s.factorial.Coprime a)
  infer_instance

lemma mem_block {s t a : ℕ} : a ∈ block s t ↔
    a ∈ (t+1).smoothNumbers ∧ s.factorial.Coprime a := Iff.rfl

lemma block_pos {s t a : ℕ} (h : a ∈ block s t) : 0 < a :=
  Nat.pos_of_ne_zero (mem_block.mp h).1.1

/-- Fiber over `a` of the operation of extracting the smooth part of a root. -/
def fiber (t n : ℕ) (Y : Finset ℕ) (a : ℕ) := (rough t (n / a)).filter (fun b ↦ b * a ∈ Y)

lemma partition {s t n : ℕ} (_hst : s ≤ t) {Y : Finset ℕ} (hY : Y ⊆ rough s n) :
    Y.card = ∑ a ∈ mid s t n, #(fiber t n Y a) := by
  rw [← card_sigma]
  symm
  apply card_bij (fun z _ ↦ z.2 * z.1)
  · intro z hz
    exact (mem_filter.mp (mem_sigma.mp hz).2).2
  · rintro ⟨a,b⟩ hu ⟨c,d⟩ hv (e : b * a = d * c)
    obtain ⟨ha,hb⟩ := mem_sigma.mp hu
    obtain ⟨hc,hd⟩ := mem_sigma.mp hv
    have hb' := mem_rough.mp (mem_filter.mp hb).1
    have he : b = d := split_inj (mem_mid.mp ha).1.2 (mem_mid.mp hc).1.2 hb'.2.2
      (mem_rough.mp (mem_filter.mp hd).1).2.2 e
    subst d
    have h : a = c := Nat.eq_of_mul_eq_mul_left hb'.1 e
    subst c
    rfl
  · intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_rough.mp (hY hx)
    obtain ⟨a,b,ha,hb,e⟩ := smooth_split h1 t
    have hp : 0 < a := Nat.pos_of_ne_zero ha.1
    have e' : 0 < b * a := e ▸ h1
    have had : a ∣ x := ⟨b, e.trans (Nat.mul_comm ..)⟩
    have hma : a ∈ mid s t n := mem_mid.mpr ⟨⟨(Nat.le_of_dvd h1 had).trans h2, ha⟩,
      h3.of_dvd_right had⟩
    have hmb : b ∈ fiber t n Y a := mem_filter.mpr ⟨mem_rough.mpr ⟨Nat.pos_of_mul_pos_right e',
      (Nat.le_div_iff_mul_le hp).mpr (e ▸ h2), hb⟩, e ▸ hx⟩
    exact ⟨⟨a,b⟩,mem_sigma.mpr ⟨hma,hmb⟩,e.symm⟩

lemma full_fiber {s t n a : ℕ} (hst : s ≤ t) (ha : a ∈ block s t) :
    fiber t n (rough s n) a = rough t (n/a) := by
  simp only [fiber]
  apply filter_eq_self.mpr
  intro b hb
  obtain ⟨hp,hl,hc⟩ := mem_rough.mp hb
  exact mem_rough.mpr ⟨Nat.mul_pos hp (block_pos ha), (Nat.le_div_iff_mul_le (block_pos ha)).mp hl,
    Nat.coprime_mul_iff_right.mpr ⟨hc.of_dvd_left (Nat.factorial_dvd_factorial hst),
      (mem_block.mp ha).2⟩⟩

/-- Frequency of a given smooth part, with arithmetic normalization. -/
def freq (s t n : ℕ) (Y : Finset ℕ) (a : ℕ) : ℝ :=
  if a ∈ block s t then (#(fiber t n Y a) : ℝ) / n else 0

lemma freq_nonneg (s t n : ℕ) (Y : Finset ℕ) (a : ℕ) : 0 ≤ freq s t n Y a := by
  unfold freq; split <;> positivity

lemma freq_le {s t n a : ℕ} {Y : Finset ℕ} :
    freq s t n Y a ≤ (t+1).smoothNumbers.indicator (fun x : ℕ ↦ (x : ℝ)⁻¹) a := by
  rw [freq, Set.indicator_apply]
  by_cases h : a ∈ block s t
  · rw [if_pos h, if_pos (mem_block.mp h).1]
    by_cases hn : n = 0
    · simp [hn]
    have ha := block_pos h
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : #(fiber t n Y a) ≤ n / a := (card_filter_le ..).trans (rough_le _ _)
    exact_mod_cast (Nat.le_div_iff_mul_le ha).mp this
  · rw [if_neg h]; split <;> positivity

lemma freq_le_one (s t n a : ℕ) (Y : Finset ℕ) : freq s t n Y a ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, freq]
  unfold freq
  split
  · rw [div_le_iff₀ (by positivity), one_mul]
    norm_cast
    exact (card_filter_le ..).trans ((rough_le ..).trans (Nat.div_le_self ..))
  · norm_num

lemma freq_total {s t n : ℕ} (hst : s ≤ t) {Y : Finset ℕ} (hY : Y ⊆ rough s n) :
    ∑' a, freq s t n Y a = (Y.card : ℝ) / n := by
  rw [tsum_eq_sum (s := mid s t n), partition hst hY, Nat.cast_sum, sum_div]
  · apply sum_congr rfl
    intro a ha
    obtain ⟨⟨_, h1⟩, h2⟩ := mem_mid.mp ha
    rw [freq, if_pos (mem_block.mpr ⟨h1,h2⟩)]
  · intro a ha
    rw [freq]
    split
    next h =>
      have hl : n < a := lt_of_not_ge (fun hh ↦ ha (mem_mid.mpr
        ⟨⟨hh, (mem_block.mp h).1⟩, (mem_block.mp h).2⟩))
      have h0 : fiber t n Y a = ∅ := by
        have h1 : rough t 0 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (rough_le t 0))
        simp [fiber, Nat.div_eq_of_lt hl, h1]
      simp [h0]
    next => rfl

/-- Limiting weight of an allowed smooth part. -/
def mass (s t a : ℕ) : ℝ := if a ∈ block s t then rate t / a else 0

lemma mass_nonneg (s t a : ℕ) : 0 ≤ mass s t a := by
  have hp := rate_pos t
  unfold mass; split <;> positivity

lemma full_freq_tendsto {s t : ℕ} (hst : s ≤ t) (a : ℕ) :
    Tendsto (fun n ↦ freq s t n (rough s n) a) atTop (𝓝 (mass s t a)) := by
  by_cases ha : a ∈ block s t
  · simp only [freq, mass, if_pos ha, full_fiber hst ha]
    exact rough_ratio_limit ..
  · simp [freq, mass, ha]

lemma mass_summable {s t : ℕ} (hst : s ≤ t) : Summable (mass s t) :=
  (summable_smooth t).of_nonneg_of_le (mass_nonneg s t) fun a ↦
    le_of_tendsto (full_freq_tendsto hst a) (Eventually.of_forall fun _ ↦ freq_le)

lemma mass_sum {s t : ℕ} (hst : s ≤ t) : ∑' a, mass s t a = rate s := by
  refine tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence
    (summable_smooth t) (full_freq_tendsto hst) ?_) ?_
  · exact Eventually.of_forall fun _ _ ↦ by
      rw [Real.norm_of_nonneg (freq_nonneg ..)]; exact freq_le
  · simpa only [freq_total hst (Finset.Subset.refl _)] using (tendsto_rough s)

lemma rough_zero (n : ℕ) : rough 0 n = Icc 1 n := by
  ext a
  simp [mem_rough]; omega

@[simp] lemma rate_zero : rate 0 = 1 := by simp [rate]

lemma smooth_mass (s R : ℕ) : ∑ a ∈ box s R, rate s / a ≤ 1 := by
  have h := (mass_summable (Nat.zero_le s)).sum_le_tsum (box s R)
    (fun a _ ↦ mass_nonneg ..)
  rw [mass_sum (Nat.zero_le s), rate_zero] at h
  refine le_trans ?_ h
  refine sum_le_sum fun a ha ↦ ?_
  have ham : a ∈ block 0 s := mem_block.mpr ⟨(mem_box.mp ha).2, by simp⟩
  rw [mass, if_pos ham]

end
end CubeTransfer

/- # A uniform harmonic estimate on all prime blocks -/

namespace CubeTransfer
open Finset Filter Topology
noncomputable section

/-- Densities attainable infinitely often on a fixed set of rough numbers. -/
def seen (s : ℕ) (h : ℝ) :=
  ∃ᶠ n in atTop, h * #(rough s n) ≤ best (rough s n)

def levels := {h : ℝ | ∃ s, seen s h}

def H := sSup levels

lemma seen_zero (s : ℕ) : seen s 0 :=
  Frequently.of_forall fun n ↦ by rw [zero_mul]; exact best_nonneg _

lemma levels_nonempty : levels.Nonempty := ⟨0, 0, seen_zero 0⟩

lemma seen_le_one {s : ℕ} {h : ℝ} (hs : seen s h) : h ≤ 1 := by
  unfold seen at hs
  obtain ⟨n, hn, h1⟩ := (hs.and_eventually (eventually_ge_atTop 1)).exists
  have hp : 0 < #(rough s n) := card_pos.mpr ⟨1, mem_rough.mpr ⟨by decide,h1,by simp⟩⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (#(rough s n) : ℝ))
  rw [one_mul]
  exact hn.trans (best_le_card _)

lemma levels_bdd : BddAbove levels := by
  refine ⟨1, ?_⟩
  rintro h ⟨_,hs⟩
  exact seen_le_one hs

lemma seen_le {s : ℕ} {h : ℝ} (hs : seen s h) : h ≤ H :=
  le_csSup levels_bdd ⟨s,hs⟩

lemma H_nonneg : 0 ≤ H := seen_le (seen_zero 0)

lemma D_le_H : D ≤ H := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hs : seen 0 (D - ε/2) := by
    refine (frequently_gt_below_D (show D - ε/2 < D by linarith)).mono ?_
    intro n hn
    rw [rough_zero, Nat.card_Icc]
    simp only [add_tsub_cancel_right]
    by_cases h : n = 0
    · simp [h]
    exact (le_div_iff₀ (by positivity)).mp hn.le
  linarith [seen_le hs]

lemma seen_eventually (s : ℕ) {h : ℝ} (hh : H < h) :
    ∀ᶠ n in atTop, best (rough s n) ≤ h * #(rough s n) := by
  have : ¬ seen s h := fun hs ↦ hh.not_ge (seen_le hs)
  exact (not_frequently.mp this).mono fun _ h ↦ le_of_not_ge h

lemma H_pos_iff : 0 < H ↔ 0 < D := by
  refine ⟨fun hH ↦ ?_,fun h ↦ lt_of_lt_of_le h D_le_H⟩
  obtain ⟨h, ⟨s,hs⟩, hh⟩ := exists_lt_of_lt_csSup levels_nonempty hH
  by_contra! hd
  have hlim := density_zero_iff.mp (le_antisymm hd D_nonneg)
  have hle : h * rate s ≤ 0 := by
    refine le_of_tendsto_of_tendsto_of_frequently ((tendsto_rough s).const_mul h) hlim ?_
    exact (show ∃ᶠ n in atTop, _ from hs).mono fun n hn ↦ by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hn.trans (best_mono (filter_subset ..))) (by positivity)
  exact (mul_pos hh (rate_pos s)).not_ge hle

lemma freq_cap {s t n a : ℕ} {Y : Finset ℕ} (hY : Safe Y)
    {h : ℝ} (hh : best (rough t (n / a)) ≤ h * #(rough t (n / a)))
    (hst : s ≤ t) : freq s t n Y a ≤ h * freq s t n (rough s n) a := by
  by_cases ha : a ∈ block s t
  · have hs : Safe (fiber t n Y a) := hY.div_image (block_pos ha)
      (fun i hi ↦ by rw [mul_comm]; exact (mem_filter.mp hi).2)
    rw [freq, freq, if_pos ha, if_pos ha, full_fiber hst ha, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((card_le_best (filter_subset ..) hs).trans hh) (by positivity)
  · simp [freq, ha]

/-- A finite set of smooth parts can be tested against the same rough part. -/
lemma freq_sum_le {s t n m : ℕ} {Y A : Finset ℕ} (hY : Safe Y) (hm : 0 < m)
    (hA : ∀ a ∈ A, a ∈ block s t ∧ m ≤ a) :
    ∑ a ∈ A, freq s t n Y a ≤ best A * (#(rough t (n / m)) / (n:ℝ)) := by
  let R := rough t (n / m)
  calc
    _ ≤ ∑ a ∈ A, (∑ b ∈ R, if b * a ∈ Y then (1:ℝ) else 0) / n := by
      apply sum_le_sum
      intro a ha
      rw [freq, if_pos (hA a ha).1, sum_boole]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      exact card_le_card (filter_subset_filter _ (rough_mono t (Nat.div_le_div_left (hA a ha).2 hm)))
    _ ≤ (∑ _b ∈ R, best A) / n := by
      rw [← sum_div, sum_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro b hb
      rw [sum_boole]
      exact card_le_best (filter_subset ..) (hY.div_image (mem_rough.mp hb).1
        (fun a ha ↦ (mem_filter.mp ha).2))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm _ (best A), mul_div_assoc]

/-- Attainable levels on rough numbers transfer to all later prime blocks. -/
theorem profile {s t : ℕ} (hst : s ≤ t) {h : ℝ} (hs : seen s h) :
    ∃ f : ℕ → ℝ, (∀ a, 0 ≤ f a) ∧ (∀ a, f a ≤ H * mass s t a) ∧
      h * rate s ≤ ∑' a, f a ∧
      ∀ (A : Finset ℕ) (m : ℕ), 0 < m → (∀ a ∈ A, a ∈ block s t ∧ m ≤ a) →
        ∑ a ∈ A, f a ≤ best A * (rate t / m) := by
  unfold seen at hs
  obtain ⟨u, hu, hopt⟩ := exists_seq_forall_of_frequently hs
  choose Y hY hSafe hbest using fun i ↦ best_attained (rough s (u i))
  let F (i : ℕ) := freq s t (u i) (Y i)
  have hc : IsCompact {f : ℕ → ℝ | ∀ i, f i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  obtain ⟨f,hf,φ,hφ,hlim⟩ := hc.tendsto_subseq (x := F) fun _ _ ↦
    ⟨freq_nonneg .., freq_le_one ..⟩
  have huf := hu.comp hφ.tendsto_atTop
  have hlim' := tendsto_pi_nhds.mp hlim
  refine ⟨f,fun a ↦ (hf a).1,?_,?_,?_⟩
  · intro a
    have hll := (full_freq_tendsto hst a).comp huf
    by_cases ha : a = 0
    · have hnb : a ∉ block s t := fun h ↦ (block_pos h).ne' ha
      simpa [F, Function.comp_def, freq, mass, hnb] using (le_of_tendsto_of_tendsto'
        (hlim' a) (hll.const_mul H) (fun n ↦ by simp [F, freq, hnb]))
    have hp := Nat.pos_of_ne_zero ha
    have ht : Tendsto (fun n : ℕ ↦ n / a) atTop atTop := by
      refine tendsto_atTop.2 (fun b ↦ ?_)
      filter_upwards [eventually_ge_atTop (b * a)] with n hn
      exact (Nat.le_div_iff_mul_le hp).mpr hn
    have hle (c : ℝ) (hc : H < c) : f a ≤ c * mass s t a := by
      refine le_of_tendsto_of_tendsto (hlim' a) (hll.const_mul c) ?_
      filter_upwards [(ht.comp huf).eventually (seen_eventually t hc)] with n hn
      exact freq_cap (hSafe (φ n)) hn hst
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] H) (tendsto_const_nhds (x := f a))
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi H) tendsto_id).mul_const (mass s t a)) ?_
    exact eventually_mem_nhdsWithin.mono (fun c h ↦ hle c h)
  · have hsum := tendsto_tsum_of_dominated_convergence (summable_smooth t) hlim'
      (Eventually.of_forall fun _ _ ↦ by
        dsimp only [Function.comp_apply,F]
        rw [Real.norm_of_nonneg (freq_nonneg ..)]; exact freq_le)
    refine le_of_tendsto_of_tendsto' (((tendsto_rough s).comp huf).const_mul h) hsum ?_
    intro i
    dsimp only [Function.comp_apply, F]
    rw [freq_total hst (hY _),hbest _,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hopt _) (by positivity)
  · intro A m hm hA
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum A (fun a _ ↦ hlim' a))
      (((rough_ratio_limit t m).comp huf).const_mul (best A)) ?_
    exact fun i ↦ freq_sum_le (hSafe (φ i)) hm hA

end
end CubeTransfer

/- # Large sets in harmonic measure with uniform guarantees on all subsets -/
namespace CubeTransfer
open Finset Filter Topology
noncomputable section

/-- Every subset whose maximum and minimum have ratio at most `C`
has a safe subset of relative size `c/C` or larger. -/
def Cap (X : Finset ℕ) (c : ℝ) := ∀ A ⊆ X, ∀ C : ℕ,
    (∀ x ∈ A, ∀ y ∈ A, x ≤ C * y) → c * A.card ≤ C * best A

lemma good_profile {s t : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}
    (hB : ∀ a ∈ B, a ∈ block s t ∧ H / 2 * mass s t a ≤ f a)
    (hf : ∀ (A : Finset ℕ) (m : ℕ), 0 < m → (∀ a ∈ A, a ∈ block s t ∧ m ≤ a) →
        ∑ a ∈ A, f a ≤ best A * (rate t / m)) : Cap B (H / 2) := by
  intro A hA C hC
  rcases A.eq_empty_or_nonempty with rfl|h
  · simp
  let m := A.min' h
  have hmem : m ∈ A := A.min'_mem h
  have hp := block_pos (hB _ (hA hmem)).1
  have hd := rate_pos t
  have hH := H_nonneg
  apply le_of_mul_le_mul_right _ (by positivity : 0 < rate t / (m : ℝ))
  calc
    _ = ∑ _a ∈ A, (H / 2) * (rate t / m) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ A, (C : ℝ) * f a := by
      apply sum_le_sum
      intro a ha
      obtain ⟨h1,h2⟩ := hB a (hA ha)
      have ha' := block_pos h1
      calc
        _ ≤ H / 2 * (C * mass s t a) := by
          rw [mass, if_pos h1, ← mul_div_assoc (C:ℝ)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm (C:ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hC a ha m hmem) hd.le
        _ = C * (H / 2 * mass s t a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf _ _ hp (fun a ha ↦
        ⟨(hB a (hA ha)).1,A.min'_le _ ha⟩)) (by positivity)

lemma dense_block (hH : 0 < H) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℕ, ∀ t ≥ s, ∃ B : Finset ℕ, (∀ a ∈ B, a ∈ block s t) ∧
      (1-ε) * rate s < ∑ a ∈ B, mass s t a ∧ Cap B (H / 2) := by
  have hlt : H * (1 - ε / 2) < H := by nlinarith
  obtain ⟨h,⟨s,hs⟩,hh⟩ := exists_lt_of_lt_csSup levels_nonempty hlt
  refine ⟨s, fun t hst ↦ ?_⟩
  obtain ⟨f,h0,h1,h2,h3⟩ := profile hst hs
  have hsm := mass_summable hst
  have hf := (hsm.mul_left H).of_nonneg_of_le h0 h1
  obtain ⟨F,hF⟩ := (hf.hasSum.eventually_const_lt
    ((mul_lt_mul_of_pos_right hh (rate_pos s)).trans_le h2)).exists
  let B := F.filter (fun a ↦ a ∈ block s t ∧ H / 2 * mass s t a ≤ f a)
  have hB : ∀ a ∈ B, a ∈ block s t ∧ H / 2 * mass s t a ≤ f a :=
    fun a ha ↦ (mem_filter.mp ha).2
  refine ⟨B,fun a ha ↦ (hB _ ha).1,?_,good_profile hB h3⟩
  have hle : ∑ a ∈ F, f a ≤ H / 2 * (∑ a ∈ F, mass s t a) + H / 2 * ∑ a ∈ B, mass s t a := by
    unfold B
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    split
    next => linarith [h1 a]
    next h =>
      by_cases hm : a ∈ block s t
      · linarith [lt_of_not_ge (fun h' ↦ h ⟨hm,h'⟩ : ¬ H/2 * mass s t a ≤ f a)]
      · have := h1 a
        simp [mass, hm] at this ⊢
        exact this
  have hm := hsm.sum_le_tsum F (fun a _ ↦ mass_nonneg ..)
  rw [mass_sum hst] at hm
  apply lt_of_mul_lt_mul_left _ hH.le
  linarith [mul_le_mul_of_nonneg_left hm hH.le]

lemma best_scale {d : ℕ} {A B : Finset ℕ} (hd : 0 < d)
    (h : ∀ a ∈ A, a * d ∈ B) : best A ≤ best B := by
  obtain ⟨Z,hZ,hS,e⟩ := best_attained A
  have hsub : Z.image (· * d) ⊆ B := image_subset_iff.mpr (fun _ ha ↦ h _ (hZ ha))
  have hs : Safe (Z.image (· * d)) := by
    intro _ ha _ hb _ hu _ hv
    obtain ⟨a,haZ,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbZ,rfl⟩ := mem_image.mp hb
    obtain ⟨u,huZ,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hvZ,rfl⟩ := mem_image.mp hv
    simp only [mul_pow, ← add_mul, Nat.mul_left_inj (pow_ne_zero 3 hd.ne'), Nat.mul_left_inj hd.ne']
    exact hS haZ hbZ huZ hvZ
  have he := card_le_best hsub hs
  rwa [card_image_of_injective _ (fun _ _ eq ↦ Nat.eq_of_mul_eq_mul_right hd eq), e] at he

def assemble (U B : Finset ℕ) := (U ×ˢ B).image fun z ↦ z.2 * z.1

lemma cap_assemble {U B : Finset ℕ} {c : ℝ} (hp : 0 < U.card) (hU : ∀ d ∈ U, 0 < d)
    (hc : 0 ≤ c) (hB : Cap B c) : Cap (assemble U B) (c / U.card) := by
  intro A hA C hC
  let F (d : ℕ) := B.filter fun a ↦ a * d ∈ A
  have hcard : A.card ≤ ∑ d ∈ U, #(F d) := by
    have hs : A ⊆ U.biUnion (fun d ↦ (F d).image (· * d)) := by
      intro a ha
      obtain ⟨⟨d,b⟩,hy,rfl⟩ := mem_image.mp (hA ha)
      obtain ⟨hd,hb⟩ := mem_product.mp hy
      exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,ha⟩,rfl⟩⟩
    exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    c * A.card ≤ c * ↑(∑ d ∈ U, #(F d)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hc
    _ = ∑ d ∈ U, c * #(F d) := by rw [Nat.cast_sum,mul_sum]
    _ ≤ ∑ _d ∈ U, C * best A := by
      apply sum_le_sum
      intro d hd
      have hfd : ∀ a ∈ F d, a * d ∈ A := fun _ ha ↦ (mem_filter.mp ha).2
      apply le_trans _ (mul_le_mul_of_nonneg_left (best_scale (hU _ hd) hfd) (Nat.cast_nonneg C))
      apply hB _ (filter_subset ..)
      intro a ha b hb
      apply le_of_mul_le_mul_right _ (hU d hd)
      rw [mul_assoc]
      exact hC _ (hfd a ha) _ (hfd b hb)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

lemma mass_assemble {s t : ℕ} (hst : s ≤ t) {U B : Finset ℕ}
    (hU : ∀ a ∈ U, a ∈ block 0 s) (hB : ∀ a ∈ B, a ∈ block s t) :
    ∑ a ∈ assemble U B, mass 0 t a =
      (∑ a ∈ U, mass 0 s a) * (∑ a ∈ B, mass s t a) / rate s := by
  have hinj : Set.InjOn (fun z : ℕ × ℕ ↦ z.2 * z.1) ↑(U ×ˢ B) := by
    rintro ⟨d,a⟩ hx ⟨e,b⟩ hy (eq : a * d = b * e)
    obtain ⟨hd,ha⟩ := mem_product.mp hx
    obtain ⟨he,hb⟩ := mem_product.mp hy
    have hab : a = b := split_inj (hU d hd).1 (hU e he).1 (hB a ha).2 (hB b hb).2 eq
    subst b
    have hde : d = e := Nat.eq_of_mul_eq_mul_left (block_pos (hB a ha)) eq
    subst e
    rfl
  rw [assemble, sum_image hinj, sum_product, sum_mul, sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun a ha ↦ ?_
  have ham : a * d ∈ block 0 t := mem_block.mpr ⟨Nat.mul_mem_smoothNumbers (hB a ha).1
    (Nat.smoothNumbers_mono (Nat.succ_le_succ hst) (hU d hd).1),by simp⟩
  have hp := rate_pos s
  simp only [mass, if_pos ham, if_pos (hU d hd), if_pos (hB a ha), Nat.cast_mul]
  rw [div_eq_mul_inv, mul_inv]
  field_simp

lemma large_finite {s t : ℕ} (hst : s ≤ t) {v : ℝ} (hv : v < rate s) :
    ∃ U : Finset ℕ, (∀ a ∈ U, a ∈ block s t) ∧ v < ∑ a ∈ U, mass s t a := by
  rw [← mass_sum hst] at hv
  obtain ⟨F,hF⟩ := ((mass_summable hst).hasSum.eventually_const_lt hv).exists
  refine ⟨F.filter (· ∈ block s t),fun a ha ↦ (mem_filter.mp ha).2,?_⟩
  rw [sum_filter_of_ne]
  · exact hF
  · intro a _ hn
    by_contra h; simp [mass,h] at hn

/-- Assuming only positive upper limiting density, we get at *all* large
cutoffs a uniformly good cloud with arbitrarily small harmonic complement. -/
theorem harmonic_transfer (hD : 0 < D) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∃ X : Finset ℕ,
      1 - ε < ∑ a ∈ X, mass 0 t a ∧ Cap X c := by
  have hH := H_pos_iff.mpr hD
  obtain ⟨s,hs⟩ := dense_block hH (show 0 < ε/2 by positivity)
  obtain ⟨U,hU,hL⟩ := large_finite (Nat.zero_le s)
    (show 1 - ε/2 < rate 0 by rw [rate_zero]; linarith)
  have hp : 0 < U.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty] at hL
    linarith
  refine ⟨H / 2 / U.card,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop s] with t hst
  obtain ⟨B,hB,hL',hc⟩ := hs t hst
  refine ⟨assemble U B,?_,cap_assemble hp (fun a ha ↦ block_pos (hU a ha)) (by positivity) hc⟩
  rw [mass_assemble hst hU hB, lt_div_iff₀ (rate_pos s)]
  have hp1 : 0 < 1 - ε / 2 := by linarith
  have hspos := rate_pos s
  calc
    _ ≤ (1-ε/2) * ((1-ε/2) * rate s) := by rw [← mul_assoc]; gcongr; nlinarith
    _ < _ := mul_lt_mul hL hL'.le (by positivity) (hp1.trans hL).le

end
end CubeTransfer

/-
# Simultaneous thinning

Suppose each integer has at most `k` tags and within every single tag the
optimum is bounded below by a constant times the size on every subset.
Thin simultaneously by keeping a potential based on how many tags each
vertex has left to process. The bound does not depend on the number of tags.
-/
namespace CubeTransfer
open Finset
noncomputable section

lemma select_weighted {k : ℕ} {d r : ℝ} (hr : 0 < r) (h : r * (k + 1) ≤ d)
    (w : ℕ → ℕ) {Y : Finset ℕ} (hw : ∀ a ∈ Y, w a ≤ k)
    (hI : ∀ A ⊆ Y, d * A.card ≤ best A) :
    ∃ Z ⊆ Y, Safe Z ∧ r * ∑ a ∈ Y, r ^ w a ≤ ∑ a ∈ Z, r ^ w a := by
  let F (j : ℕ) := Y.filter (fun a ↦ w a = j)
  have hn : (range (k + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i,_,hi⟩ := exists_max_image (range (k+1)) (fun j ↦ (F j).card * r ^ j) hn
  obtain ⟨Z,hZ,hs,e⟩ := best_attained (F i)
  refine ⟨Z,hZ.trans (filter_subset ..),hs,?_⟩
  have heq (U : Finset ℕ) (j : ℕ) (hU : U ⊆ F j) :
      ∑ a ∈ U, r ^ w a = U.card * r ^ j := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp (hU ha)).2]
  have hm : ∀ a ∈ Y, w a ∈ range (k+1) := fun a ha ↦ mem_range.mpr (Nat.lt_succ_of_le (hw a ha))
  rw [← sum_fiberwise_of_maps_to hm, heq Z i hZ, e]
  calc
    _ ≤ r * ∑ _j ∈ range (k+1), #(F i) * r ^ i := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      refine sum_le_sum fun j hj ↦ ?_
      rw [heq _ j (Subset.refl (F j))]
      exact hi j hj
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, ← mul_assoc,
        ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (hI _ (filter_subset ..))

def hits (P : Finset ℕ) (a : ℕ) := #(P.filter (· ∣ a))

def zone (p : ℕ) (Y : Finset ℕ) := Y.filter (p ∣ ·)

lemma select_many_aux {k : ℕ} {d r : ℝ} (hr : 0 < r) (h : r * (k + 1) ≤ d)
    {P Y : Finset ℕ} (hw : ∀ a ∈ Y, hits P a ≤ k)
    (hI : ∀ p ∈ P, ∀ A ⊆ zone p Y, d * A.card ≤ best A) :
    ∃ Z ⊆ Y, (∀ p ∈ P, Safe (zone p Z)) ∧ ∑ a ∈ Y, r ^ hits P a ≤ Z.card := by
  induction P using Finset.induction_on generalizing Y with
  | empty => exact ⟨Y,Subset.refl _,by simp,by simp [hits]⟩
  | @insert p P hp ih =>
    have hsub : ∀ a ∈ Y, hits P a ≤ k := fun a ha ↦
      (card_le_card (filter_subset_filter (· ∣ a) (subset_insert ..))).trans (hw a ha)
    obtain ⟨Z,hZ,hs,hb⟩ := select_weighted hr h (hits P) (Y := zone p Y)
      (fun a ha ↦ hsub a (mem_filter.mp ha).1) (hI p (mem_insert_self ..))
    let W := Y.filter (fun a ↦ ¬p ∣ a)
    have hsub' : Z ∪ W ⊆ Y := union_subset (hZ.trans (filter_subset ..)) (filter_subset ..)
    obtain ⟨X,hX,hf,hXw⟩ := ih (Y := Z ∪ W) (fun a ha ↦ hsub a (hsub' ha))
      (fun q hq A hA ↦ hI q (mem_insert_of_mem hq) A
        (hA.trans (filter_subset_filter (q ∣ ·) hsub')))
    refine ⟨X,hX.trans hsub',?_,le_trans ?_ hXw⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · apply hs.mono
        intro a ha
        obtain ⟨hax,hpa⟩ := mem_filter.mp ha
        exact (mem_union.mp (hX hax)).resolve_right (fun hw ↦ (mem_filter.mp hw).2 hpa)
      · exact hf _ hq
    · have hdis : Disjoint Z W := Disjoint.mono_left hZ (disjoint_filter_filter_not ..)
      rw [← sum_filter_add_sum_filter_not Y (p ∣ ·),sum_union hdis]
      refine add_le_add (le_trans (le_of_eq ?_) hb) (le_of_eq ?_)
      · rw [mul_sum]
        refine sum_congr rfl fun a ha ↦ ?_
        have hn : p ∉ P.filter (· ∣ a) := fun h ↦ hp (mem_filter.mp h).1
        rw [hits,hits,filter_insert,if_pos (mem_filter.mp ha).2,card_insert_of_notMem hn,pow_succ',
          mul_comm,mul_comm]
      · refine sum_congr rfl fun a ha ↦ ?_
        rw [hits,hits,filter_insert,if_neg (mem_filter.mp ha).2]

theorem select_many {k : ℕ} {d : ℝ} (hd : 0 < d) :
    ∃ b : ℝ, 0 < b ∧ ∀ (P Y : Finset ℕ), (∀ a ∈ Y, hits P a ≤ k) →
      (∀ p ∈ P, ∀ A ⊆ zone p Y, d * A.card ≤ best A) →
      ∃ Z ⊆ Y, (∀ p ∈ P, Safe (zone p Z)) ∧ b * Y.card ≤ Z.card := by
  let r := min 1 (d / (k+1))
  have hp : 0 < r := by unfold r; positivity
  refine ⟨r^k,by positivity,?_⟩
  intro P Y hw hI
  have h : r * (k+1) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨Z,hZ,hs,hc⟩ := select_many_aux hp h hw hI
  refine ⟨Z,hZ,hs,le_trans ?_ hc⟩
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a ha ↦ pow_le_pow_of_le_one hp.le (min_le_left ..) (hw a ha)

lemma cap_zone {c : ℝ} {C p : ℕ} {X Y : Finset ℕ} (hC : 0 < C) (hp : 0 < p)
    (hcomp : ∀ x ∈ Y, ∀ y ∈ Y, x ≤ C * y) (hX : Cap X c)
    (hY : ∀ a ∈ Y, p ∣ a → a / p ∈ X) :
    ∀ A ⊆ zone p Y, c / C * A.card ≤ best A := by
  intro A hA
  have ha : ∀ a ∈ A, a / p * p = a :=
    fun _ h ↦ Nat.div_mul_cancel (mem_filter.mp (hA h)).2
  let B := A.image (· / p)
  have hB : B ⊆ X := image_subset_iff.mpr (fun a h ↦
    hY a (mem_filter.mp (hA h)).1 (mem_filter.mp (hA h)).2)
  have hcard : B.card = A.card := card_image_of_injOn fun a h b h' e ↦
    (ha a h).symm.trans ((congrArg (· * p) e).trans (ha b h'))
  have hbest : best B ≤ best A := by
    apply best_scale hp
    intro x hx
    obtain ⟨a,hm,rfl⟩ := mem_image.mp hx
    rwa [ha a hm]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← hcard,mul_comm (best A)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hbest (Nat.cast_nonneg C))
  apply hX _ hB
  intro x hx y hy
  obtain ⟨a,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hn,rfl⟩ := mem_image.mp hy
  apply le_of_mul_le_mul_right _ hp
  rw [ha a hm,mul_assoc,ha b hn]
  exact hcomp _ (mem_filter.mp (hA hm)).1 _ (mem_filter.mp (hA hn)).1

end
end CubeTransfer

/-
# Transferring density to all constraints involving a common large prime

The harmonic deficit of a cloud controls the total number of exceptions
in all the prime tags at once, using just Chebyshev's upper bound. We
charge every vertex not covered through some tag, before any thinning.
-/
namespace CubeTransfer
open Finset Filter Real
noncomputable section

def tags (k n : ℕ) := n.primesLE.filter (fun p ↦ n < p ^ k)

lemma mem_tags {k n p : ℕ} : p ∈ tags k n ↔ p ≤ n ∧ p.Prime ∧ n < p ^ k := by
  simp [tags, Nat.mem_primesLE, and_assoc]

lemma hits_le {k n a : ℕ} (hk : 0 < k) (ha : 0 < a) (han : a ≤ n) :
    hits (tags k n) a ≤ k := by
  let P := (tags k n).filter (· ∣ a)
  have hP : P ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_tags.mp h).2.1,h',ha.ne'⟩
  have hd := dvd_trans (prod_dvd_prod_of_subset _ _ (fun p ↦ p) hP) (Nat.prod_primeFactors_dvd a)
  have hn := ha.trans_le han
  by_contra! h
  change k < P.card at h
  have : n ^ P.card < n ^ k := calc
    _ = ∏ _p ∈ P, n := (prod_const n).symm
    _ < ∏ p ∈ P, p ^ k := prod_lt_prod_of_nonempty (fun _ _ ↦ hn)
      (fun p hp ↦ (mem_tags.mp (mem_filter.mp hp).1).2.2) (card_pos.mp (hk.trans h))
    _ = (∏ p ∈ P, p) ^ k := prod_pow .. 
    _ ≤ n ^ k := Nat.pow_le_pow_left ((Nat.le_of_dvd ha hd).trans han) _
  exact (Nat.pow_le_pow_right hn h.le).not_gt this

def row (k n a : ℕ) := (n / a).primesLE.filter (fun p ↦ n < p ^ k)

lemma row_estimate {k n a : ℕ} (ha : a ∈ Icc 1 n) :
    #(row k n a) * log n ≤ (k : ℝ) * log 4 * n / a := by
  have hp : 0 < a := (mem_Icc.mp ha).1
  have hn := hp.trans_le (mem_Icc.mp ha).2
  calc
    _ = ∑ _p ∈ row k n a, log n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ row k n a, (k:ℝ) * log p := by
      refine sum_le_sum fun p h ↦ ?_
      have hl : n < p^k := (mem_filter.mp h).2
      rw [← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast hl.le)
    _ ≤ (k : ℝ) * Chebyshev.theta ((n/a : ℕ) : ℝ) := by
      rw [← mul_sum, Chebyshev.theta_eq_sum_primesLE_log]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun p h _ ↦ log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le))
    _ ≤ (k : ℝ) * (log 4 * ((n:ℝ) / a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
        (mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity))
    _ = _ := by ring

def uncovered (k n : ℕ) (X : Finset ℕ) :=
  (Icc 1 n \ X).biUnion fun a ↦ (row k n a).image (a * ·)

lemma covered {k n p a : ℕ} {X : Finset ℕ} (ha : a ∈ Icc 1 n) (h : a ∉ uncovered k n X)
    (hp : p ∈ tags k n) (hd : p ∣ a) : a / p ∈ X := by
  by_contra h'
  obtain ⟨_,hp,hk⟩ := mem_tags.mp hp
  have hpos : 0 < a := (mem_Icc.mp ha).1
  have hq : a/p ∈ Icc 1 n := mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) hp.pos,(Nat.div_le_self ..).trans (mem_Icc.mp ha).2⟩
  apply h
  refine mem_biUnion.mpr ⟨a/p,mem_sdiff.mpr ⟨hq,h'⟩,mem_image.mpr
    ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp⟩,hk⟩,Nat.div_mul_cancel hd⟩⟩
  rw [Nat.le_div_iff_mul_le (show 0 < a/p from (mem_Icc.mp hq).1),Nat.mul_div_cancel' hd]
  exact (mem_Icc.mp ha).2

lemma mass_outside {X : Finset ℕ} {n : ℕ} {δ : ℝ} (hX : 1 - δ < ∑ a ∈ X, mass 0 n a) :
    ∑ a ∈ Icc 1 n \ X, rate n / a ≤ δ := by
  have h := (mass_summable (Nat.zero_le n)).sum_le_tsum ((Icc 1 n \ X) ∪ X)
    (fun a _ ↦ mass_nonneg ..)
  rw [sum_union sdiff_disjoint, mass_sum (Nat.zero_le n), rate_zero] at h
  have heq : (∑ a ∈ Icc 1 n \ X, rate n / a) = ∑ a ∈ Icc 1 n \ X, mass 0 n a := by
    refine sum_congr rfl fun a ha ↦ ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_sdiff.mp ha).1
    have ham : a ∈ block 0 n := mem_block.mpr
      ⟨Nat.mem_smoothNumbers_of_lt hl (Nat.lt_succ_of_le hu),by simp⟩
    rw [mass,if_pos ham]
  rw [heq]; linarith

lemma uncovered_bound {k n : ℕ} {X : Finset ℕ} {δ : ℝ} (hn : 2 ≤ n)
    (hX : 1 - δ < ∑ a ∈ X, mass 0 n a) :
    #(uncovered k n X) * (rate n * log n) ≤ (k:ℝ) * log 4 * n * δ := by
  have hrate := rate_pos n
  have h1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have hlog := log_pos h1
  have hcard : #(uncovered k n X) ≤ ∑ a ∈ Icc 1 n \ X, #(row k n a) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
  calc
    _ ≤ (↑(∑ a ∈ Icc 1 n \ X, #(row k n a)) : ℝ) * (rate n * log n) := by gcongr
    _ ≤ (k:ℝ) * log 4 * n * ∑ a ∈ Icc 1 n \ X, rate n / a := by
      rw [Nat.cast_sum, sum_mul, mul_sum]
      refine sum_le_sum fun a ha ↦ ?_
      calc
        _ = rate n * (#(row k n a) * log n) := by ring
        _ ≤ rate n * ((k:ℝ) * log 4 * n / a) :=
          mul_le_mul_of_nonneg_left (row_estimate (mem_sdiff.mp ha).1) hrate.le
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_outside hX) (by positivity)

/-- The exceptional vertices may be discarded before being given `Y`. -/
theorem tag_transfer (hD : 0 < D) {ε : ℝ} (he : 0 < ε) {k C : ℕ} (hk : 0 < k)
    (hC : 0 < C) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ ε * n ∧
      ∀ Y ⊆ Icc 1 n \ E, (∀ x ∈ Y, ∀ y ∈ Y, x ≤ C * y) →
        ∃ Z ⊆ Y, (∀ p ∈ tags k n, Safe (zone p Z)) ∧ b * Y.card ≤ Z.card := by
  obtain ⟨l,hl,hl'⟩ := totient_log_bound
  let δ := min (1/2) (ε*l / (k * log 4))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc,h⟩ := harmonic_transfer hD hδ (show δ < 1 from
    lt_of_le_of_lt (min_le_left ..) (by norm_num))
  obtain ⟨b,hb,hb'⟩ := select_many (k := k) (show 0 < c / C by positivity)
  refine ⟨b,hb,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with n hX hn
  obtain ⟨X,hX,hcap⟩ := hX
  refine ⟨uncovered k n X,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hl
    have hd : δ * (k * log 4) ≤ ε*l := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    calc
      _ ≤ #(uncovered k n X) * (rate n * log n) :=
        mul_le_mul_of_nonneg_left (hl' n hn) (by positivity)
      _ ≤ (k:ℝ) * log 4 * n * δ := uncovered_bound hn hX
      _ ≤ _ := (show (k:ℝ) * log 4 * n * δ = δ * (k * log 4) * n by ring).le.trans
        ((mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)).trans_eq (by ring))
  · intro Y hY hcY
    apply hb' _ Y
    · intro a ha
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_sdiff.mp (hY ha)).1
      exact hits_le hk hl hu
    · intro p hp
      exact cap_zone hC (mem_tags.mp hp).2.1.pos hcY hcap (fun _ ha hd ↦
        covered (mem_sdiff.mp (hY ha)).1 (mem_sdiff.mp (hY ha)).2 hp hd)

end
end CubeTransfer

/- # Control of the factor supported on small primes -/
namespace CubeTransfer
open Finset Real
noncomputable section

def load (t a : ℕ) := ∑ p ∈ t.factorial.primeFactors, (a.factorization p : ℝ) * log p

lemma load_nonneg (t a : ℕ) : 0 ≤ load t a := by
  refine sum_nonneg fun p hp ↦ ?_
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))

lemma sum_load (n : ℕ) {t : ℕ} (ht : 0 < t) :
    ∑ a ∈ Icc 1 n, load t a ≤ n * (4 * log t) := by
  have e : ∏ a ∈ Icc 1 n, a = n.factorial := by
    rw [← Ico_add_one_right_eq_Icc,prod_Ico_eq_prod_range,Nat.factorial_eq_prod_range_add_one]
    simp [add_comm]
  unfold load
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_prime_sum ht) (Nat.cast_nonneg n))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast hpr.one_le)
  have ee : ∑ i ∈ Icc 1 n, i.factorization p = n.factorial.factorization p := by
    conv_rhs => rw [← e]
    exact (Nat.factorization_prod_apply (fun a ha ↦
      (show 0 < a from (mem_Icc.mp ha).1).ne')).symm
  rw [← sum_mul, ← Nat.cast_sum, ee, ← mul_div_assoc,mul_comm (n:ℝ),mul_div_assoc,
    mul_comm _ (log p)]
  apply mul_le_mul_of_nonneg_left _ hlog
  have hc : ((p-1 : ℕ):ℝ) = p-1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hpr.one_le
  rw [← hc]
  exact (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hpr n)).trans Nat.cast_div_le

lemma log_dvd_le_load {a u t : ℕ} (ha : 0 < a) (hd : u ∣ a)
    (hs : ∀ p : ℕ, p.Prime → p ∣ u → p ≤ t) : log u ≤ load t a := by
  have hu : u ≠ 0 := by intro h; simp [h] at hd; omega
  have ht : u.primeFactors ⊆ t.factorial.primeFactors := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h1,h1.dvd_factorial.mpr (hs p h1 h2),t.factorial_ne_zero⟩
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun p ↦ (a.factorization p : ℝ) * log p)
    ht (fun p hp _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))))
  refine sum_le_sum fun p hp ↦ ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.factorization_le_iff_dvd hu ha.ne').mpr hd p))
    (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))

def threshold (k n : ℕ) := Nat.findGreatest (fun p ↦ p ^ k ≤ n) n

def heavy (r k n : ℕ) := (Icc 1 n).filter (fun a ↦ log n ≤ r * load (threshold k n) a)

lemma heavy_bound {r k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    (#(heavy r k n) : ℝ) ≤ 4 * r / k * n := by
  have hn' : 1 ≤ n := by omega
  have hpos : 0 < threshold k n := Nat.le_findGreatest hn' (by simp [hn'])
  have hth : (threshold k n)^k ≤ n := Nat.findGreatest_spec (P := fun p ↦ p ^ k ≤ n) hn' (by simp [hn'])
  have hl := log_le_log (show 0 < (threshold k n : ℝ) ^ k by positivity)
    (show (threshold k n : ℝ) ^ k ≤ (n:ℝ) by exact_mod_cast hth)
  rw [log_pow] at hl
  have hlog : 0 < log n := log_pos (by exact_mod_cast (show 1 < n from hn))
  apply le_of_mul_le_mul_right _ hlog
  calc
    _ = ∑ _a ∈ heavy r k n, log n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ heavy r k n, r * load (threshold k n) a :=
      sum_le_sum fun _ ha ↦ (mem_filter.mp ha).2
    _ ≤ r * ∑ a ∈ Icc 1 n, load (threshold k n) a := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun a _ _ ↦ load_nonneg ..)) (by positivity)
    _ ≤ (r : ℝ) * (n * (4 * log (threshold k n))) :=
      mul_le_mul_of_nonneg_left (sum_load n hpos) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ (r:ℝ) by positivity)
      field_simp
      linarith

lemma big_has_tag {a u r k n : ℕ} (ha : a ∈ Icc 1 n) (hw : a ∉ heavy r k n)
    (hd : u ∣ a) (hu : n < u ^ r) : ∃ p ∈ tags k n, p ∣ u := by
  by_contra! h
  obtain ⟨hpos,han⟩ := mem_Icc.mp ha
  have hl := log_dvd_le_load (t := threshold k n) hpos hd (by
    intro p hp hd'
    have hpn := (Nat.le_of_dvd hpos (dvd_trans hd' hd)).trans han
    exact Nat.le_findGreatest hpn (le_of_not_gt (fun h' ↦ h p
      (mem_tags.mpr ⟨hpn,hp,h'⟩) hd')))
  apply hw
  refine mem_filter.mpr ⟨ha,?_⟩
  calc
    _ ≤ log ((u:ℝ)^r) := log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hu.le)
    _ = (r:ℝ) * log u := log_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end
end CubeTransfer

/-
# A two-ended criterion for the cubes

The two conditions are a positive limsup, and a uniform construction
against the patterns with small common divisor. The constructions in
these two conditions need not be compatible with each other.
-/
namespace CubeTransfer
open Finset Filter
noncomputable section

/-- A Sidon condition against all patterns with small common divisor. -/
def TopSafe (r n : ℕ) (Y : Finset ℕ) : Prop :=
  ∀ ⦃a⦄, a ∈ Y → ∀ ⦃b⦄, b ∈ Y → ∀ ⦃c⦄, c ∈ Y → ∀ ⦃d⦄, d ∈ Y →
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 →
      ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∨
        (∃ u : ℕ, u ∣ a ∧ u ∣ b ∧ u ∣ c ∧ u ∣ d ∧ n < u ^ r)

def TopPositive : Prop := ∃ r : ℕ, 0 < r ∧ ∃ c : ℝ, 0 < c ∧
  ∀ᶠ n : ℕ in atTop, ∃ Y ⊆ Icc 1 n, TopSafe r n Y ∧ c * n ≤ Y.card

lemma safe_of_zones {r n k : ℕ} {Y Z : Finset ℕ} (hY : Y ⊆ Icc 1 n) (hZ : Z ⊆ Y)
    (htop : TopSafe r n Y) (hw : ∀ a ∈ Z, a ∉ heavy r k n)
    (htag : ∀ p ∈ tags k n, Safe (zone p Z)) : Safe Z := by
  intro a ha b hb c hc d hd e
  rcases htop (hZ ha) (hZ hb) (hZ hc) (hZ hd) e with h | ⟨u,ua,ub,uc,ud,hu⟩
  · exact h
  obtain ⟨p,hp,dp⟩ := big_has_tag (hY (hZ ha)) (hw a ha) ua hu
  exact htag p hp (mem_filter.mpr ⟨ha,dp.trans ua⟩) (mem_filter.mpr ⟨hb,dp.trans ub⟩)
    (mem_filter.mpr ⟨hc,dp.trans uc⟩) (mem_filter.mpr ⟨hd,dp.trans ud⟩) e

lemma choose_large {ε : ℝ} (he : 0 < ε) (v : ℝ) (hv : 0 ≤ v) :
    ∃ k : ℕ, 0 < k ∧ v / k ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (v / ε)
  have hp : 0 < (k:ℝ) := (div_nonneg hv he.le).trans_lt hk
  refine ⟨k,by exact_mod_cast hp,(div_le_iff₀ hp).mpr ?_⟩
  rw [mul_comm]; exact ((div_lt_iff₀ he).mp hk).le

/-- Further thinning of *any* uniformly dense input solving the small-gcd end. -/
theorem inherit (hD : 0 < D) (r : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n : ℕ in atTop, ∀ Y ⊆ Icc 1 n, TopSafe r n Y →
      u * n ≤ Y.card → ∃ Z ⊆ Y, Safe Z ∧ v * n ≤ Z.card := by
  have he : 0 < u / 8 := by positivity
  obtain ⟨C,hC,hC'⟩ := choose_large he 1 (by norm_num)
  obtain ⟨k,hk,hk'⟩ := choose_large he (4 * r) (by positivity)
  obtain ⟨b,hb,hb'⟩ := tag_transfer hD he hk hC
  refine ⟨b * (u / 2),by positivity,?_⟩
  filter_upwards [hb', eventually_ge_atTop 2] with n hn hn'
  intro Y hY htop hsize
  obtain ⟨E,hE,h⟩ := hn
  let bad := E ∪ heavy r k n ∪ Icc 1 (n/C)
  let A := Y \ bad
  have hsmall : (#(Icc 1 (n/C)) : ℝ) ≤ u / 8 * n := by
    calc
      _ = ↑(n/C : ℕ) := by simp
      _ ≤ (n:ℝ) / C := Nat.cast_div_le
      _ = 1 / (C:ℝ) * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (by positivity)
  have hheavy := (heavy_bound (r := r) hk hn').trans (mul_le_mul_of_nonneg_right hk'
    (Nat.cast_nonneg n))
  have hsizeA : u / 2 * n ≤ A.card := by
    have hcard : Y.card ≤ A.card + (E.card + #(heavy r k n) + #(Icc 1 (n/C))) :=
      card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
        (card_union_le _ _ |>.trans (Nat.add_le_add_right (card_union_le ..) _)) _)
    have hl : (Y.card:ℝ) ≤ A.card + ((E.card:ℝ) + #(heavy r k n) + #(Icc 1 (n/C))) := by
      exact_mod_cast hcard
    linarith [mul_nonneg hu.le (Nat.cast_nonneg (α := ℝ) n)]
  have hA : A ⊆ Icc 1 n \ E := by
    intro a ha
    obtain ⟨ha,h'⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hY ha, fun h ↦ h' (mem_union_left _ (mem_union_left _ h))⟩
  have hcomp : ∀ x ∈ A, ∀ y ∈ A, x ≤ C * y := by
    intro x hx y hy
    obtain ⟨hy',hbad⟩ := mem_sdiff.mp hy
    have hlt : n / C < y := lt_of_not_ge fun hle ↦ hbad (mem_union_right _
      (mem_Icc.mpr ⟨(mem_Icc.mp (hY hy')).1, hle⟩))
    have hl := (Nat.div_lt_iff_lt_mul hC).mp hlt
    rw [mul_comm] at hl
    exact (mem_Icc.mp (hY (mem_sdiff.mp hx).1)).2.trans hl.le
  obtain ⟨Z,hZ,hs,hcard⟩ := h A hA hcomp
  have hz : Z ⊆ Y := hZ.trans sdiff_subset
  refine ⟨Z,hz,safe_of_zones hY hz htop ?_ hs,?_⟩
  · intro a ha hh
    exact (mem_sdiff.mp (hZ ha)).2 (mem_union_left _ (mem_union_right _ hh))
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsizeA hb.le).trans hcard

theorem two_ended :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)) ↔ 0 < D ∧ TopPositive := by
  simp_rw [← opt_iff]
  constructor
  · rintro ⟨c,hc,h⟩
    constructor
    · by_contra! hd
      obtain ⟨n, hn, h1, h2⟩ := (h.and ((eventually_gt_atTop 0).and
        (eventually_lt_above_D (hd.trans_lt hc)))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (by positivity)).mpr hn)) h2
    · refine ⟨1,by decide,c,hc,?_⟩
      filter_upwards [h] with n hn
      obtain ⟨Y,hY,hs,e⟩ := best_attained (Icc 1 n)
      exact ⟨Y,hY,fun _ ha _ hb _ hd _ he eq ↦ Or.inl (hs ha hb hd he eq), hn.trans_eq e.symm⟩
  · rintro ⟨hd,r,_,u,hu,h⟩
    obtain ⟨v,hv,hv'⟩ := inherit hd r hu
    refine ⟨v,hv,?_⟩
    filter_upwards [h,hv'] with n hn h'
    obtain ⟨Y,hY,hs,hl⟩ := hn
    obtain ⟨Z,hZ,hS,hC⟩ := h' Y hY hs hl
    exact hC.trans (card_le_best (hZ.trans hY) hS)

end
end CubeTransfer
