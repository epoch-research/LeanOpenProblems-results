import Submission.Base

/-! Uniform reciprocal mass of split primes in sufficiently wide dyadic intervals. -/

noncomputable section
open Finset Filter
namespace Moat
namespace PrimeMass

open ArithmeticFunction vonMangoldt

open Complex LSeries in
/-- The two-sided version of `LSeries_residueClass_lower_bound`: as in its proof,
use the continuous extension of the difference from the principal part. -/
private lemma residue_bounds {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ {x : ℝ} (_ : x ∈ Set.Ioc 1 2),
      (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ ∑' n, residueClass a n / (n : ℝ) ^ x ∧
      (∑' n, residueClass a n / (n : ℝ) ^ x) ≤ (q.totient : ℝ)⁻¹ / (x - 1) + C := by
  have H {x : ℝ} (hx : 1 < x) :
      ∑' n, residueClass a n / (n : ℝ) ^ x =
        (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have hc : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ _ ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := bddAbove_def.mp <| isCompact_Icc.bddAbove_image hc.abs
  refine ⟨C, fun {x} hx ↦ ?_⟩
  have hb : |(LFunctionResidueClassAux a x).re| ≤ C :=
    hC _ (Set.mem_image_of_mem (fun y : ℝ ↦ |(LFunctionResidueClassAux a y).re|)
      (Set.mem_Icc_of_Ioc hx))
  rw [H hx.1]
  constructor <;> linarith only [abs_le.mp hb]

private def weight (t : ℝ) (n : ℕ) : ℝ :=
  residueClass (1 : ZMod 4) n / (n : ℝ) ^ (1 + t⁻¹)

private def total (t : ℝ) : ℝ := ∑' n, weight t n

private lemma weight_hasSum {t : ℝ} (ht : 0 < t) : HasSum (weight t) (total t) := by
  have hx : 1 < 1 + t⁻¹ := lt_add_of_pos_right _ (by positivity)
  exact (LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one (1 : ZMod 4)).trans_lt (mod_cast hx))).hasSum

private lemma total_bounds :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → t / 2 - C ≤ total t ∧ total t ≤ t / 2 + C := by
  obtain ⟨C, hC⟩ := residue_bounds (a := (1 : ZMod 4)) isUnit_one
  refine ⟨C, fun t ht ↦ ?_⟩
  have ht' : 0 < t := by linarith
  have hx : 1 + t⁻¹ ∈ Set.Ioc (1 : ℝ) 2 :=
    ⟨lt_add_of_pos_right _ (by positivity), by linarith [inv_le_one_of_one_le₀ ht]⟩
  specialize hC hx
  rw [show Nat.totient 4 = 2 by decide, add_sub_cancel_left, div_inv_eq_mul,
    show ((2 : ℕ) : ℝ)⁻¹ * t = t / 2 by push_cast; ring] at hC
  exact hC

private lemma weight_nonneg (t : ℝ) (n : ℕ) : 0 ≤ weight t n :=
  div_nonneg (residueClass_nonneg _ _) (by positivity)

private lemma weight_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    weight t n ≤ residueClass (1 : ZMod 4) n / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weight]
  refine div_le_div_of_nonneg_left (residueClass_nonneg _ _) (mod_cast hn) ?_
  conv_lhs => rw [← Real.rpow_one n]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_cast) (by simp; positivity)

/-- On the lower tail, changing the abscissa to `1 + 1/h` costs at most a factor two. -/
private lemma small {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (hs : n < 2^h) :
    weight (16 * h) n ≤ 2 * weight h n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (h : ℝ)⁻¹ ≤ 2 := by
    rw [Real.rpow_inv_le_iff_of_pos hn'.le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hs.le
  refine (weight_le (by positivity) n).trans ?_
  calc
    _ = (n : ℝ) ^ (h : ℝ)⁻¹ * weight h n := by
      rw [weight, Real.rpow_add hn', Real.rpow_one, div_mul_eq_div_div,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn' _).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (weight_nonneg _ _)

/-- On the upper tail, changing the abscissa to `1 + 1/(32h)` gains a factor four. -/
private lemma large {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (hl : 2^(64*h) ≤ n) :
    weight (16 * h) n ≤ (1 / 4) * weight (32 * h) n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 4 ≤ (n : ℝ) ^ (32 * (h : ℝ))⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by norm_num) hn'.le (by positivity)]
    rw [show 32 * (h : ℝ) = ((32*h : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← Nat.mul_assoc, show 2*32 = (64:ℕ) by rfl]
    exact_mod_cast hl
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (by norm_num : (0 : ℝ) < 4)]
  refine (mul_le_mul_of_nonneg_right hp (weight_nonneg _ _)).trans (le_of_eq ?_)
  have he : 1 + (16 * (h : ℝ))⁻¹ = 1 + (32 * (h : ℝ))⁻¹ + (32 * (h : ℝ))⁻¹ := by
    field_simp
    ring
  rw [weight, weight, he, Real.rpow_add hn' (1 + (32 * (h : ℝ))⁻¹), div_mul_eq_div_div,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn' _).ne']

private def primes (h : ℕ) : Finset ℕ :=
  (Ico (2^h) (2^(64*h))).filter fun n : ℕ ↦ n.Prime ∧ n % 4 = 1

private def other (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass (1 : ZMod 4) n) / n

private def middle (h n : ℕ) : ℝ := if n ∈ primes h then (n : ℝ)⁻¹ else 0

private lemma middle_hasSum (h : ℕ) : HasSum (middle h) (∑ n ∈ primes h, (n : ℝ)⁻¹) := by
  have hs : HasSum (middle h) (∑ n ∈ primes h, middle h n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ if_neg hn
  rwa [sum_congr rfl (fun n hn ↦ show middle h n = (n : ℝ)⁻¹ from if_pos hn)] at hs

/-- A summable majorant, separating the two tails, the non-primes, and the primes
in the target interval. -/
private lemma pointwise {h : ℕ} (hh : 0 < h) (n : ℕ) :
    weight (16 * h) n ≤ (2 * weight h n + (1 / 4) * weight (32 * h) n) +
      (other n + (64 * h) * middle h n) := by
  have hA : 0 ≤ 2 * weight h n := mul_nonneg (by norm_num) (weight_nonneg _ _)
  have hB : 0 ≤ (1 / 4) * weight (32 * h) n := mul_nonneg (by norm_num) (weight_nonneg _ _)
  have hC : 0 ≤ other n := by unfold other; positivity [residueClass_nonneg (1 : ZMod 4) n]
  have hD : 0 ≤ (64 * h) * middle h n := by unfold middle; positivity
  by_cases hp : n.Prime
  · rcases lt_or_ge n (2^h) with hs | hlo
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (small hh hp.pos hs) hB)
        (add_nonneg hC hD)
    rcases lt_or_ge n (2^(64*h)) with hhi | hl
    · refine le_add_of_nonneg_of_le (add_nonneg hA hB) ?_
      by_cases hm : (n : ZMod 4) = 1
      · refine le_add_of_nonneg_of_le hC ?_
        have hm' : n % 4 = 1 := by rw [← ZMod.val_natCast, hm]; rfl
        have hmem : n ∈ primes h := mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hp, hm'⟩
        have hlog : Real.log n ≤ 64 * (h : ℝ) := by
          calc
            _ ≤ Real.log ((2 : ℝ) ^ (64*h)) :=
              Real.log_le_log (mod_cast hp.pos) (by exact_mod_cast hhi.le)
            _ = 64 * (h : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
            _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
        refine (weight_le (by positivity) n).trans ?_
        rw [middle, if_pos hmem, ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (residueClass_le _ n).trans ((vonMangoldt_apply_prime hp).le.trans hlog)
      · have hz : residueClass (1 : ZMod 4) n = 0 :=
          Set.indicator_of_notMem (s := {m : ℕ | (m : ZMod 4) = 1}) (a := n) hm _
        rw [weight, hz, zero_div]
        exact add_nonneg hC hD
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hA (large hh hp.pos hl))
        (add_nonneg hC hD)
  · refine le_add_of_nonneg_of_le (add_nonneg hA hB) (le_add_of_le_of_nonneg ?_ hD)
    rw [other, if_neg hp]
    exact weight_le (by positivity) n

private lemma compare {h : ℕ} (hh : 0 < h) :
    total (16 * h) ≤ (2 * total h + (1 / 4) * total (32 * h)) +
      ((∑' n, other n) + (64 * h) * ∑ n ∈ primes h, (n : ℝ)⁻¹) := by
  have ho : HasSum other (∑' n, other n) :=
    (summable_residueClass_non_primes_div (1 : ZMod 4)).hasSum
  exact hasSum_le (pointwise hh) (weight_hasSum (by positivity))
    (((weight_hasSum (by positivity)).mul_left 2 |>.add
      ((weight_hasSum (by positivity)).mul_left (1 / 4))).add
        (ho.add ((middle_hasSum h).mul_left (64 * (h : ℝ)))))

private lemma one_block : ∀ᶠ h : ℕ in atTop, ∃ I : Finset SP,
    (∀ i ∈ I, 2^h ≤ i.p ∧ i.p < 2^(64*h)) ∧ 1 / 64 ≤ ∑ i ∈ I, (i.p : ℝ)⁻¹ := by
  obtain ⟨C, hC⟩ := total_bounds
  have he : ∀ᶠ h : ℕ in atTop, 13 / 4 * C + (∑' n, other n) ≤ (h : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he, eventually_ge_atTop 1] with h hc hh
  have ht : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hsum : 1 / 64 ≤ ∑ n ∈ primes h, (n : ℝ)⁻¹ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 64 * (h : ℝ))
    linarith only [ht, hc, compare hh, (hC _ ht).2, (hC (16 * h) (by linarith)).1,
      (hC (32 * h) (by linarith)).2]
  refine ⟨(Ico (2^h) (2^(64*h))).subtype (fun n : ℕ ↦ n.Prime ∧ n % 4 = 1), ?_, hsum.trans_eq ?_⟩
  · intro i hi
    exact mem_Ico.mp (mem_subtype.mp hi)
  · exact (sum_subtype_eq_sum_filter (s := Ico (2^h) (2^(64*h)))
      (p := fun n : ℕ ↦ n.Prime ∧ n % 4 = 1) (fun n : ℕ ↦ (n : ℝ)⁻¹)).symm

end PrimeMass

/-- Iterating the uniform lower bound over disjoint blocks gives arbitrarily large
reciprocal mass in a fixed power range of the starting endpoint. -/
theorem prime_mass (D : ℕ) : ∃ C : ℕ, ∀ᶠ h : ℕ in Filter.atTop, ∃ I : Finset SP,
    (∀ i ∈ I, 2^h ≤ i.p ∧ i.p < 2^(C*h)) ∧ (D : ℝ) ≤ ∑ i ∈ I, (i.p : ℝ)⁻¹ := by
  obtain ⟨H, hH⟩ := eventually_atTop.mp PrimeMass.one_block
  suffices ∀ d h : ℕ, H ≤ h → ∃ I : Finset SP,
      (∀ i ∈ I, 2^h ≤ i.p ∧ i.p < 2^(64^d*h)) ∧ (d : ℝ) / 64 ≤ ∑ i ∈ I, (i.p : ℝ)⁻¹ by
    refine ⟨64^(D*64), eventually_atTop.mpr ⟨H, fun h hh ↦ ?_⟩⟩
    have he : ((D * 64 : ℕ) : ℝ) / 64 = (D : ℝ) := by push_cast; ring
    simpa only [he] using this (D*64) h hh
  intro d
  induction d with
  | zero => exact fun _ _ ↦ ⟨∅, by simp⟩
  | succ d ih =>
    intro h hh
    obtain ⟨I, hI, sI⟩ := hH h hh
    obtain ⟨J, hJ, sJ⟩ := ih (64*h) (by omega)
    have hd : Disjoint I J := disjoint_left.mpr fun i hi hj ↦
      (not_lt_of_ge (hJ i hj).1) (hI i hi).2
    rw [pow_succ, mul_assoc]
    refine ⟨I ∪ J, ?_, ?_⟩
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact ⟨(hI i hi).1, (hI i hi).2.trans_le
          (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity)))⟩
      · exact ⟨(pow_le_pow_right₀ (by norm_num) (show h ≤ 64*h by omega)).trans (hJ i hi).1,
          (hJ i hi).2⟩
    · rw [sum_union hd, Nat.cast_succ]
      linarith only [sI, sJ]

end Moat
