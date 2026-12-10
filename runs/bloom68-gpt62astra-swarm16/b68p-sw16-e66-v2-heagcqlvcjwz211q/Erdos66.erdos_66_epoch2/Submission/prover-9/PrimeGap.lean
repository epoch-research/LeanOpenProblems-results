import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace Erdos66.Primes
open Filter Topology Real Complex LSeries ArithmeticFunction.vonMangoldt
open scoped LSeries.notation

private noncomputable def W {q : ℕ} (a : ZMod q) (x : ℝ) : ℝ :=
  ∑' n : ℕ, residueClass a n / (n : ℝ) ^ x

private lemma W_sum {q : ℕ} (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => residueClass a n / (n : ℝ) ^ x) := by
  exact summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx

private lemma W_regular {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      |W a (1+u) - (q.totient : ℝ)⁻¹ / u| ≤ B := by
  have H {x : ℝ} (hx : 1 < x) :
      W a x = (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
    refine ofReal_injective ?_
    simp only [W, ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
    · rfl
  have hcont : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ a ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨B, hB⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hcont.abs)
  refine ⟨max 0 B, le_max_left .., fun u hu hule => ?_⟩
  rw [H (by linarith), add_sub_cancel_left, add_sub_cancel_right]
  refine le_trans (?_ : _ ≤ B) (le_max_right ..)
  exact hB _ (Set.mem_image_of_mem _ (show 1 + u ∈ Set.Icc (1:ℝ) 2 from ⟨by linarith,by linarith⟩))

/-- A fixed reduced residue class contains a prime with logarithm in each sufficiently
large dilate of `(log (10/9), log 10)`. This logarithmic bounded-gap form of Dirichlet
uses only the known simple pole of the restricted von Mangoldt L-series. -/
theorem eventually_exists_prime_log_interval {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ∀ᶠ R : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧
      Real.log (10/9 : ℝ) * R < Real.log p ∧ Real.log p < Real.log 10 * R := by
  obtain ⟨B,hB,hW⟩ := W_regular a ha
  let C : ℝ := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  let c := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (mod_cast q.totient.pos_of_neZero)
  filter_upwards [eventually_ge_atTop (3:ℝ), eventually_gt_atTop ((C+3*B+1) *100 / c)] with R hR hRlarge
  have hRp : 0 < R := by linarith
  let u := R⁻¹
  have hu : 0 < u := inv_pos.mpr hRp
  have hu3 : 3 * u ≤ 1 := by dsimp [u]; rw [← div_eq_mul_inv, div_le_one hRp]; exact hR
  have h1 := abs_le.mp (hW u hu (by linarith))
  have h2 := abs_le.mp (hW (2*u) (by positivity) (by linarith))
  have h3 := abs_le.mp (hW (3*u) (by positivity) hu3)
  change _ ≤ W a (1+u) - c / u ∧ _ at h1
  change _ ≤ W a (1+2*u) - c / (2*u) ∧ _ at h2
  change _ ≤ W a (1+3*u) - c / (3*u) ∧ _ at h3
  have eq1 : c/u = c*R := by simp [u]
  have eq2 : c/(2*u) = c*R/2 := by rw [← div_div, eq_comm]; dsimp [u]; field_simp
  have eq3 : c/(3*u) = c*R/3 := by dsimp [u]; field_simp
  rw [eq1] at h1
  rw [eq2] at h2
  rw [eq3] at h3
  have H : C < W a (1+2*u) - W a (1+3*u) - 9/100*W a (1+u) := by
    have h := (div_lt_iff₀ hc).mp hRlarge
    nlinarith [h1.2,h2.1,h3.2, mul_pos hc hRp]
  let v (r : ℝ) (n : ℕ) := residueClass a n / (n:ℝ)^(1+r*u)
  have hv (r : ℝ) (hr : 0<r) : Summable (v r) := W_sum a (by linarith [mul_pos hr hu])
  have he : W a (1+2*u) - W a (1+3*u) - 9/100*W a (1+u) =
      ∑' n, (v 2 n - v 3 n - 9/100 * v 1 n) := by
    rw [((hv 2 (by norm_num)).sub (hv 3 (by norm_num))).tsum_sub
      ((hv 1 (by norm_num)).mul_left (9/100)), (hv 2 (by norm_num)).tsum_sub (hv 3 (by norm_num)),
      tsum_mul_left]
    simp [W,v]
  have hnex : ∃ n : ℕ, (if n.Prime then 0 else residueClass a n)/(n : ℝ) <
      v 2 n - v 3 n - 9/100 * v 1 n := by
    by_contra! hn
    refine H.not_ge ?_
    rw [he]
    exact Summable.tsum_le_tsum hn (((hv 2 (by norm_num)).sub (hv 3 (by norm_num))).sub
      ((hv 1 (by norm_num)).mul_left _)) (summable_residueClass_non_primes_div a)
  obtain ⟨p,hp⟩ := hnex
  have hpprime : p.Prime := by
    by_contra hp'
    rw [if_neg hp'] at hp
    have hvn (r : ℝ) : 0 ≤ v r p := div_nonneg (residueClass_nonneg a p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hp0 : p ≠ 0 := by rintro rfl; simp [v] at hp
    have hpR : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have h2le : v 2 p ≤ residueClass a p / (p : ℝ) := by
      apply div_le_div_of_nonneg_left (residueClass_nonneg a p) hpR
      conv_lhs => rw [← Real.rpow_one p]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hp0)) (by linarith)
    linarith [hvn 1,hvn 3]
  have hpa : (p:ZMod q) = a := by
    by_contra h
    simp [v,residueClass,h,Set.indicator] at hp
  rw [if_pos hpprime,zero_div] at hp
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hpprime.pos
  let z : ℝ := (p : ℝ)^u
  have hz : 0 < z := Real.rpow_pos_of_pos hpR _
  have vform (r : ℕ) : v r p = (residueClass a p / p) / z^r := by
    dsimp [v,z]
    rw [Real.rpow_add hpR, Real.rpow_one, mul_comm (r:ℝ) u, Real.rpow_mul hpR.le, Real.rpow_natCast]
    ring
  have h11 : v 1 p = (residueClass a p / p)/z := by simpa using vform 1
  have h22 : v 2 p = (residueClass a p / p)/z^2 := by simpa using vform 2
  have h33 : v 3 p = (residueClass a p / p)/z^3 := by simpa using vform 3
  rw [h11,h22,h33] at hp
  let w : ℝ := residueClass a p / p
  have hw : 0 ≤ w := div_nonneg (residueClass_nonneg a p) (Nat.cast_nonneg _)
  change 0 < w / z^2 - w / z^3 - 9/100*(w/z) at hp
  have hqs : 0 < (z-(10/9:ℝ))*(10-z) := by
    field_simp at hp
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hw hh]
  have hz1 : (10/9:ℝ) < z := by
    rcases (mul_pos_iff.mp hqs) with h|h
    · linarith [h.1]
    · linarith [h.1,h.2]
  have hz2 : z < 10 := by
    rcases (mul_pos_iff.mp hqs) with h|h
    · linarith [h.2]
    · linarith [h.1,h.2]
  have heq : Real.log z = Real.log p / R := by
    dsimp [z,u]
    rw [Real.log_rpow hpR]; ring
  refine ⟨p,hpprime,hpa,?_,?_⟩
  · exact (lt_div_iff₀ hRp).mp (heq ▸ Real.log_lt_log (by norm_num) hz1)
  · exact (div_lt_iff₀ hRp).mp (heq ▸ Real.log_lt_log hz hz2)

end Erdos66.Primes
