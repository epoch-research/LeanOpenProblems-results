import Submission.GMSpatialData

/-! # Finite Fejér approximation of angular correlations -/

noncomputable section
namespace E773.GM
open Finset

variable {J d : ℕ} {K L : ℝ} {f g : ℂ → ℂ}

private lemma fjSq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma fjStar {u : ℂ} (hu : ‖u‖ = 1) : star u = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← fjSq, hu, one_pow, Complex.ofReal_one]

private lemma fjPow {u : ℂ} (hu : ‖u‖ = 1) (a b : ℕ) :
    u ^ freq (a,b) = u^b * star (u^a) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [freq, zpow_sub₀ hu0, zpow_natCast, zpow_natCast, div_eq_mul_inv,
    fjStar (show ‖u^a‖ = 1 by rw [norm_pow, hu, one_pow])]

/-- There is no aliasing between two indices in a single period. -/
private lemma fjOrtho {a b : ℕ} (ha : a ∈ range J) (hb : b ∈ range J) :
    ∑ k ∈ range J, root J k ^ freq (a,b) = if b = a then (J:ℂ) else 0 := by
  by_cases he : b = a
  · simp [he, freq]
  rw [if_neg he]
  rw [mem_range] at ha hb
  have hJ : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let t := (((b:ℤ)-a : ℤ) : ℝ) / J
  have ht (k : ℕ) : root J k ^ freq (a,b) = e t ^ k := by
    rw [root, ← e_int_mul, ← e_nat_mul]
    congr 1
    unfold t freq
    ring
  have hne : e t ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := (e_eq_one_iff t).mp h
    have hlt : |(z:ℝ)| < 1 := by
      rw [← hz, abs_div, abs_of_pos hJ, div_lt_one hJ]
      exact_mod_cast (show |(b:ℤ)-a| < (J:ℤ) by rw [abs_lt]; omega)
    have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    have hh := (div_eq_iff hJ.ne').mp hz
    rw [hz0, Int.cast_zero, zero_mul] at hh
    have hba : (b:ℤ) - a = 0 := by exact_mod_cast hh
    exact he (by exact_mod_cast sub_eq_zero.mp hba)
  have hpow : e t ^ J = 1 := by
    rw [← e_nat_mul, mul_div_cancel₀ _ hJ.ne', e_intCast]
  simp_rw [ht]
  exact (mul_eq_zero.mp ((geom_sum_mul (e t) J).trans (sub_eq_zero.mpr hpow))).resolve_right
    (sub_ne_zero.mpr hne)

private lemma fjParseval (J : ℕ) (v : ℕ → ℂ) :
    ∑ b ∈ range J, ‖∑ k ∈ range J, v k * root J k ^ b‖^2 =
      (J:ℝ) * ∑ k ∈ range J, ‖v k‖^2 := by
  have swap (k b : ℕ) : root J k ^ b = root J b ^ k := by
    rw [root, root, ← e_nat_mul, ← e_nat_mul]; congr 1; ring
  have pair (b k l : ℕ) : v k * root J k ^ b * star (v l * root J l ^ b) =
      v k * star (v l) * root J b ^ freq (l,k) := by
    rw [star_mul, swap k b, swap l b, fjPow (norm_root J b)]
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, fjSq, Complex.ofReal_mul, Complex.ofReal_natCast,
    star_sum, sum_mul_sum, pair]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm, sum_eq_single_of_mem k hk]
  · rw [← mul_sum, fjOrtho hk hk, if_pos rfl, mul_comm]
  · intro l hl hne
    rw [← mul_sum, fjOrtho hl hk, if_neg (Ne.symm hne), mul_zero]

private def fjCoeff (J : ℕ) (f : ℂ → ℂ) (j : ℤ) : ℂ :=
  circ J fun u => f u * u^j

private def fjPair (J d : ℕ) (f g : ℂ → ℂ) (p : ℕ × ℕ) : ℂ :=
  fjCoeff J f (freq p) * star (fjCoeff J g (freq p)) / d

/-- For each fixed first index, modulate the samples and complete the second
index to a full period before using Parseval. -/
private lemma fjRow (hdJ : d < J) (hf : CircleLip K L f) (a : ℕ) :
    ∑ b ∈ range d, ‖fjCoeff J f (freq (a,b))‖^2 ≤ K^2 := by
  have hJ : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let v (k : ℕ) := f (root J k) * star (root J k ^ a)
  have coeff (b : ℕ) : fjCoeff J f (freq (a,b)) =
      (J:ℂ)⁻¹ * ∑ k ∈ range J, v k * root J k ^ b := by
    unfold fjCoeff circ
    refine congrArg (_ * ·) (sum_congr rfl fun k _ => ?_)
    dsimp only [v]
    rw [fjPow (norm_root J k)]
    ring
  calc
    _ ≤ ∑ b ∈ range J, ‖fjCoeff J f (freq (a,b))‖^2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono hdJ.le) fun _ _ _ => sq_nonneg _
    _ = ((J:ℝ)⁻¹)^2 * (J * ∑ k ∈ range J, ‖v k‖^2) := by
      simp only [coeff, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum,
        fjParseval]
    _ ≤ ((J:ℝ)⁻¹)^2 * (J * ∑ _ ∈ range J, K^2) := by
      gcongr
      dsimp only [v]
      rw [norm_mul, norm_star, norm_pow, norm_root, one_pow, mul_one]
      exact hf.1 _ (norm_root J _)
    _ = K^2 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp

private lemma fjBessel (hdJ : d < J) (hf : CircleLip K L f) :
    ∑ p ∈ powers d, ‖fjCoeff J f (freq p)‖^2 ≤ (d:ℝ) * K^2 := by
  rw [powers, sum_product]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range d) (fun a _ => fjRow hdJ hf a))

private lemma fjBound (hd : 0 < d) (hdJ : d < J) (hf : CircleLip K L f) (hg : CircleLip K L g) :
    ∑ p ∈ powers d, ‖fjPair J d f g p‖ ≤ K^2 := by
  simp only [fjPair, norm_div, norm_mul, norm_star, Complex.norm_natCast, ← sum_div]
  rw [div_le_iff₀ (by positivity), mul_comm (K^2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq ((d:ℝ) * K^2)]
  exact (sum_mul_sq_le_sq_mul_sq (powers d) (fun p => ‖fjCoeff J f (freq p)‖)
    (fun p => ‖fjCoeff J g (freq p)‖)).trans
    (mul_le_mul (fjBessel hdJ hf) (fjBessel hdJ hg) (sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity))

private lemma fjDiag (F : ℕ × ℕ → ℂ) (A : ℂ)
    (he : ∀ a ∈ range d, F (a,a) = A)
    (hn : ∀ a ∈ range d, ∀ b ∈ range d, b ≠ a → F (a,b) = 0) :
    ∑ p ∈ powers d, F p = (d:ℂ) * A := by
  rw [powers, sum_product]
  calc
    _ = ∑ _ ∈ range d, A := sum_congr rfl fun a ha =>
      (sum_eq_single_of_mem a ha (hn a ha)).trans (he a ha)
    _ = _ := by simp

private lemma fjMean (J : ℕ) (hd : 0 < d) (f g : ℂ → ℂ) :
    (∑ p ∈ powers d, if freq p = 0 then fjPair J d f g p else 0) =
      circ J f * star (circ J g) := by
  refine (fjDiag _ (circ J f * star (circ J g) / d) ?_ ?_).trans
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'))
  · intro a _
    simp [fjPair, fjCoeff, freq]
  · intro a _ b _ hne
    simp [freq, sub_eq_zero, hne]

/-- Use the squared absolute value of the geometric sum as the unnormalized
Fejér kernel. -/
private def fjD (d : ℕ) (u : ℂ) : ℝ := ‖∑ a ∈ range d, u^a‖

private lemma fjKernel (d : ℕ) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ((fjD d (v/w)^2 : ℝ) : ℂ) =
      ∑ p ∈ powers d, v^(freq p) * star (w^(freq p)) := by
  have h : ‖v/w‖ = 1 := by rw [norm_div, hv, hw, div_one]
  rw [fjD, fjSq, mul_comm, star_sum, sum_mul_sum, powers, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_comm, ← fjPow h a b, div_zpow, div_eq_mul_inv,
    fjStar (show ‖w^freq (a,b)‖ = 1 by rw [norm_zpow, hw, one_zpow])]

private lemma fjMass (hdJ : d < J) {w : ℂ} (hw : ‖w‖ = 1) :
    ∑ k ∈ range J, fjD d (root J k / w)^2 = (J:ℝ) * d := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    fjKernel d (norm_root J _) hw]
  rw [sum_comm, mul_comm (J:ℂ)]
  refine fjDiag _ _ ?_ ?_
  · intro a _
    simp [freq]
  · intro a ha b hb hne
    rw [← sum_mul, fjOrtho (range_mono hdJ.le ha) (range_mono hdJ.le hb),
      if_neg hne, zero_mul]

private lemma fjDistance (d : ℕ) {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖w-v‖ * fjD d (v/w) ≤ 2 := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have he : ‖w-v‖ = ‖v/w-1‖ := by
    rw [← div_self hw0, ← sub_div, norm_div, hw, div_one, norm_sub_rev]
  rw [he, fjD, ← norm_mul, mul_geom_sum]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_div, hv, hw, div_one, one_pow, norm_one, one_add_one_eq_two]

private def fjSmooth (J d : ℕ) (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  (∑ k ∈ range J, g (root J k) * ((fjD d (root J k / w)^2 : ℝ) : ℂ)) / ((J:ℂ)*d)

/-- At an arbitrary unit point, one factor of the geometric sum absorbs the
Lipschitz distance, and the other is controlled by Cauchy–Schwarz. -/
private lemma fjApprox (hd : 0 < d) (hdJ : d < J) (hL : 0 ≤ L) (hg : CircleLip K L g)
    {w : ℂ} (hw : ‖w‖ = 1) : ‖g w - fjSmooth J d g w‖ ≤ 2*L / Real.sqrt d := by
  have hJ : (0:ℝ) < J := by exact_mod_cast hd.trans hdJ
  let D (k : ℕ) := fjD d (root J k / w)
  have hsum : ∑ k ∈ range J, D k ≤ (J:ℝ) * Real.sqrt d := by
    apply le_of_sq_le_sq _ (by positivity)
    refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
    unfold D
    rw [card_range, fjMass hdJ hw, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq, mul_assoc]
  have hmass : ∑ k ∈ range J, ((D k ^ 2 : ℝ) : ℂ) = (J:ℂ)*d := by
    unfold D
    rw [← Complex.ofReal_sum, fjMass hdJ hw, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  have hdiff : g w - fjSmooth J d g w =
      (∑ k ∈ range J, (g w - g (root J k)) * ((D k ^ 2 : ℝ) : ℂ)) / ((J:ℂ)*d) := by
    simp only [fjSmooth, sub_mul, sum_sub_distrib]
    rw [← mul_sum, hmass, sub_div, mul_div_cancel_right₀ _
      (mul_ne_zero (Nat.cast_ne_zero.mpr (hd.trans hdJ).ne') (Nat.cast_ne_zero.mpr hd.ne'))]
  rw [hdiff, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  calc
    _ ≤ (∑ k ∈ range J, 2 * L * D k) / ((J:ℝ)*d) := by
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]
      have hk : ‖w - root J k‖ * D k ≤ 2 := fjDistance d (norm_root J k) hw
      have hD : 0 ≤ D k := norm_nonneg _
      calc
        _ ≤ L * ‖w - root J k‖ * D k ^ 2 :=
          mul_le_mul_of_nonneg_right (hg.2 _ _ hw (norm_root J k)) (sq_nonneg _)
        _ = ‖w - root J k‖ * D k * L * D k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hL) hD
    _ ≤ 2 * L * (J * Real.sqrt d) / ((J:ℝ)*d) := by rw [← mul_sum]; gcongr
    _ = _ := by
      rw [mul_left_comm, mul_div_mul_left _ _ hJ.ne', mul_div_assoc, Real.sqrt_div_self,
        div_eq_mul_inv]

private lemma fjExpand (J d : ℕ) (g : ℂ → ℂ) {w : ℂ} (hw : ‖w‖ = 1) :
    fjSmooth J d g w =
      (∑ p ∈ powers d, fjCoeff J g (freq p) * star (w ^ freq p)) / d := by
  rw [fjSmooth, div_mul_eq_div_div, div_eq_inv_mul _ (J:ℂ)]
  congr 1
  simp only [fjKernel d (norm_root J _) hw, mul_sum]
  rw [sum_comm]
  simp only [fjCoeff, circ, mul_sum, sum_mul, mul_assoc]

/-- The same frequency occurs in the two discrete Fourier coefficients. -/
private lemma fjCorr (J d : ℕ) (f g : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    circCorr J f (fjSmooth J d g) z =
      ∑ p ∈ powers d, fjPair J d f g p * z ^ freq p := by
  have hz' (k : ℕ) : ‖z * root J k‖ = 1 := by rw [norm_mul, hz, norm_root, one_mul]
  simp only [circCorr, circ, fjExpand J d g (hz' _), star_div₀, star_natCast, star_sum,
    star_mul, star_star, mul_zpow, sum_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [fjPair, fjCoeff, circ, mul_sum, sum_mul, sum_div]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- A finite Fejér polynomial for the rotation correlation, with exact constant
term and a bound on the total absolute mass of the coefficients. -/
theorem fejer : Fejer := by
  intro J d hd hdJ K L hK hL f g hf hg
  refine ⟨fjPair J d f g, fjBound hd hdJ hf hg, fjMean J hd f g, ?_⟩
  intro z hz
  have hJ : (0:ℝ) < J := by exact_mod_cast hd.trans hdJ
  rw [← fjCorr J d f g hz, circCorr, circCorr, circ, circ, ← mul_sub, ← sum_sub_distrib,
    norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hJ]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range J, K * (2*L / Real.sqrt d) := by
      refine sum_le_sum fun k _ => ?_
      simp only [← mul_sub, ← star_sub, norm_mul, norm_star]
      exact mul_le_mul (hf.1 _ (norm_root J k))
        (fjApprox hd hdJ hL hg (by rw [norm_mul, hz, norm_root, one_mul])) (norm_nonneg _) hK
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end E773.GM
