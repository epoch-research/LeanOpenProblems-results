import Submission.Proof.Profile4.Profile
import Submission.Proof.Profile4.PrimeMass

/-!
# Gain of the scalar lower sieve model

`modelPred L y` uses the strict Euler product at log cutoff `y`, and the lower
profile at shape `L / y`. The useful coordinate for profile increments is the
*reciprocal* shape: the upper slope bound is absolute and the lower slope
bound up to shape `S` is `Hc false S > 0`. The Euler product need not be
continuous in `y`; the additive `1` in the perturbation estimate allows for
its Mertens error at both endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace Profile4
open Real

/-- Lower-state prediction at log level `L` and log prime cutoff `y`. -/
def modelPred (L y : ℝ) : ℝ := V y * G false (L / y)

/-- Global Lipschitz bound in reciprocal shape, including intervals crossing
`2` (the lower profile is constant to the left of that endpoint). -/
theorem G_false_recip_lipschitz {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |G false t - G false s| ≤ 8 * |t⁻¹ - s⁻¹| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm t⁻¹]
    exact this ht hs (le_of_not_ge hst)
  have hm := max_le_max_right (2 : ℝ) hst
  have hs' : 0 < max s 2 := hs.trans_le (le_max_left ..)
  have h := (G_increment_bounds false (le_max_right s 2) hm).2
  simp only [← lo_false, G_at_max_lo] at h
  have hclip : (max s 2)⁻¹ - (max t 2)⁻¹ ≤ s⁻¹ - t⁻¹ := by
    rcases le_total 2 t with h2 | h2
    · rw [max_eq_left h2]; exact sub_le_sub_right (inv_anti₀ hs (le_max_left ..)) _
    · rw [max_eq_right h2, max_eq_right (hst.trans h2), sub_self]
      exact sub_nonneg.mpr (inv_anti₀ hs hst)
  rw [abs_sub_comm t⁻¹, abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ hs hst))]
  exact h.trans ((mul_le_mul_of_nonneg_right (Hc_le_eight ..)
    (sub_nonneg.mpr (inv_anti₀ hs' hm))).trans (mul_le_mul_of_nonneg_left hclip (by norm_num)))

private lemma abs_G_false_le_one (s : ℝ) : |G false s| ≤ 1 := by
  rw [abs_of_nonneg (G_bounds false s).1]
  exact (G_false_lt_one s).le

/-- A convenient common denominator when all coordinates are at least `R`. -/
private lemma div_mul_le_on_scale {a x y R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hx : R ≤ x) (hy : R ≤ y) : a / (x*y) ≤ a / R^2 := by
  apply div_le_div_of_nonneg_left ha (sq_pos_of_pos hR)
  rw [sq]; exact mul_le_mul hx hy hR.le (hR.trans_le hx).le

/-- Two-coordinate variation of the smooth part of the prediction, without
its constant Mertens coefficient. No upper bound on any coordinate is needed. -/
private lemma smooth_model_variation {R L L' y y' : ℝ} (hR : 0 < R)
    (hL : R ≤ L) (hL' : R ≤ L') (hy : R ≤ y) (hy' : R ≤ y') :
    |G false (L'/y') / y' - G false (L/y) / y| ≤
      (8*|L'-L| + 9*|y'-y|) / R^2 := by
  have hl := hR.trans_le hL
  have hl' := hR.trans_le hL'
  have hu := hR.trans_le hy
  have hu' := hR.trans_le hy'
  let g := G false (L/y)
  let g' := G false (L'/y')
  have hrec : |(y'/L' - y/L) / y| ≤ (|L'-L| + |y'-y|) / R^2 := by
    rw [show (y'/L' - y/L) / y = (L-L') / (L*L') + (y'-y) / (L'*y) by field_simp; ring]
    apply (abs_add_le ..).trans
    rw [abs_div, abs_div, abs_of_pos (mul_pos hl hl'), abs_of_pos (mul_pos hl' hu),
      abs_sub_comm L, add_div]
    exact add_le_add (div_mul_le_on_scale (abs_nonneg _) hR hL hL')
      (div_mul_le_on_scale (abs_nonneg _) hR hL' hy)
  have hg : |g' - g| / y ≤ 8 * ((|L'-L| + |y'-y|) / R^2) := calc
    _ ≤ (8 * |y'/L' - y/L|) / y := div_le_div_of_nonneg_right
      (by simpa only [g, g', inv_div] using G_false_recip_lipschitz (div_pos hl hu) (div_pos hl' hu')) hu.le
    _ = 8 * |(y'/L' - y/L) / y| := by rw [abs_div, abs_of_pos hu]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by norm_num)
  calc |g'/y' - g/y| = |g' * ((y-y')/(y*y')) + (g'-g)/y| := by congr 1; field_simp; ring
    _ ≤ |g' * ((y-y')/(y*y'))| + |(g'-g)/y| := abs_add_le ..
    _ ≤ |y'-y|/R^2 + 8 * ((|L'-L| + |y'-y|)/R^2) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos (mul_pos hu hu'), abs_of_pos hu, abs_sub_comm y]
      refine add_le_add ?_ hg
      exact (mul_le_of_le_one_left (by positivity) (abs_G_false_le_one _)).trans
        (div_mul_le_on_scale (abs_nonneg _) hR hy hy')
    _ = _ := by ring

/-- **Two-sided perturbation on a common scale.** The scale need only be a
lower bound on all four (logarithmic) coordinates. This form allows arbitrary
comparability factors and neither shape has to stay above the junction. -/
theorem modelPred_perturbation_of_scale : ∃ K ≥ (0 : ℝ), ∀ {R L L' y y' : ℝ},
    log 2 ≤ R → R ≤ L → R ≤ L' → R ≤ y → R ≤ y' →
    |modelPred L' y' - modelPred L y| ≤ K * (1 + |L'-L| + |y'-y|) / R^2 := by
  obtain ⟨a, ha, E, hE, hV⟩ := mertens_euler_product
  refine ⟨2*E + 9*a, by positivity, fun {R L L' y y'} hR hL hL' hy hy' ↦ ?_⟩
  have hr := (log_pos one_lt_two).trans_le hR
  let p (l u : ℝ) := a * (G false (l/u) / u)
  have herr (l : ℝ) {u : ℝ} (hu : R ≤ u) : |modelPred l u - p l u| ≤ E/R^2 := by
    rw [show modelPred l u - p l u = (V u - a/u) * G false (l/u) by unfold modelPred p; ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_G_false_le_one _)).trans
      ((hV u (hR.trans hu)).trans (div_le_div_of_nonneg_left hE (sq_pos_of_pos hr)
        (pow_le_pow_left₀ hr.le hu 2)))
  have hd : |p L' y' - p L y| ≤ a * ((8*|L'-L| + 9*|y'-y|)/R^2) := by
    dsimp only [p]; rw [← mul_sub, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (smooth_model_variation hr hL hL' hy hy') ha.le
  calc _ ≤ |modelPred L' y' - p L' y'| + (|p L' y' - p L y| + |p L y - modelPred L y|) :=
             (abs_sub_le ..).trans (add_le_add_right (abs_sub_le ..) _)
       _ ≤ E/R^2 + (a * ((8*|L'-L| + 9*|y'-y|)/R^2) + E/R^2) :=
             add_le_add (herr L' hy') (add_le_add hd (by rw [abs_sub_comm]; exact herr L hy))
       _ = (2*E + 8*a*|L'-L| + 9*a*|y'-y|)/R^2 := by ring
       _ ≤ _ := by
             apply div_le_div_of_nonneg_right _ (sq_nonneg _)
             nlinarith only [ha.le, mul_nonneg ha.le (abs_nonneg (L'-L)),
               mul_nonneg hE (abs_nonneg (L'-L)), mul_nonneg hE (abs_nonneg (y'-y))]

/-- Perturbation in the base level's units. It suffices that `L' ≥ L/2` and
both shapes are bounded above by `S`. In particular the same constant works
for bounded level and cutoff shifts of either sign, even across shape `2`. -/
theorem modelPred_perturbation (S : ℝ) (hS : 4 ≤ S) : ∃ C ≥ (0 : ℝ),
    ∀ {L L' y y' : ℝ}, 2*S*log 2 ≤ L → L/2 ≤ L' → 0 < y → 0 < y' →
    L/y ≤ S → L'/y' ≤ S →
    |modelPred L' y' - modelPred L y| ≤ C * (1 + |L'-L| + |y'-y|) / L^2 := by
  obtain ⟨K, hK, h⟩ := modelPred_perturbation_of_scale
  refine ⟨K*(2*S)^2, by positivity, fun {L L' y y'} hL hLL' hy hy' hs hs' ↦ ?_⟩
  have hS0 : 0 < S := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  let R := L/(2*S)
  have hr : log 2 ≤ R := (le_div_iff₀ (by positivity : 0 < 2*S)).2 (by linarith only [hL])
  have hr' : R ≤ L/2 := by
    exact div_le_div_of_nonneg_left hL0.le (by norm_num) (by linarith only [hS])
  have hu : R ≤ y := by
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).2
    linarith only [(div_le_iff₀ hy).mp hs, mul_nonneg hS0.le hy.le]
  have hu' : R ≤ y' := by
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).2
    linarith only [(div_le_iff₀ hy').mp hs', hLL']
  calc _ ≤ K * (1 + |L'-L| + |y'-y|)/R^2 := h hr (hr'.trans (by linarith)) (hr'.trans hLL') hu hu'
       _ = _ := by dsimp only [R]; field_simp

/-- Exact lower slope at fixed cutoff. In particular no Mertens or additive
error is incurred in the profile increment, even when the starting shape is `2`. -/
theorem modelPred_level_gain {S L L' y : ℝ} (hy : 0 < y) (hLL' : L ≤ L')
    (hs : 2 ≤ L/y) (ht : L'/y ≤ S) :
    (V y * y) * Hc false S * (L'-L) / (L*L') ≤ modelPred L' y - modelPred L y := by
  have hL : 0 < L := (mul_pos zero_lt_two hy).trans_le ((le_div_iff₀ hy).mp hs)
  have hL' := hL.trans_le hLL'
  have hst := div_le_div_of_nonneg_right hLL' hy.le
  have h := (G_increment_bounds false hs hst).1
  rw [abs_of_nonneg (sub_nonneg.mpr (G_false_monotone hst))] at h
  have hrec := sub_nonneg.mpr (inv_anti₀ (div_pos hL hy) hst)
  calc _ = V y * (Hc false S * ((L/y)⁻¹ - (L'/y)⁻¹)) := by
             rw [inv_div, inv_div]; field_simp
       _ ≤ V y * (G false (L'/y) - G false (L/y)) := mul_le_mul_of_nonneg_left
             ((mul_le_mul_of_nonneg_right (Hc_antitone false ht) hrec).trans h) (V_pos y).le
       _ = _ := by unfold modelPred; ring

/-- **Lossless fixed-cutoff gain, uniform in large level.** `a` is the positive
coefficient in the strict-product Mertens theorem, and `U` is an absolute
lower threshold on cutoff logarithms. Thus `a * Hc false S / S` is a positive
gain coefficient for every fixed finite `S ≥ 4`; no value of `a/c` is required. -/
theorem modelPred_gain_fixed : ∃ a > (0 : ℝ), ∃ U > (0 : ℝ), ∀ {S L L' y : ℝ},
    4 ≤ S → S*U ≤ L → L ≤ L' → 0 < y → 2 ≤ L/y → L'/y ≤ S →
    (a * Hc false S / S) * (L'-L) / L^2 ≤ modelPred L' y - modelPred L y := by
  obtain ⟨a, ha, E, _, hV⟩ := mertens_euler_product
  let U := max (log 2) (2*E/a)
  have hU : 0 < U := (log_pos one_lt_two).trans_le (le_max_left ..)
  refine ⟨a, ha, U, hU, fun {S L L' y} hS hL hLL' hy hs ht ↦ ?_⟩
  have hS0 : 0 < S := by linarith
  have hL0 := (mul_pos hS0 hU).trans_le hL
  have hL' := hL0.trans_le hLL'
  have hLy := (le_div_iff₀ hy).mp hs
  have hL'y := (div_le_iff₀ hy).mp ht
  have hUy : U ≤ y := le_of_mul_le_mul_left (hL.trans (hLL'.trans hL'y)) hS0
  have herr := hV y ((le_max_left ..).trans hUy)
  have hmass : |V y * y - a| ≤ E/y := calc
    _ = |(V y - a/y) * y| := by rw [sub_mul, div_mul_cancel₀ _ hy.ne']
    _ ≤ E/y^2 * y := by rw [abs_mul, abs_of_pos hy]; exact mul_le_mul_of_nonneg_right herr hy.le
    _ = _ := by field_simp
  have he : E/y ≤ a/2 := (div_le_iff₀ hy).2 (by
    linarith only [(div_le_iff₀ ha).mp ((le_max_right ..).trans hUy)])
  have hv : a/2 ≤ V y * y := by linarith only [(abs_le.mp (hmass.trans he)).1]
  have hden : L*L' ≤ S*L^2/2 := by
    have hll : L' ≤ S*L/2 := by linarith only [hL'y, mul_le_mul_of_nonneg_left hLy hS0.le]
    linarith only [mul_le_mul_of_nonneg_left hll hL0.le]
  have hH := Hc_pos false S
  have hdiff := sub_nonneg.mpr hLL'
  calc _ = ((a/2) * Hc false S * (L'-L)) / (S*L^2/2) := by field_simp
       _ ≤ ((a/2) * Hc false S * (L'-L)) / (L*L') :=
             div_le_div_of_nonneg_left (by positivity) (mul_pos hL0 hL') hden
       _ ≤ ((V y*y) * Hc false S * (L'-L)) / (L*L') := by gcongr
       _ ≤ _ := modelPred_level_gain hy hLL' hs ht

/-- **Scalar lower-model gain with a shifted cutoff.** Only the *unshifted*
shapes need to be in `[2,S]`. The constants and the level threshold are
independent of `B0`; `0 ≤ B0` follows from the cutoff inequalities. For the
lossless bound when `y1 = y0`, use `modelPred_gain_fixed`. -/
theorem modelPred_gain (S : ℝ) (hS : 4 ≤ S) :
    ∃ cS > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ {B0 L L' y0 y1 : ℝ},
    L0 ≤ L → L ≤ L' → 0 < y0 → y0 ≤ y1 → y1 ≤ y0+B0 → 2 ≤ L/y0 → L'/y0 ≤ S →
    (cS*(L'-L) - C*(B0+1)) / L^2 ≤ modelPred L' y1 - modelPred L y0 := by
  obtain ⟨a, ha, U, hU, hf⟩ := modelPred_gain_fixed
  obtain ⟨C, hC, hp⟩ := modelPred_perturbation S hS
  have hS0 : 0 < S := by linarith
  have hH := Hc_pos false S
  let L0 := max (S*U) (2*S*log 2)
  have hL0 : 0 < L0 := (mul_pos hS0 hU).trans_le (le_max_left ..)
  refine ⟨a * Hc false S / S, by positivity, C, hC, L0, hL0,
    fun {B0 L L' y0 y1} hL hLL' hy0 h01 hB hs ht ↦ ?_⟩
  have hl := hL0.trans_le hL
  have hl' := hl.trans_le hLL'
  have hbase := hf hS ((le_max_left ..).trans hL) hLL' hy0 hs ht
  have ht' : L'/y1 ≤ S := (div_le_div_of_nonneg_left hl'.le hy0 h01).trans ht
  have hcut := hp (((le_max_right ..).trans hL).trans hLL') (show L'/2 ≤ L' by linarith)
    hy0 (hy0.trans_le h01) ht ht'
  rw [sub_self, abs_zero, add_zero, abs_of_nonneg (sub_nonneg.mpr h01)] at hcut
  have hB0 : 0 ≤ B0 := by linarith
  have hmove : |modelPred L' y1 - modelPred L' y0| ≤ C*(B0+1)/L^2 := calc
    _ ≤ C*(1+(y1-y0))/L'^2 := hcut
    _ ≤ C*(B0+1)/L'^2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hB]) hC) (sq_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hl)
      (pow_le_pow_left₀ hl.le hLL' 2)
  rw [sub_div]
  linarith only [hbase, (abs_le.mp hmove).1]

/-- A natural strict cutoff `⌈exp y⌉₊` rounds its logarithm upwards by at
most `exp (-y)` (hence at most one if `y ≥ 0`). -/
theorem log_natCeil_exp_bounds (y : ℝ) : y ≤ log (⌈exp y⌉₊ : ℝ) ∧
    log (⌈exp y⌉₊ : ℝ) ≤ y + exp (-y) := by
  have hq := (exp_pos y).trans_le (Nat.le_ceil (exp y))
  refine ⟨(le_log_iff_exp_le hq).2 (Nat.le_ceil _), (log_le_iff_le_exp hq).2 ?_⟩
  calc (⌈exp y⌉₊ : ℝ) ≤ exp y + 1 := (Nat.ceil_lt_add_one (exp_pos y).le).le
       _ = exp y * (exp (-y) + 1) := by rw [exp_neg]; field_simp; ring
       _ ≤ exp y * exp (exp (-y)) := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos y).le
       _ = _ := (exp_add ..).symm

/-- Rounding the cutoff changes the shape coordinate but not the strict prime product. -/
theorem V_log_natCeil_exp (y : ℝ) : V (log (⌈exp y⌉₊ : ℝ)) = V y := by
  simp [V, exp_log ((exp_pos y).trans_le (Nat.le_ceil _))]

/-- Integer-cutoff version for an ordinary lower-state model. The shape tests
use the *unrounded* log cutoff `y0`, including the shape-`2` endpoint.
Rounding even both cutoffs costs at most another constant in the numerator. -/
theorem modelPred_gain_natCeil (S : ℝ) (hS : 4 ≤ S) :
    ∃ cS > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ L0 > (0 : ℝ), ∀ {B0 L L' y0 y1 : ℝ},
    L0 ≤ L → L ≤ L' → 0 < y0 → y0 ≤ y1 → y1 ≤ y0+B0 → 2 ≤ L/y0 → L'/y0 ≤ S →
    (cS*(L'-L) - C*(B0+1)) / L^2 ≤
      modelPred L' (log (⌈exp y1⌉₊ : ℝ)) - modelPred L (log (⌈exp y0⌉₊ : ℝ)) := by
  obtain ⟨k, hk, C, hC, L0, hL0, h⟩ := modelPred_gain S hS
  refine ⟨k, hk, 2*C, by positivity, L0, hL0, fun {B0 L L' y0 y1} hL hLL' hy h01 hB hs ht ↦ ?_⟩
  have h0 := (log_natCeil_exp_bounds y0).1
  obtain ⟨h1, h1'⟩ := log_natCeil_exp_bounds y1
  have he : exp (-y1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hB0 : 0 ≤ B0 := by linarith
  have hb : modelPred L (log (⌈exp y0⌉₊ : ℝ)) ≤ modelPred L y0 := by
    unfold modelPred
    rw [V_log_natCeil_exp]
    exact mul_le_mul_of_nonneg_left (G_false_monotone
      (div_le_div_of_nonneg_left (hL0.trans_le hL).le hy h0)) (V_pos _).le
  calc _ ≤ (k*(L'-L) - C*((B0+1)+1))/L^2 := by
             apply div_le_div_of_nonneg_right _ (sq_nonneg _)
             linarith only [mul_nonneg hC hB0]
       _ ≤ modelPred L' (log (⌈exp y1⌉₊ : ℝ)) - modelPred L y0 :=
             h hL hLL' hy (h01.trans h1) (by linarith only [h1', he, hB]) hs ht
       _ ≤ _ := sub_le_sub_left hb _

end Profile4
