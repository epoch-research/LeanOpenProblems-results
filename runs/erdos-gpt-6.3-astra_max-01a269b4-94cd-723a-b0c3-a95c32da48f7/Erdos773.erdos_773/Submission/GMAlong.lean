import Submission.GMSpatialData

/-! # Angular sampling of circular correlations in a fixed residue class -/
noncomputable section
namespace E773.GM
open Filter Finset

private theorem emb_ne_zero {r : ℕ} (hr : 0 < r) {p : ZZ} (hp : p ∈ shell r) :
    emb p ≠ 0 := by
  intro h
  have hx : p.1 = 0 := by simpa [emb] using congrArg Complex.re h
  have hy : p.2 = 0 := by simpa [emb] using congrArg Complex.im h
  exact hr.not_ge (by simpa [hx, hy] using (mem_shell.mp hp).1)

theorem norm_polar {r : ℕ} (hr : 0 < r) {p : ZZ} (hp : p ∈ shell r) : ‖polar p‖ = 1 := by
  rw [polar, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr (emb_ne_zero hr hp))]

/-- Dividing by the conjugate doubles the angle. -/
private theorem polar_zpow {r : ℕ} (hr : 0 < r) {p : ZZ} (hp : p ∈ shell r) (j : ℤ) :
    polar p ^ j = Vdc.mode (2*j) (emb p) := by
  let z := emb p
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (emb_ne_zero hr hp))
  have he := Complex.norm_mul_exp_arg_mul_I z
  have he' : (‖z‖ : ℂ) * Complex.exp (-(z.arg * Complex.I)) = star z := by
    simpa only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      mul_neg] using congrArg star he
  have h : polar p = Complex.exp (z.arg * Complex.I - -(z.arg * Complex.I)) := by
    rw [Complex.exp_sub, ← mul_div_mul_left _ _ hn, he, he']
    rfl
  rw [h, ← Complex.exp_int_mul, Vdc.mode]
  change _ = Complex.exp (Complex.I * ((2 * j : ℤ):ℂ) * z.arg)
  push_cast
  congr 1
  ring

/-- Absolute mass stays moderate even when the weights change sign. -/
theorem mild_mass [Scale] {W : Weights} (hw : BddW W) (hn : Normalization) :
    Mild (val fun i => ∑ p ∈ shell (R i), ‖(W i p : ℂ) * (atom p : ℂ)‖) := by
  obtain ⟨k, hk, he⟩ := hw
  apply (hk.abs.mul (mild_const 100)).mono (val_nonneg fun _ => sum_nonneg fun _ _ => norm_nonneg _)
  to_ev
  filter_upwards [he, R_pos] with i hi hr
  calc
    _ ≤ ∑ p ∈ shell (R i), |k i| * atom p := by
      refine sum_le_sum fun p hp => ?_
      have ha : 0 ≤ atom p := by unfold atom; positivity
      rw [norm_mul, Complex.norm_of_nonneg ha, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hi p hp).trans (le_abs_self _)) ha
    _ = |k i| * baseMass (R i) := by rw [baseMass, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hn _ hr).2 (abs_nonneg _)

/-- Both signs of the doubled frequency fit in the angular sampling range. -/
private theorem freq_bound {r : ℕ} (hr : 2 ≤ r) {a : ℕ × ℕ} (ha : a ∈ powers (r^30000)) :
    |((2 * freq a : ℤ) : ℝ)| ≤ (r:ℝ)^50000 := by
  have hx : (a.1:ℝ) ≤ (r:ℝ)^30000 := by exact_mod_cast (mem_range.mp (mem_product.mp ha).1).le
  have hy : (a.2:ℝ) ≤ (r:ℝ)^30000 := by exact_mod_cast (mem_range.mp (mem_product.mp ha).2).le
  have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hh : |(a.2:ℝ) - a.1| ≤ (r:ℝ)^30000 := abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans hy, (sub_le_self _ (Nat.cast_nonneg _)).trans hx⟩
  simp only [freq, Int.cast_mul, Int.cast_two, Int.cast_sub, Int.cast_natCast, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ (r:ℝ)^30000 * r := by rw [mul_comm]; exact mul_le_mul hh h2 (by norm_num) (by positivity)
    _ = (r:ℝ)^(30000+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (le_trans (by norm_num) h2) (by decide)

private theorem fejer_error {r : ℕ} (hr : 0 < r) (K : ℝ) :
    2*K*(K*(r:ℝ)^14000) / Real.sqrt ((r^30000:ℕ):ℝ) ≤ 2*K^2 / r := by
  have h : (r:ℝ)^14000 * r ≤ Real.sqrt ((r^30000:ℕ):ℝ) := by
    rw [Nat.cast_pow, ← pow_succ, show 30000 = 15000*2 by decide, pow_mul,
      Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) _)]
    exact pow_le_pow_right₀ (by exact_mod_cast hr : (1:ℝ) ≤ r) (by decide)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 2*K^2*((r:ℝ)^14000*r) := by simp only [sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private def poly (r : ℕ) (c : ℕ × ℕ → ℂ) (p : ZZ) : ℂ :=
  ∑ a ∈ powers (r^30000), c a * polar p ^ freq a

private theorem get_poly (hf : Fejer) {r : ℕ} (hr : 2 ≤ r) {K : ℝ} {f g : ℂ → ℂ}
    (h₁ : CircleLip K (K*(r:ℝ)^14000) f) (h₂ : CircleLip K (K*(r:ℝ)^14000) g) :
    ∃ c : ℕ × ℕ → ℂ, (∑ a ∈ powers (r^30000), ‖c a‖) ≤ K^2 ∧
      (∑ a ∈ powers (r^30000), if freq a = 0 then c a else 0) =
        circ (r^40000) f * star (circ (r^40000) g) ∧
      ∀ p ∈ shell r, ‖circCorr (r^40000) f g (polar p) - poly r c p‖ ≤ 2*K^2 / r := by
  have h1 : 1 < r := hr
  have hr0 : 0 < r := zero_lt_one.trans h1
  have hk := (norm_nonneg _).trans (h₁.1 1 norm_one)
  obtain ⟨c, hc, h0, hz⟩ := hf (r^40000) (r^30000) (pow_pos hr0 _)
    (pow_lt_pow_right₀ h1 (by decide)) K (K*(r:ℝ)^14000) hk (by positivity) f g h₁ h₂
  exact ⟨c, hc, h0, fun p hp => (hz _ (norm_polar hr0 hp)).trans (fejer_error hr0 K)⟩

/-- After exchanging sums, each monomial gives a single angular mode. -/
private theorem poly_swap {r : ℕ} (hr : 0 < r) (W : ZZ → ℝ) {m : ℕ} [NeZero m]
    (t : GU.Pair m) (c : ℕ × ℕ → ℂ) :
    (∑ p ∈ (shell r).filter (fun p => GU.ofInt m p = t),
      ((W p:ℂ) * (atom p:ℂ)) * poly r c p) =
    ∑ a ∈ powers (r^30000), c a * clsSum r W (2 * freq a) t := by
  unfold poly clsSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun p hp => ?_
  rw [polar_zpow hr (mem_filter.mp hp).1, modeTerm]
  ring

/-- Sample the angular correlations using two weighted error estimates: first
with the signed shell weights, then with the Fejér coefficients. -/
theorem along [Scale] {W : Weights} (hw : BddW W) (ha : Angular W) (hf : Fejer)
    (hn : Normalization) : Along W := by
  intro m _ t f g K hm hk hl
  obtain ⟨c, hc⟩ := ev_ex.mp (((R_atTop 2).and hl).mono fun _ hi =>
    get_poly hf hi.1 hi.2.1 hi.2.2)
  let s (i : ℕ) := (shell (R i)).filter (fun p => GU.ofInt (m i) p = t i)
  let v (i : ℕ) (p : ZZ) := (W i p:ℂ) * (atom p:ℂ)
  have hv : Mild (val fun i => ∑ p ∈ s i, ‖v i p‖) := by
    apply (mild_mass hw hn).mono (val_nonneg fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    to_ev
    exact .of_forall fun _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => norm_nonneg _)
  have h₁ := Close.weighted (α:=fun _ => ZZ)
    (f:=fun i p => circCorr ((R i)^40000) (f i) (g i) (polar p))
    (g:=fun i => poly (R i) (c i)) s v hv (by
      intro p hp
      apply ((mild_const 2).mul (hk.pow 2)).div_rH.mono (vc_nonneg _)
      to_ev
      filter_upwards [hp, hc] with i hpi hi
      exact hi.2.2 _ (mem_filter.mp hpi).1)
  have hcoef : Mild (val fun i => ∑ a ∈ powers ((R i)^30000), ‖c i a‖) := by
    apply (hk.pow 2).mono (val_nonneg fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    to_ev
    exact hc.mono fun _ hi => hi.1
  have h₂ := Close.weighted (α:=fun _ => ℕ × ℕ)
    (f:=fun i a => clsSum (R i) (W i) (2 * freq a) (t i))
    (g:=fun i a => mainTerm (2 * freq a) (t i)) (fun i => powers ((R i)^30000)) c hcoef (by
      intro a ha'
      apply ha (fun i => 2 * freq (a i)) m t hm
      filter_upwards [R_atTop 2, ha'] with i hi hai
      exact freq_bound hi hai)
  refine h₁.trans ((Close.of_ev ?_).trans (h₂.trans (Close.of_ev ?_)))
  · filter_upwards [R_pos] with i hr
    exact poly_swap hr (W i) (t i) (c i)
  · filter_upwards [hc] with i hi
    rw [← hi.2.1, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases hz : freq a = 0
    · rw [if_pos hz, hz, mul_zero, mul_comm]
    · simp [mainTerm, hz]

end E773.GM
