import FormalConjecturesUtil

/-!
# A smooth progression count and its uniform Fourier expansion

The fixed bump is one on a neighborhood of 1/2, nonnegative, at most one,
and vanishes outside `(0,1)`. `poisson_row` is the scaled Poisson formula,
with a positive sign in the frequency phase and the Mathlib Fourier transform.
-/
namespace Erdos970.Work25

open Set Finset Filter MeasureTheory
open scoped BigOperators SchwartzMap FourierTransform
noncomputable section

private def bump25 : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

/-- Smooth nonnegative window supported inside the unit interval. -/
def rowWindow (x : ℝ) : ℝ := bump25 x

lemma rowWindow_bounds (x : ℝ) : 0 ≤ rowWindow x ∧ rowWindow x ≤ 1 :=
  ⟨bump25.nonneg, bump25.le_one⟩

lemma rowWindow_vanish {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) : rowWindow x = 0 := by
  apply bump25.zero_of_le_dist
  change 1 / 4 ≤ dist x (1 / 2 : ℝ)
  rw [Real.dist_eq, le_abs]
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with h|h <;> first | left; linarith | right; linarith

/-- The window, bundled as a complex Schwartz function. -/
def rowWeight : 𝓢(ℝ, ℂ) := (bump25.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
  (Complex.ofRealCLM.contDiff.comp bump25.contDiff)

@[simp] lemma rowWeight_apply (x : ℝ) : rowWeight x = rowWindow x := rfl

/-- Fixed strictly positive mass of the smoothing. -/
def rowMass : ℝ := ∫ x : ℝ, rowWindow x

lemma rowMass_pos : 0 < rowMass := by
  have h : rowWindow (1/2) = 1 := bump25.one_of_mem_closedBall (Metric.mem_closedBall_self bump25.rIn_pos.le)
  exact integral_pos_of_integrable_nonneg_nonzero (x := (1/2 : ℝ)) bump25.continuous
    (bump25.continuous.integrable_of_hasCompactSupport bump25.hasCompactSupport)
    (fun x ↦ (rowWindow_bounds x).1) (by rw [h]; norm_num)

lemma rowWeight_fourier_zero : (𝓕 rowWeight : 𝓢(ℝ, ℂ)) 0 = (rowMass : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simpa [rowMass] using (integral_complex_ofReal (f := rowWindow))

private def rowDilation (t : ℝ) (ht : 0 < t) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 t⁻¹ (inv_ne_zero ht.ne'))

private lemma rowDilation_apply {t : ℝ} (ht : 0 < t) (x : ℝ) : rowDilation t ht x = x / t := rfl

/-- The Fourier convention used for each integer frequency in the progression formula. -/
def rowMode (W : 𝓢(ℝ, ℂ)) (t x : ℝ) (h : ℤ) : ℂ :=
  (t : ℂ) * W ((h : ℝ)*t) * Complex.exp (((2*Real.pi*((h : ℝ)*x) : ℝ) : ℂ)*Complex.I)

lemma norm_rowMode (W : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (h : ℤ) :
    ‖rowMode W t x h‖ = t * ‖W (h*t)‖ := by
  rw [rowMode, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

@[simp] lemma rowMode_zero (W : 𝓢(ℝ, ℂ)) (t x : ℝ) : rowMode W t x 0 = t * W 0 := by
  simp [rowMode]

/-- Scaled and translated Poisson summation. Here `t` is interval length divided by modulus,
`x` is the phase residue divided by the same modulus. -/
theorem poisson_row (W : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∑' n : ℤ, W ((x+n)/t) = ∑' h : ℤ, rowMode (𝓕 W) t x h := by
  let S : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rowDilation t ht) W
  have hS (y : ℝ) : S y = W (y/t) := rfl
  have hFour (w : ℝ) : (𝓕 S : 𝓢(ℝ, ℂ)) w = (t : ℂ)*(𝓕 W : 𝓢(ℝ, ℂ)) (w*t) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul]
    have h := Measure.integral_comp_div
      (fun y : ℝ ↦ Complex.exp ((↑(-2*Real.pi*y*(w*t)) : ℂ)*Complex.I) * W y) t
    rw [abs_of_pos ht, Complex.real_smul] at h
    simp only [smul_eq_mul]
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hS, show -2*Real.pi*(y/t)*(w*t) = -2*Real.pi*y*w by field_simp]
  have he := S.tsum_eq_tsum_fourier x
  simp_rw [hS, hFour, fourier_coe_apply] at he
  rw [he]
  apply tsum_congr
  intro h
  simp only [rowMode, Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  congr 2
  ring

/-- Summable majorant for the nonzero modes after pulling out a rapid-decay factor. -/
def rowDecay (t : ℝ) (h : ℤ) : ℝ := if h = 0 then 0 else t/(1+|(h : ℝ)| * t)^2

lemma rowDecay_nonneg {t : ℝ} (ht : 0 ≤ t) (h : ℤ) : 0 ≤ rowDecay t h := by
  unfold rowDecay
  split <;> positivity

private lemma nat_rowDecay {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + ((n:ℝ)+1)*t)^2) ∧
      ∑' n : ℕ, t / (1 + ((n:ℝ)+1)*t)^2 ≤ 1 := by
  let f := fun n : ℕ ↦ (1+(n:ℝ)*t)⁻¹
  have h (n : ℕ) : t / (1+((n:ℝ)+1)*t)^2 ≤ f n - f (n+1) := by
    simp only [f, Nat.cast_succ, inv_eq_one_div]
    have h₁ : (0 : ℝ) < 1 + n*t := by positivity
    have h₂ : (0 : ℝ) < 1 + (n+1)*t := by positivity
    field_simp
    nlinarith [sq_nonneg t, mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ht.le) (sq_nonneg t)]
  have bound (m : ℕ) : ∑ n ∈ range m, t / (1+((n:ℝ)+1)*t)^2 ≤ 1 := calc
    _ ≤ ∑ n ∈ range m, (f n - f (n+1)) := sum_le_sum fun n _ ↦ h n
    _ = f 0 - f m := sum_range_sub' f m
    _ ≤ 1 := by dsimp [f]; simp; positivity
  exact ⟨summable_of_sum_range_le (fun _ ↦ by positivity) bound,
    Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) bound⟩

lemma rowDecay_sum {t : ℝ} (ht : 0 < t) :
    Summable (rowDecay t) ∧ ∑' h : ℤ, rowDecay t h ≤ 2 := by
  let g := fun n : ℕ ↦ t / (1 + ((n : ℝ)+1)*t)^2
  have hg : Summable g ∧ ∑' n, g n ≤ 1 := nat_rowDecay ht
  have h₁ (n : ℕ) : rowDecay t ((n+1:ℕ) : ℤ) = g n := by
    have hz : (n : ℤ)+1 ≠ 0 := by omega
    simp [rowDecay, g, hz, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  have h₂ (n : ℕ) : rowDecay t (-((n:ℤ)+1)) = g n := by
    simpa only [rowDecay, Nat.cast_add, Nat.cast_one, Int.cast_neg, abs_neg, neg_eq_zero] using h₁ n
  have hs : Summable (fun n : ℕ ↦ rowDecay t (n:ℤ)) :=
    (summable_nat_add_iff 1).mp (hg.1.congr fun n ↦ (h₁ n).symm)
  have hpos : ∑' n : ℕ, rowDecay t (n:ℤ) = ∑' n : ℕ, g n := by
    rw [hs.tsum_eq_zero_add]; simp only [rowDecay, if_pos, zero_add, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at *
    exact tsum_congr h₁
  have hAll := hs.hasSum.of_nat_of_neg_add_one (hg.1.hasSum.congr_fun h₂)
  exact ⟨hAll.summable, by rw [hAll.tsum_eq, hpos]; linarith [hg.2]⟩

/-- A Schwartz seminorm controlling order `j` decay of a function value. -/
def rowBound (W : 𝓢(ℝ, ℂ)) (j : ℕ) : ℝ :=
   2^j * (Finset.Iic (j,0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) W

lemma rowBound_nonneg (W : 𝓢(ℝ, ℂ)) (j : ℕ) : 0 ≤ rowBound W j := by
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

lemma rowBound_spec (W : 𝓢(ℝ, ℂ)) (j : ℕ) (x : ℝ) :
    (1+|x|)^j * ‖W x‖ ≤ rowBound W j := by
  simpa [rowBound, Real.norm_eq_abs] using
    (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(j,0)) (k:=j) (n:=0) le_rfl le_rfl W x)

lemma norm_rowMode_le {W : 𝓢(ℝ, ℂ)} {t x U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) (j : ℕ)
    {h : ℤ} (hh : h ≠ 0) (hu : U ≤ |(h:ℝ)| * t) :
    ‖rowMode W t x h‖ ≤ rowBound W (j+2)/(1+U)^j * rowDecay t h := by
  rw [norm_rowMode _ ht.le, rowDecay, if_neg hh]
  have hb := rowBound_spec W (j+2) ((h:ℝ)*t)
  rw [abs_mul, abs_of_pos ht, pow_add] at hb
  have hmul : (1+U)^j * ((1+|(h:ℝ)| * t)^2 * ‖W ((h:ℝ)*t)‖) ≤ rowBound W (j+2) := by
    rw [mul_assoc] at hb
    apply le_trans _ hb
    gcongr
  have h₁ : 0 < (1+U)^j := by positivity
  have h₂ : 0 < (1+|(h:ℝ)| * t)^2 := by positivity
  calc
    _ ≤ t * ((rowBound W (j+2)/(1+U)^j) / (1+|(h:ℝ)| * t)^2) := by
      gcongr
      rw [le_div_iff₀ h₂, le_div_iff₀ h₁]
      linarith only [hmul]
    _ = _ := by ring

lemma summable_rowMode (W : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Summable (rowMode W t x) := by
  let b := rowBound W 2
  have hb : Summable (fun h : ℤ ↦ b * rowDecay t h + (if h = 0 then ‖rowMode W t x h‖ else 0)) :=
    ((rowDecay_sum ht).1.mul_left b).add (summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by simp_all)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hb
  by_cases hh : h = 0
  · subst h; simp [rowDecay]
  · simpa [hh, b] using (norm_rowMode_le (W:=W) (x:=x) ht (U:=0) le_rfl 0 hh (by positivity))

/-- Truncation error at arbitrary nonzero reciprocal cutoff.  This includes the coarse error
for `S={0}`, `j=0`, `U=0`; the constant is uniform for every positive scale `t`. -/
theorem row_truncated (W : 𝓢(ℝ, ℂ)) {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U) (x : ℝ)
    (j : ℕ) (S : Finset ℤ) (h0 : 0 ∈ S) (hS : ∀ h ∉ S, U ≤ |(h:ℝ)| * t) :
    ‖(∑' n : ℤ, W ((x+n)/t)) - ∑ h ∈ S, rowMode (𝓕 W) t x h‖ ≤
      2 * rowBound (𝓕 W) (j+2) / (1+U)^j := by
  rw [poisson_row W ht]
  let f := rowMode (𝓕 W) t x
  let B := rowBound (𝓕 W) (j+2)/(1+U)^j
  have hB : 0 ≤ B := div_nonneg (rowBound_nonneg ..) (by positivity)
  have hf : Summable f := summable_rowMode (𝓕 W) ht x
  rw [← hf.sum_add_tsum_compl (s:=S), add_sub_cancel_left]
  change ‖∑' h : ↥((↑S : Set ℤ)ᶜ), f h‖ ≤ _
  have hfd := hf.norm.subtype (· ∉ S)
  have hdec := (rowDecay_sum ht).1.subtype (· ∉ S)
  calc
    _ ≤ ∑' h : ↥((↑S : Set ℤ)ᶜ), ‖f h‖ := norm_tsum_le_tsum_norm hfd
    _ ≤ ∑' h : ↥((↑S : Set ℤ)ᶜ), B * rowDecay t h := by
      apply Summable.tsum_le_tsum _ hfd (hdec.mul_left B)
      intro h
      exact norm_rowMode_le ht hU j (fun he ↦ h.2 (he ▸ h0)) (hS h h.2)
    _ = B * ∑' h : ↥((↑S : Set ℤ)ᶜ), rowDecay t h := tsum_mul_left
    _ ≤ B * 2 := by
      gcongr
      exact (Summable.tsum_subtype_le _ _ (rowDecay_nonneg ht.le) (rowDecay_sum ht).1).trans
        (rowDecay_sum ht).2
    _ = _ := by dsimp [B]; ring

/-- Smoothed normalized count in the `a mod m` progression, on the original unit interval. -/
def progressionCount (X : ℝ) (a m : ℤ) : ℝ :=
  ∑' n : ℤ, rowWindow (((a : ℝ)+m*n)/X)

lemma progressionCount_eq_row {X : ℝ} (hX : 0 < X) (a : ℤ) {m : ℤ} (hm : 0 < m) :
    (progressionCount X a m : ℂ) =
      ∑' n : ℤ, rowWeight ((((a : ℝ)/m)+n)/(X/m)) := by
  rw [progressionCount, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [rowWeight_apply]
  congr 2
  field_simp

/-- The main term at frequency zero has a **uniform absolute** discrepancy for all moduli. -/
theorem progressionCount_main {X : ℝ} (hX : 0 < X) (a : ℤ) {m : ℤ} (hm : 0 < m) :
    |progressionCount X a m - (X/m) * rowMass| ≤ 2 * rowBound (𝓕 rowWeight) 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := row_truncated rowWeight (div_pos hX hm') (U:=0) le_rfl ((a : ℝ)/m) 0 {0}
    (by simp) (by intro h _; positivity)
  rw [← progressionCount_eq_row hX a hm] at h
  simpa only [pow_zero, div_one, sum_singleton, rowMode_zero, rowWeight_fourier_zero, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

/-- Dyadic-box truncation: the truncation set may use the common upper scale `t₀` for all cells
in the box, provided `t₀ ≤ 4X/m`. -/
theorem progressionCount_truncated {X t₀ U : ℝ} (hX : 0 < X) (hU : 0 ≤ U) (a : ℤ)
    {m : ℤ} (hm : 0 < m) (ht₀ : t₀ ≤ 4 * (X/m)) (j : ℕ) (S : Finset ℤ)
    (h0 : 0 ∈ S) (hS : ∀ h ∉ S, U ≤ |(h:ℝ)| * t₀) :
    ‖(progressionCount X a m : ℂ) - ∑ h ∈ S, rowMode (𝓕 rowWeight) (X/m) ((a : ℝ)/m) h‖ ≤
       2 * rowBound (𝓕 rowWeight) (j+2) / (1+U/4)^j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [progressionCount_eq_row hX a hm]
  refine row_truncated rowWeight (div_pos hX hm') (by positivity) _ _ _ h0 fun h hh ↦ ?_
  have h₁ := hS h hh
  have h₂ := mul_le_mul_of_nonneg_left ht₀ (abs_nonneg (h:ℝ))
  linarith

/-- The `tsum`-indexed expression is exactly the usual finite weighted sieve count on
integers from `1` to `floor X`, with an arbitrary integer representative of the residue. -/
theorem progressionCount_eq_finset {X : ℝ} (hX : 0 < X) (a : ℤ) {m : ℤ} (hm : 0 < m) :
    progressionCount X a m = ∑ n ∈ (Finset.Icc (1 : ℤ) ⌊X⌋).filter (fun n ↦ a ≡ n [ZMOD m]),
      rowWindow (n/X) := by
  let f := fun n : ℤ ↦ if a ≡ n [ZMOD m] then rowWindow (n/X) else 0
  let g := fun k : ℤ ↦ a+m*k
  have hinj : Function.Injective g := by
    intro k l h
    exact mul_left_cancel₀ hm.ne' (add_left_cancel h : m*k = m*l)
  have hfg (k : ℤ) : f (g k) = rowWindow (((a : ℝ)+m*k)/X) := by
    have he : a ≡ a+m*k [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨k, by ring⟩
    simp [f, g, he]
  have hs : Function.support f ⊆ Set.range g := by
    intro n hn
    by_cases h : a ≡ n [ZMOD m]
    · obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
      exact ⟨k, by dsimp [g]; linarith⟩
    · exact False.elim (hn (by simp [f, h]))
  rw [progressionCount, ← tsum_congr hfg, hinj.tsum_eq hs, Finset.sum_filter]
  apply tsum_eq_sum
  intro n hn
  dsimp [f]
  split_ifs
  · apply rowWindow_vanish
    intro hx
    apply hn (Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr ?_⟩)
    · have hp : 0 < (n : ℝ) := (div_pos_iff_of_pos_right hX).mp hx.1
      exact show 1 ≤ n by exact_mod_cast hp
    · simpa using (div_lt_iff₀ hX).mp hx.2 |>.le
  · rfl

end
end Erdos970.Work25
