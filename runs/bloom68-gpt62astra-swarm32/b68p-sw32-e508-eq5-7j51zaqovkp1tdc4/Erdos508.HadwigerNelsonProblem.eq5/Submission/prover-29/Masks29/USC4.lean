import Mathlib

/-! A circle convolution fixed by taking the zero-level mask and convolving again
admits an upper semicontinuous representative under two-shift L¹ continuity. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace USC4
variable (μ : Measure ℂ) [IsProbabilityMeasure μ]

def avg (f : ℂ → ℝ) (x : ℂ) : ℝ := ∫ u, f (x + u) ∂μ

theorem avg_measurable {f : ℂ → ℝ} (hf : Measurable f) : Measurable (avg μ f) := by
  have h : Measurable (fun (s : ℂ × ℂ) => f (s.1+s.2)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem avg_ae_congr {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] g) : avg μ f =ᵐ[volume] avg μ g := by
  have h : ∀ᵐ u ∂μ, ∀ᵐ x : ℂ, f (x + u) = g (x + u) :=
    .of_forall fun u => (measurePreserving_add_right volume u).quasiMeasurePreserving.ae_eq_comp he
  have heq : MeasurableSet {s : ℂ × ℂ | f (s.1 + s.2) = g (s.1 + s.2)} := by
    apply measurableSet_eq_fun <;> fun_prop
  exact ((Measure.ae_ae_comm heq).mpr h).mono (fun _ hfg => integral_congr_ae hfg)

private theorem intBound {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (x : ℂ) : Integrable (fun u => f (x + u)) μ := by
  apply Integrable.of_bound (by exact (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable) C
  exact .of_forall (fun u => (Real.norm_eq_abs _).trans_le (hb _))

omit [IsProbabilityMeasure μ] in
theorem avg_nonneg {f : ℂ → ℝ} (h : ∀ x, 0 ≤ f x) (x : ℂ) : 0 ≤ avg μ f x :=
  integral_nonneg (fun _ => h _)

theorem avg_abs_bound {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : ℂ) :
    |avg μ f x| ≤ C := calc
  _ ≤ ∫ u, |f (x + u)| ∂μ := abs_integral_le_integral_abs
  _ ≤ ∫ _ : ℂ, C ∂μ := integral_mono ((intBound μ hf hb x).abs) (integrable_const _) (fun u => hb _)
  _ = C := by simp

private theorem diff_bound {f : ℂ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x y : ℂ) :
    |avg μ f y - avg μ f x| ≤ ∫ u, |f (y+u)-f (x+u)| ∂μ := by
  rw [avg, avg, ← integral_sub (intBound μ hf hb y) (intBound μ hf hb x)]
  exact abs_integral_le_integral_abs

private def cut (n : ℕ) (z : ℝ) : ℝ := max (1 - n*z) 0
private def gcut (g : ℂ → ℝ) (n : ℕ) (z : ℂ) := cut n (g z)
private theorem cut_meas {g : ℂ → ℝ} (hg : Measurable g) (n : ℕ) : Measurable (gcut g n) := by
  unfold gcut cut; fun_prop
private theorem cut_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : |cut n r| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right ..)]; apply max_le <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr]
private theorem cut_lip (n : ℕ) (a b : ℝ) : |cut n a - cut n b| ≤ n * |a-b| := calc
  _ ≤ |(1 - (n:ℝ)*a) - (1-n*b)| := abs_max_sub_max_le_abs ..
  _ = |(n:ℝ)*(b-a)| := by congr 1; ring
  _ = _ := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm b a]

def shiftCont (f : ℂ → ℝ) : Prop := ∀ x : ℂ, Tendsto
  (fun y => ∫ u, ∫ v, |f ((y+u)+v)-f ((x+u)+v)| ∂μ ∂μ) (𝓝 x) (𝓝 0)

private theorem continuous_approx {f : ℂ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, |f x| ≤ 1) (hcont : shiftCont μ f) (n : ℕ) :
    Continuous (avg μ (gcut (avg μ f) n)) := by
  let g := avg μ f
  have hg : Measurable g := avg_measurable μ hf
  have h0g : ∀ x, 0 ≤ g x := avg_nonneg μ h0
  have hc : ∀ x, |gcut g n x| ≤ 1 := fun x => cut_bound _ (h0g x)
  apply continuous_iff_continuousAt.mpr; intro x
  change Tendsto (avg μ (gcut g n)) (𝓝 x) (𝓝 _)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
     (g := fun y => n * (∫ u, ∫ v, |f ((y+u)+v)-f ((x+u)+v)| ∂μ ∂μ : ℝ))
  · refine .of_forall fun y => ?_
    rw [Real.norm_eq_abs]
    refine (diff_bound μ (cut_meas hg n) hc x y).trans ?_
    rw [←integral_const_mul]
    have kmeas : Measurable (fun s : ℂ × ℂ => |f ((y+s.1)+s.2) - f ((x+s.1)+s.2)|) := by fun_prop
    have mk : Measurable (fun u => ∫ v, |f ((y+u)+v)-f ((x+u)+v)| ∂μ) :=
      kmeas.stronglyMeasurable.integral_prod_right'.measurable
    have hle : ∀ a b, |f a - f b| ≤ 2 := fun a b => (abs_sub _ _).trans (by linarith [h1 a, h1 b])
    apply integral_mono
    · exact ((intBound μ (cut_meas hg n) hc y).sub (intBound μ (cut_meas hg n) hc x)).abs
    · apply Integrable.const_mul _
      apply Integrable.of_bound mk.aestronglyMeasurable 2
      refine .of_forall (fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      calc
        _ ≤ ∫ _ : ℂ, (2:ℝ) ∂μ := integral_mono (by
          apply Integrable.of_bound (kmeas.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable 2
          exact .of_forall fun v => by simpa [Real.norm_eq_abs] using hle ((y+u)+v) ((x+u)+v))
          (integrable_const _) (fun v => hle _ _)
        _ = _ := by simp
    · intro u
      exact (cut_lip n _ _).trans (mul_le_mul_of_nonneg_left (diff_bound μ hf h1 (x+u) (y+u)) (by positivity))
  · simpa using (hcont x).const_mul (n:ℝ)

private theorem cut_lim {a : ℝ} (ha : 0 ≤ a) : Tendsto (fun n => cut n a) atTop
    (𝓝 (if a = 0 then (1:ℝ) else 0)) := by
  by_cases h : a = 0
  · simp [cut,h]
  · rw [if_neg h]
    apply tendsto_const_nhds.congr'
    obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (1/a)
    refine (eventually_ge_atTop N).mono fun n hn => ?_
    simp only [cut]; symm; apply max_eq_right
    have hNa : 1 < (N:ℝ)*a := (div_lt_iff₀ (lt_of_le_of_ne ha (Ne.symm h))).mp hN
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (N:ℝ) ≤ n) ha]

theorem exists_usc {f : ℂ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, |f x| ≤ 1) (hcont : shiftCont μ f)
    (hz : ∀ᵐ x : ℂ, (if avg μ f x = 0 then (1:ℝ) else 0) = f x) :
    ∃ h : ℂ → ℝ, UpperSemicontinuous h ∧ h =ᵐ[volume] avg μ f := by
  classical
  let g := avg μ f
  let a := fun n => avg μ (gcut g n)
  have a0 (n) (x) : 0 ≤ a n x := avg_nonneg μ (fun _ => le_max_right ..) _
  have ab (x) : BddBelow (range (fun n => a n x)) := ⟨0, by rintro _ ⟨n,rfl⟩; exact a0 n x⟩
  let h := fun x => ⨅ n, a n x
  refine ⟨h, upperSemicontinuous_ciInf ab (fun n => (continuous_approx μ hf h0 h1 hcont n).upperSemicontinuous), ?_⟩
  let z := fun x => if g x = 0 then (1:ℝ) else 0
  have hg : Measurable g := avg_measurable μ hf
  have hz' : Measurable z := Measurable.ite (measurableSet_eq_fun hg measurable_const) measurable_const measurable_const
  have az : h = avg μ z := by
    ext x
    have bnd : ∀ n x, |gcut g n x| ≤ 1 := fun n x => cut_bound n (avg_nonneg μ h0 x)
    apply tendsto_nhds_unique (f := fun n => a n x) (l := atTop)
    · apply tendsto_atTop_ciInf _ (ab x)
      intro i j hij
      apply integral_mono (intBound μ (cut_meas hg j) (bnd j) x) (intBound μ (cut_meas hg i) (bnd i) x)
      intro u; change max (1 - (j:ℝ)*g _) 0 ≤ max (1 - i*g _) 0
      apply max_le_max_right; exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (avg_nonneg μ h0 _)) _
    · apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      · intro n; exact (intBound μ (cut_meas hg n) (bnd n) x).aestronglyMeasurable
      · exact integrable_const _
      · exact fun n => .of_forall fun u => (Real.norm_eq_abs _).trans_le (bnd n _)
      · exact .of_forall fun u => cut_lim (avg_nonneg μ h0 _)
  rw [az]; exact avg_ae_congr μ hz' hf hz

section Param
variable {T : Type*} [MeasurableSpace T] (σ : Measure T) [IsProbabilityMeasure σ]
    (α : T → ℂ) (hα : Measurable α)

include hα

omit [IsProbabilityMeasure σ] in
theorem avg_map {f : ℂ → ℝ} (hf : Measurable f) (x : ℂ) :
    avg (σ.map α) f x = ∫ t, f (x+α t) ∂σ :=
  integral_map_of_stronglyMeasurable hα (hf.comp (measurable_id.const_add x)).stronglyMeasurable

theorem two_map {f : ℂ → ℝ} (hf : Measurable f) (x y : ℂ) :
    (∫ u, ∫ v, |f ((y+u)+v) - f ((x+u)+v)| ∂(σ.map α) ∂(σ.map α)) =
      ∫ s, ∫ t, |f (y + α s + α t) - f (x + α s + α t)| ∂σ ∂σ := by
  have hm : Measurable (fun q : ℂ × ℂ => |f ((y+q.1)+q.2) - f ((x+q.1)+q.2)|) := by fun_prop
  rw [integral_map_of_stronglyMeasurable hα hm.stronglyMeasurable.integral_prod_right']
  apply integral_congr_ae; refine .of_forall fun s => ?_
  apply integral_map_of_stronglyMeasurable hα
  exact (hm.comp (Measurable.prodMk measurable_const measurable_id)).stronglyMeasurable

/-- Parametrized version, with double norm shifts in the original coordinates. -/
theorem parametrized {A : Set ℂ} (hA : MeasurableSet A)
    (ht : ∀ x : ℂ, Tendsto (fun y => ∫ s, ∫ t,
      |A.indicator (fun _ => (1:ℝ)) (y+α s+α t) - A.indicator (fun _ => (1:ℝ)) (x+α s+α t)| ∂σ ∂σ)
      (𝓝 x) (𝓝 0))
    (hz : ∀ᵐ x : ℂ, x ∈ A ↔ σ.real {t | x + α t ∈ A} = 0) :
    ∃ h : ℂ → ℝ, UpperSemicontinuous h ∧ h =ᵐ[volume] (fun x => σ.real {t | x + α t ∈ A}) := by
  classical
  let _ : IsProbabilityMeasure (σ.map α) := Measure.isProbabilityMeasure_map hα.aemeasurable
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hA
  have h0 (x : ℂ) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have h1 (x : ℂ) : |f x| ≤ 1 := by by_cases h : x ∈ A <;> simp [f,h]
  have hg (x : ℂ) : avg (σ.map α) f x = σ.real {t | x + α t ∈ A} := by
    rw [avg_map σ α hα hf]
    have hq : MeasurableSet {t | x + α t ∈ A} := hA.preimage (hα.const_add x)
    convert integral_indicator_one (μ := σ) hq using 1
    apply integral_congr_ae; refine .of_forall fun t => ?_
    by_cases hp : x+α t ∈ A <;> simp [f,hp]
  have hshift : shiftCont (σ.map α) f := by
    intro x; simp_rw [two_map σ α hα hf]; exact ht x
  have hmatch : ∀ᵐ x : ℂ, (if avg (σ.map α) f x = 0 then (1:ℝ) else 0) = f x := by
    filter_upwards [hz] with x hx
    by_cases hp : x ∈ A <;> simp [hg, ← hx, hp, f]
  obtain ⟨h,hc,he⟩ := exists_usc (σ.map α) hf h0 h1 hshift hmatch
  exact ⟨h,hc,he.trans (Eventually.of_forall hg)⟩
end Param
#print axioms parametrized
end USC4
