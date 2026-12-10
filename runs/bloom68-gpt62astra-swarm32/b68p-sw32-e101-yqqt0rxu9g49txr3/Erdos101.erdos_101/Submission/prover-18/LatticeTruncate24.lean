import Submission.CrossUI24

/-! Bounds for counts sampled on finite stencils of a stationary probability space.
No two-dimensional pointwise ergodic theorem or independence of the counts is used.
The first stencil has exactly `n²` observers, so its mean *truncated* count can
be bounded via a uniformly bounded test of the two unary growth rates. -/
noncomputable section
namespace E101Truncate24
open Filter Set MeasureTheory Function E101CrossUI24
open scoped Topology ENNReal
variable {X G : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : G → X → X} (hs : ∀ g, MeasurePreserving (S g) μ μ)
  {V : X → ℕ} (mV : Measurable V) {A B : ℕ → X → ℕ}

include hs in
omit [IsProbabilityMeasure μ] in
private lemma map_int {f : X → ℝ} (mf : Measurable f) (g : G) :
    (∫ x, f (S g x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map (hs g).measurable.aemeasurable mf.aestronglyMeasurable,(hs g).map_eq]

private def cap (k : ℕ) (v : ℕ) : ℝ := min v k
include mV in
private lemma mcap (k : ℕ) : Measurable (fun x => cap k (V x)) :=
  (measurable_of_countable (cap k)).comp mV
private lemma cap_nn (k v : ℕ) : 0 ≤ cap k v := by dsimp [cap]; positivity
private lemma cap_le (k v : ℕ) : cap k v ≤ k := min_le_right ..
private lemma cap_le_val (k v : ℕ) : cap k v ≤ v := min_le_left ..
include mV in
private lemma icap (k : ℕ) : Integrable (fun x => cap k (V x)) μ :=
  (integrable_const (k : ℝ)).mono' (mcap mV k).aestronglyMeasurable <|
    ae_of_all _ (fun x => (Real.norm_of_nonneg (cap_nn ..)).trans_le (cap_le k (V x)))

include hs mV in
/-- Lower sampling alone implies a finite first moment on a transverse cell. A single
upper bound on the almost-sure `C*n` strip rates suffices. -/
theorem cell_integrable {C : ℕ} (hC : 0 < C) (T : ℕ → Finset G)
    (hT : ∀ n, (T n).card = n^2)
    (hlo : ∀ n > 0, ∀ᵐ x ∂μ, (∑ g ∈ T n, V (S g x)) ≤ A (C*n) x * B (C*n) x)
    (mA : ∀ n, Measurable (A n)) (mB : ∀ n, Measurable (B n)) {a b : ℝ}
    (hA : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (A n x : ℝ)/n) atTop (𝓝 a))
    (hB : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (B n x : ℝ)/n) atTop (𝓝 b)) :
    Integrable (fun x => (V x : ℝ)) μ := by
  let F (n : ℕ) (x : X) := ((C : ℝ)^2)*normProduct A B (C*n) x
  let L := ((C : ℝ)^2)*(a*b)
  have hF (n : ℕ) : Measurable (F n) := (normProduct_measurable mA mB _).const_mul _
  have hFpos (n : ℕ) (x : X) : 0 ≤ F n x := by dsimp [F,normProduct]; positivity
  have hCs : Tendsto (fun n : ℕ => C*n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hC) tendsto_id
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 L) := by
    filter_upwards [hA,hB] with x hx hy
    have hh : Tendsto (fun n : ℕ => normProduct A B n x) atTop (𝓝 (a*b)) := by
      simpa only [normProduct, pow_two, div_mul_div_comm] using hx.mul hy
    exact (hh.comp hCs).const_mul _
  have hmean (k : ℕ) : (∫ x, cap k (V x) ∂μ) ≤ L := by
    let H (n : ℕ) (x : X) := min (F n x) (k:ℝ)
    have mH n : Measurable (H n) := (hF n).inf measurable_const
    have bH n x : ‖H n x‖ ≤ k := by rw [Real.norm_of_nonneg (le_min (hFpos n x) (Nat.cast_nonneg k))]; exact min_le_right ..
    have iH n : Integrable (H n) μ := (integrable_const (k:ℝ)).mono' (mH n).aestronglyMeasurable (ae_of_all _ (bH n))
    have lim : Tendsto (fun n => ∫ x, H n x ∂μ) atTop (𝓝 (min L (k:ℝ))) := by
      convert tendsto_integral_of_dominated_convergence (fun _ : X => (k:ℝ)) (fun n => (mH n).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ (bH n)) (f := fun _ => min L (k:ℝ))
        (hFlim.mono fun _ hx => hx.min tendsto_const_nhds) using 1
      simp
    refine le_trans (le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_) (min_le_left ..)
    filter_upwards [eventually_gt_atTop 0] with n hn
    let J (x : X) := (∑ g ∈ T n, cap k (V (S g x))) / (n:ℝ)^2
    have ii g : Integrable (fun x => cap k (V (S g x))) μ := (hs g).integrable_comp_of_integrable (icap mV k)
    have iJ : Integrable J μ := (integrable_finsetSum _ (fun g _ => ii g)).div_const _
    have hJ : (∫ x, J x ∂μ) = ∫ x, cap k (V x) ∂μ := by
      dsimp only [J]; rw [integral_div, integral_finsetSum _ (fun g _ => ii g)]
      simp only [map_int hs (mcap mV k),Finset.sum_const, hT, nsmul_eq_mul,Nat.cast_pow]
      field_simp
    rw [← hJ]
    apply integral_mono_ae iJ (iH n)
    filter_upwards [hlo n hn] with x hx
    apply le_min
    · have hc : (∑ g ∈ T n, cap k (V (S g x))) ≤ ((A (C*n) x:ℝ)*(B (C*n) x:ℝ)) := by
        calc _ ≤ ∑ g ∈ T n, (V (S g x) : ℝ) := Finset.sum_le_sum fun _ _ => cap_le_val ..
             _ ≤ _ := by exact_mod_cast hx
      calc _ ≤ _ := div_le_div_of_nonneg_right hc (sq_nonneg (n:ℝ))
           _ = F n x := by dsimp [F,normProduct]; push_cast; field_simp
    · apply (div_le_iff₀ (by positivity : 0<(n:ℝ)^2)).mpr
      calc _ ≤ ∑ _g ∈ T n, (k:ℝ) := Finset.sum_le_sum fun _ _ => cap_le ..
           _ = _ := by simp [hT,mul_comm]
  have mR : Measurable (fun x => (V x:ℝ)) := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp mV
  apply (lintegral_ofReal_ne_top_iff_integrable mR.aestronglyMeasurable
    (ae_of_all _ fun x => Nat.cast_nonneg (α := ℝ) (V x))).mp
  have heq (x : X) : ENNReal.ofReal (V x) = ⨆ k : ℕ, ENNReal.ofReal (cap k (V x)) := by
    apply le_antisymm
    · exact (show ENNReal.ofReal (V x) = ENNReal.ofReal (cap (V x) (V x)) by simp [cap]).le.trans (le_iSup (fun k => ENNReal.ofReal (cap k (V x))) (V x))
    · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (cap_le_val k (V x))
  simp_rw [heq]; rw [lintegral_iSup (fun k => (mcap mV k).ennreal_ofReal)
    (fun k l hkl x => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hkl)))]
  apply ne_of_lt; refine lt_of_le_of_lt (b := ENNReal.ofReal L) (iSup_le fun k => ?_) ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal (icap mV k) (ae_of_all _ fun x => cap_nn k (V x))]
  exact ENNReal.ofReal_le_ofReal (hmean k)

include mV hs in
private lemma translates_small (iV : Integrable (fun x => (V x : ℝ)) μ)
    {E : ℕ → Set X} (hr : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : G, (∫ x in E n, (V (S g x) : ℝ) ∂μ) ≤ ε := by
  let tail (k : ℕ) (x : X) := (V x : ℝ) - cap k (V x)
  have ht k x : 0 ≤ tail k x := sub_nonneg.mpr (cap_le_val ..)
  have hle k x : tail k x ≤ V x := sub_le_self _ (cap_nn ..)
  have mm : Measurable (fun x => (V x:ℝ)) := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp mV
  have mt k : Measurable (tail k) := mm.sub (mcap mV k)
  have it k : Integrable (tail k) μ := iV.sub (icap mV k)
  have hl : Tendsto (fun k => ∫ x, tail k x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun x => (V x:ℝ))
      (fun k => (mt k).aestronglyMeasurable) iV
      (fun k => ae_of_all _ fun x => (Real.norm_of_nonneg (ht k x)).trans_le (hle k x))
      (f := fun _ => (0:ℝ)) (ae_of_all _ fun x => by
        apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (V x)] with k hk
        simp [tail, cap, min_eq_left (Nat.cast_le.mpr hk : (V x : ℝ) ≤ k)])
  obtain ⟨k,hk⟩ := (hl.eventually_lt_const (half_pos hε)).exists
  have hr' : Tendsto (fun n => μ.real (E n)*(k:ℝ)) atTop (𝓝 0) := by simpa using hr.mul_const (k:ℝ)
  filter_upwards [hr'.eventually_lt_const (half_pos hε)] with n hn g
  have j : Integrable (fun x => tail k (S g x)) μ := (hs g).integrable_comp_of_integrable (it k)
  have i := (hs g).integrable_comp_of_integrable iV
  calc (∫ x in E n, (V (S g x):ℝ) ∂μ) ≤ ∫ x in E n, (k:ℝ)+tail k (S g x) ∂μ := by
        apply integral_mono_ae i.integrableOn ((integrable_const (k:ℝ)).add j.integrableOn)
        exact ae_of_all _ fun x => by dsimp [tail]; linarith only [cap_le k (V (S g x))]
       _ = μ.real (E n)*(k:ℝ) + ∫ x in E n, tail k (S g x) ∂μ := by
        rw [integral_add (integrable_const (k:ℝ)) j.integrableOn,setIntegral_const]; rfl
       _ ≤ μ.real (E n)*(k:ℝ) + ∫ x, tail k x ∂μ := by
        rw [← map_int hs (mt k) g]; exact add_le_add_right (setIntegral_le_integral j (ae_of_all _ fun x => ht _ _)) _
       _ ≤ ε := by linarith only [hn,hk]

include hs mV in
/-- Upper sampling in `O(n²)` cells makes the *normalized* same-sample product
uniformly integrable on small sets. The upper stencil need not be a Følner set. -/
theorem rare_cost {D : ℕ} (hD : 0 < D) (U : ℕ → Finset G) (hU : ∀ n > 0, (U n).card ≤ D*n^2)
    (hhi : ∀ n > 0, ∀ᵐ x ∂μ, A n x * B n x ≤ ∑ g ∈ U n, V (S g x))
    (mA : ∀ n, Measurable (A n)) (mB : ∀ n, Measurable (B n))
    (iV : Integrable (fun x => (V x : ℝ)) μ) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {E : ℕ → Set X} (hr : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in E n, 1+ENNReal.ofReal (normProduct A B (l n) x) ∂μ) atTop (𝓝 0) := by
  let sumV (n : ℕ) (x : X) := ∑ g ∈ U n, (V (S g x):ℝ)
  let F (n : ℕ) (x : X) := (A n x:ℝ)*(B n x:ℝ)
  have hF (n : ℕ) : Measurable (F n) := ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (mA n)).mul
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (mB n))
  have hFp n x : 0 ≤ F n x := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have H (n : ℕ) (hn : 0<n) : F n ≤ᵐ[μ] sumV n := by
    filter_upwards [hhi n hn] with x hx; dsimp [F,sumV]; exact_mod_cast hx
  have hi g : Integrable (fun x => (V (S g x):ℝ)) μ := (hs g).integrable_comp_of_integrable iV
  have isum n : Integrable (sumV n) μ := integrable_finsetSum _ fun g _ => hi g
  have iF n (hn : 0<n) : Integrable (F n) μ := (isum n).mono' (hF n).aestronglyMeasurable <|
    (H n hn).mono fun x hx => (Real.norm_of_nonneg (hFp n x)).trans_le hx
  have hpos : ∀ᶠ n in atTop, 0<l n := hl.eventually (eventually_gt_atTop 0)
  have hlim : Tendsto (fun n => ∫ x in E n, normProduct A B (l n) x ∂μ) atTop (𝓝 0) := by
    apply tendsto_order.mpr; constructor
    · exact fun _ hc => Eventually.of_forall fun n => hc.trans_le (integral_nonneg (fun x => div_nonneg (hFp _ x) (sq_nonneg _)))
    · intro ε hε
      let t := ε/(2*D)
      have ht : 0<t := by dsimp [t]; positivity
      filter_upwards [hpos,translates_small hs mV iV hr ht] with n hn htrans
      have ge : (∫ x in E n, F (l n) x ∂μ) ≤ (∫ x in E n, sumV (l n) x ∂μ) :=
        integral_mono_ae (iF _ hn).integrableOn (isum _).integrableOn (ae_restrict_of_ae (H _ hn))
      have bound : (∫ x in E n, sumV (l n) x ∂μ) ≤ (t*D)*(l n:ℝ)^2 := by
        dsimp only [sumV]; rw [integral_finsetSum _ (fun g _ => (hi g).integrableOn)]
        calc _ ≤ ∑ _g ∈ U (l n), t := Finset.sum_le_sum fun g _ => htrans g
             _ = ((U (l n)).card : ℝ)*t := by simp
             _ ≤ ((D:ℝ)*(l n:ℝ)^2)*t := mul_le_mul_of_nonneg_right (by exact_mod_cast hU _ hn) ht.le
             _ = _ := by ring
      change (∫ x in E n, F (l n) x/(l n:ℝ)^2 ∂μ) < ε
      rw [integral_div]; have hlt : (t*D)<ε := by dsimp [t]; field_simp; linarith
      exact ((div_le_iff₀ (show 0<(l n:ℝ)^2 by positivity)).mpr (ge.trans bound)).trans_lt hlt
  have hz : Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
    simpa [measureReal_def,measure_ne_top] using ENNReal.tendsto_ofReal hr
  have hh := hz.add (ENNReal.tendsto_ofReal hlim)
  simp only [ENNReal.ofReal_zero,add_zero] at hh; apply hh.congr'
  filter_upwards [hpos] with n hn
  rw [lintegral_add_left (f := fun _ => (1:ℝ≥0∞)) measurable_const]
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul]
  exact congrArg (μ (E n) + ·) (ofReal_integral_eq_lintegral_ofReal ((iF (l n) hn).div_const ((l n:ℝ)^2)).integrableOn
    (ae_of_all _ fun x => div_nonneg (hFp _ x) (sq_nonneg _)))

end E101Truncate24
