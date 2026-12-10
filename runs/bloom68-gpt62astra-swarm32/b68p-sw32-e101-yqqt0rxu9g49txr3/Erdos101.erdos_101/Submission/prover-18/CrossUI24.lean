import Mathlib

/-! Product control for two transverse strip counts. Requires only convergence
of each normalized count and the **mixed** first moment, not either second moment. -/
noncomputable section
namespace E101CrossUI24
open Set MeasureTheory Filter Function
open scoped Topology ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]

lemma L1_of_mass_convergence {f : ℕ → X → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ n, Integrable (f n) μ) (hp : ∀ n x, 0 ≤ f n x) (h : ∀ᵐ x ∂μ, Tendsto (f · x) atTop (𝓝 c))
    (hm : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ x, |f n x-c| ∂μ) atTop (𝓝 0) := by
  let m (n : ℕ) (x : X) := min (f n x) c
  have hme n : AEStronglyMeasurable (m n) μ := (hf n).aestronglyMeasurable.inf aestronglyMeasurable_const
  have hb n x : ‖m n x‖ ≤ c := by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp n x) hc)]; exact min_le_right ..
  have hi n : Integrable (m n) μ := (integrable_const c).mono' (hme n) (ae_of_all _ (hb n))
  have ht : Tendsto (fun n => ∫ x, m n x ∂μ) atTop (𝓝 c) := by
    convert tendsto_integral_of_dominated_convergence (fun _ : X => c) hme (integrable_const c) (fun n => ae_of_all _ (hb n))
      (f := fun _ => c) (h.mono fun x hx => by simpa [m] using hx.min (tendsto_const_nhds (x := c))) using 1
    simp
  have h1 n : (∫ x, |f n x-c| ∂μ) = (∫ x, f n x ∂μ) + c - 2 * ∫ x, m n x ∂μ := by
    have heq x : |f n x-c| = f n x + c - 2*m n x := by
      rcases le_total (f n x) c with hv | hv
      · rw [abs_of_nonpos (sub_nonpos.mpr hv)]; simp only [m,min_eq_left hv]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hv)]; simp only [m,min_eq_right hv]; ring
    simp_rw [heq]
    have ha : Integrable (fun x => f n x + c) μ := (hf n).add (integrable_const c)
    rw [integral_sub ha ((hi n).const_mul 2),integral_add (hf n) (integrable_const c),integral_const,integral_const_mul]
    simp
  simp_rw [h1]
  simpa only [show c+c-2*c=0 by ring] using (hm.add_const c).sub (ht.const_mul 2)

/-- A useful event-uniform form of small exceptional cost at positive widths. -/
theorem eventual_bad_budget {f : ℕ → X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ n, Integrable (f n) μ)
    (L1 : Tendsto (fun n => ∫ x, |f n x-c| ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ s : Set X, MeasurableSet s → μ.real s ≤ δ → ∫ x in s, f n x ∂μ ≤ ε := by
  refine ⟨ε/(2*(c+1)), by positivity, ?_⟩
  filter_upwards [L1.eventually_lt_const (half_pos hε)] with n hn
  intro s hs hδ
  have hu : Integrable (fun x => |f n x - c|) μ := ((hf n).sub (integrable_const c)).abs
  have hsc : μ.real s * c ≤ ε/2 := by
    have hm := (le_div_iff₀ (by positivity : 0 < 2*(c+1))).mp hδ
    linarith only [hm, measureReal_nonneg (μ := μ) (s := s)]
  calc (∫ x in s, f n x ∂μ) ≤ ∫ x in s, |f n x - c| + c ∂μ := setIntegral_mono_on (hf n).integrableOn (hu.add (integrable_const c)).integrableOn hs
        fun x _ => by linarith only [le_abs_self (f n x - c)]
    _ = (∫ x in s, |f n x-c| ∂μ) + μ.real s*c := by rw [integral_add hu.integrableOn (integrable_const c),setIntegral_const]; simp
    _ ≤ ε := by linarith only [hn,hsc,setIntegral_le_integral (s := s) hu (ae_of_all μ fun x => abs_nonneg (f n x-c))]

/-- Transverse product test obtained by evaluating the true averaged pair law
on the product of the two intercept slabs. Units: each count divided by `n`,
so a symmetric width-`n` count has mean profile `2 * intensity`. -/
def normProduct (A B : ℕ → X → ℕ) (n : ℕ) (x : X) := (A n x : ℝ) * (B n x : ℝ) / (n:ℝ)^2

private lemma realMeas {f : X → ℕ} (h : Measurable f) : Measurable (fun x => (f x:ℝ)) := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp h
lemma normProduct_measurable {A B : ℕ → X → ℕ} (ha : ∀ n, Measurable (A n)) (hb : ∀ n, Measurable (B n)) (n : ℕ) :
    Measurable (normProduct A B n) := ((realMeas (ha n)).mul (realMeas (hb n))).div_const _

structure Profiles (μ : Measure X) (A B : ℕ → X → ℕ) (a b : ℝ) : Prop where
  hmA : ∀ n, Measurable (A n)
  hmB : ∀ n, Measurable (B n)
  ha : 0 ≤ a
  hb : 0 ≤ b
  limA : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (A n x:ℝ)/n) atTop (𝓝 a)
  limB : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (B n x:ℝ)/n) atTop (𝓝 b)
  mixed : ∀ n > 0, ∫⁻ x, ((A n x:ℝ≥0∞)*(B n x:ℝ≥0∞)) ∂μ = ENNReal.ofReal ((a*b)*(n:ℝ)^2)

variable {A B : ℕ → X → ℕ} {a b : ℝ}

omit [IsProbabilityMeasure μ] in
lemma Profiles.raw_mixed (P : Profiles μ A B a b) {n : ℕ} (hn : 0<n) :
    Integrable (fun x => (A n x:ℝ)*(B n x:ℝ)) μ ∧ (∫ x, (A n x:ℝ)*(B n x:ℝ) ∂μ) = a*b*(n:ℝ)^2 := by
  let p (x : X) := (A n x:ℝ)*(B n x:ℝ)
  have hp : AEStronglyMeasurable p μ := ((realMeas (P.hmA n)).mul (realMeas (P.hmB n))).aestronglyMeasurable
  have hpos : 0 ≤ᵐ[μ] p := ae_of_all _ fun x => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh : (∫⁻ x, ENNReal.ofReal (p x) ∂μ) = ENNReal.ofReal ((a*b)*(n:ℝ)^2) := by
    simpa only [p,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using P.mixed n hn
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hp hpos).mp (hh.trans_ne ENNReal.ofReal_ne_top),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hp,hh,ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg P.ha P.hb) (sq_nonneg _)

omit [IsProbabilityMeasure μ] in
lemma Profiles.integrable_normProduct (P : Profiles μ A B a b) (n : ℕ) : Integrable (normProduct A B n) μ := by
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [show normProduct A B 0 = 0 from funext fun x => by simp [normProduct]]; exact integrable_zero X ℝ μ
  · exact (P.raw_mixed hn).1.div_const _

theorem Profiles.L1 (P : Profiles μ A B a b) : Tendsto (fun n => ∫ x, |normProduct A B n x-a*b| ∂μ) atTop (𝓝 0) := by
  apply L1_of_mass_convergence (mul_nonneg P.ha P.hb) P.integrable_normProduct (fun n x => by unfold normProduct; positivity)
  · filter_upwards [P.limA,P.limB] with x h1 h2
    simpa only [normProduct,pow_two,div_mul_div_comm] using h1.mul h2
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change a*b = ∫ x, (A n x:ℝ)*(B n x:ℝ)/(n:ℝ)^2 ∂μ
    rw [integral_div, (P.raw_mixed hn).2]
    field_simp

omit [IsProbabilityMeasure μ] in
/-- Transfer (uniformly over *all* rare Borel tests) to the actual lattice law.
Its bad set need not be selected on the suspension. A true original strip may
hit a phase boundary: just pass to `n+k` on the phase lift; no conditional-on-phase-0
step and no second moment of either single bin. -/
theorem lattice_bad_budget {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {π : Y → X} (hπ : MeasurePreserving π ν μ) {U V : ℕ → Y → ℕ} (P : Profiles ν U V a b)
    {k : ℕ} (hA : ∀ n y, A n (π y) ≤ U (n+k) y) (hB : ∀ n y, B n (π y) ≤ V (n+k) y)
    (hmA : ∀ n, Measurable (A n)) (hmB : ∀ n, Measurable (B n)) {ε : ℝ} (hε : 0<ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ s : Set X, MeasurableSet s → μ.real s ≤ δ →
      (∫ x in s, (A n x:ℝ)*(B n x:ℝ) ∂μ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨δ,hδ,he⟩ := eventual_bad_budget (mul_nonneg P.ha P.hb) P.integrable_normProduct P.L1 (show 0<ε/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop (0:ℕ),(tendsto_add_atTop_nat k).eventually he] with n hnk hpos hn
  have hden : 0 < ((n+k : ℕ):ℝ)^2 := by positivity
  have hscale : ((n+k:ℕ):ℝ)^2 ≤ 4*(n:ℝ)^2 := by
    have hle : (k:ℝ) ≤ n := by exact_mod_cast hnk
    push_cast; nlinarith only [mul_nonneg (by linarith : 0 ≤ (n:ℝ)-(k:ℝ)) (show 0≤3*(n:ℝ)+(k:ℝ) by positivity)]
  intro s hs hsδ
  let H (y : Y) := (A n (π y):ℝ)*(B n (π y):ℝ)
  have hHg (y : Y) : H y ≤ (U (n+k) y:ℝ)*(V (n+k) y:ℝ) := by dsimp only [H]; exact_mod_cast Nat.mul_le_mul (hA n y) (hB n y)
  have hH : Integrable H ν := (P.raw_mixed (by omega : n+k>0)).1.mono' (((realMeas (hmA n)).comp hπ.measurable).mul ((realMeas (hmB n)).comp hπ.measurable)).aestronglyMeasurable
    (ae_of_all _ (fun y => (Real.norm_of_nonneg (show 0≤H y by unfold H; positivity)).le.trans (hHg y)))
  have hhπ := hπ.restrict_preimage hs
  have hid : (∫ x in s, (A n x:ℝ)*(B n x:ℝ) ∂μ) = ∫ y in π ⁻¹' s, H y ∂ν := by
    have heq := integral_map hhπ.measurable.aemeasurable (μ := ν.restrict (π ⁻¹' s)) (f := fun x => (A n x:ℝ) * (B n x:ℝ)) (((realMeas (hmA n)).mul (realMeas (hmB n))).aestronglyMeasurable)
    rwa [hhπ.map_eq] at heq
  have hraw (y : Y) : (U (n+k) y:ℝ)*(V (n+k) y:ℝ) = ((n+k:ℕ):ℝ)^2*normProduct U V (n+k) y := by unfold normProduct; field_simp
  rw [hid]
  calc (∫ y in π ⁻¹' s, H y ∂ν) ≤ ∫ y in π ⁻¹' s, (U (n+k) y:ℝ)*(V (n+k) y:ℝ) ∂ν :=
        setIntegral_mono_on hH.integrableOn (P.raw_mixed (by omega : n+k>0)).1.integrableOn (hπ.measurable hs) fun y _ => hHg y
    _ = ((n+k:ℕ):ℝ)^2 * ∫ y in π ⁻¹' s, normProduct U V (n+k) y ∂ν := by simp_rw [hraw]; exact integral_const_mul ..
    _ ≤ ((n+k:ℕ):ℝ)^2 * (ε/4) := mul_le_mul_of_nonneg_left (hn (π ⁻¹' s) (hπ.measurable hs) ((hπ.measureReal_preimage hs.nullMeasurableSet).le.trans hsδ)) hden.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hscale hε.le]

/-- Turn the full off-parallel averaged pair law into the precise `mixed` field
above. The clip is CLOSED, matching hits on the lattice including its ties. -/
def slab (A : Type*) (n : ℕ) := (univ : Set A) ×ˢ Icc (-(n:ℝ)) (n:ℝ)

omit [IsProbabilityMeasure μ] in
theorem mixed_of_mean_product {A' B' : Type*} [MeasurableSpace A'] [MeasurableSpace B']
    {K : X → Measure (A' × ℝ)} {L : X → Measure (B' × ℝ)} [∀ x, SFinite (L x)]
    {α : Measure A'} {β : Measure B'} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hm : ∀ s, MeasurableSet s → ∫⁻ x, ((K x).prod (L x)) s ∂μ = ((α.prod volume).prod (β.prod volume)) s)
    (hC : ∀ x n, ((A n x : ℝ≥0∞)) = K x (slab A' n)) (hD : ∀ x n, ((B n x : ℝ≥0∞)) = L x (slab B' n)) (n : ℕ) :
    ∫⁻ x, (A n x:ℝ≥0∞)*(B n x:ℝ≥0∞) ∂μ = ENNReal.ofReal (((2*α.real univ)*(2*β.real univ))*(n:ℝ)^2) := by
  let I := Icc (-(n:ℝ)) (n:ℝ)
  have bm : MeasurableSet ((slab A' n) ×ˢ (slab B' n)) :=
    (MeasurableSet.univ.prod measurableSet_Icc).prod (MeasurableSet.univ.prod measurableSet_Icc)
  have hvol : volume I = ENNReal.ofReal (2*(n:ℝ)) := by rw [Real.volume_Icc]; congr 1; ring
  have h := hm _ bm
  simp only [Measure.prod_prod,slab] at h
  change (∫⁻ x, K x _ * L x _ ∂μ) = α univ*volume I*(β univ*volume I) at h
  simp_rw [hC,hD,slab]; rw [h,hvol]
  calc α univ * ENNReal.ofReal (2*(n:ℝ)) * (β univ * ENNReal.ofReal (2*(n:ℝ)))
      = ENNReal.ofReal (α.real univ) * ENNReal.ofReal (2*(n:ℝ)) * (ENNReal.ofReal (β.real univ) * ENNReal.ofReal (2*(n:ℝ))) := by simp [measureReal_def,measure_ne_top]
    _ = ENNReal.ofReal (α.real univ * (2*(n:ℝ)) * (β.real univ * (2*(n:ℝ)))) := by
      rw [ENNReal.ofReal_mul (show 0≤α.real univ * (2*(n:ℝ)) by positivity), ENNReal.ofReal_mul (measureReal_nonneg (μ := α) (s := univ)), ENNReal.ofReal_mul (measureReal_nonneg (μ := β) (s := univ))]
    _ = _ := congrArg ENNReal.ofReal (by ring)

theorem lattice_rare_cost {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {π : Y → X} (hπ : MeasurePreserving π ν μ) {U V : ℕ → Y → ℕ} (P : Profiles ν U V a b)
    {k : ℕ} (hA : ∀ n y, A n (π y) ≤ U (n+k) y) (hB : ∀ n y, B n (π y) ≤ V (n+k) y)
    (hmA : ∀ n, Measurable (A n)) (hmB : ∀ n, Measurable (B n)) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (hrare : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x in E n, 1+ENNReal.ofReal (normProduct A B (l n) x) ∂μ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ∫ x in E n, normProduct A B (l n) x ∂μ) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc; exact Eventually.of_forall fun n => hc.trans_le (integral_nonneg (fun x => by unfold normProduct; positivity))
    · intro ε hε
      obtain ⟨δ,hδ,hδe⟩ := lattice_bad_budget hπ P hA hB hmA hmB (half_pos hε)
      filter_upwards [hl.eventually hδe, hrare.eventually_lt_const hδ,hl.eventually (eventually_gt_atTop 0)] with n h1 h2 hn
      unfold normProduct; rw [integral_div]
      have hd : 0 < (l n:ℝ)^2 := by positivity
      exact (div_le_iff₀ hd).mpr (h1 _ (hE _) h2.le) |>.trans_lt (half_lt_self hε)
  have hz : Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by simpa [measureReal_def,measure_ne_top] using ENNReal.tendsto_ofReal hrare
  have h2 := hz.add (show Tendsto (fun n => ENNReal.ofReal (∫ x in E n, normProduct A B (l n) x ∂μ)) atTop (𝓝 0) by simpa using ENNReal.tendsto_ofReal ht)
  simp only [add_zero] at h2; apply h2.congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  have hr : Integrable (fun x => (A (l n) x:ℝ)*(B (l n) x:ℝ)) μ := by
    have hm : AEStronglyMeasurable (fun x => (A (l n) x:ℝ)*(B (l n) x:ℝ)) μ := ((realMeas (hmA (l n))).mul (realMeas (hmB (l n)))).aestronglyMeasurable
    apply (hπ.integrable_comp hm).mp
    apply (P.raw_mixed (by omega : l n+k > 0)).1.mono' (hm.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving)
    apply ae_of_all; intro y
    dsimp only [comp_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact_mod_cast Nat.mul_le_mul (hA _ y) (hB _ y)
  rw [lintegral_add_left (f := fun _ => (1:ℝ≥0∞)) measurable_const]
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul]
  exact congrArg (μ (E n) + ·) (ofReal_integral_eq_lintegral_ofReal (hr.div_const ((l n:ℝ)^2)).integrableOn (ae_of_all _ (fun x => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))))

section SlabLimits
private lemma shifted_numerator {U : ℕ → ℕ} {a : ℝ} (hu : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n : ℕ => (U (n+k):ℝ)/n) atTop (𝓝 a) := by
  have h := (hu.comp (tendsto_add_atTop_nat k)).mul ((tendsto_natCast_div_add_atTop (k:ℝ)).inv₀ one_ne_zero)
  simp only [inv_one,mul_one] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change _ / ((n+k:ℕ):ℝ) * ((n:ℝ) / ((n:ℝ) + k))⁻¹ = _
  rw [Nat.cast_add]; field_simp
private lemma shifted_denominator {U : ℕ → ℕ} {a : ℝ} (hu : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun n : ℕ => (U n:ℝ)/(n+k:ℕ)) atTop (𝓝 a) := by
  have h := hu.mul (tendsto_natCast_div_add_atTop (k:ℝ)); rw [mul_one] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (U n:ℝ)/(n:ℝ) * ((n:ℝ)/((n:ℝ)+k)) = _; rw [Nat.cast_add]; field_simp

lemma rate_sandwich {U W : ℕ → ℕ} {a : ℝ} (hlim : Tendsto (fun n : ℕ => (U n:ℝ)/n) atTop (𝓝 a)) {k : ℕ}
    (hi : ∀ n, W n ≤ U (n+k)) (lo : ∀ n, U n ≤ W (n+k)) : Tendsto (fun n : ℕ => (W n:ℝ)/n) atTop (𝓝 a) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shifted_denominator hlim k) ((shifted_numerator hlim k).comp (tendsto_add_atTop_nat k))
  · apply Eventually.of_forall; intro n; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (lo n)) (Nat.cast_nonneg _)
  · apply Eventually.of_forall; intro n; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hi (n+k))) (Nat.cast_nonneg _)

omit [IsProbabilityMeasure μ] in
/-- Recover the original ordinary-width a.s. rate. No a priori identification
of an integer angle law with the angle law on the torus suspension. -/
theorem lattice_rate {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {π : Y → X} (hπ : MeasurePreserving π ν μ)
    {U : ℕ → Y → ℕ} {A : ℕ → X → ℕ} (hA : ∀ n, Measurable (A n)) {a : ℝ}
    (hu : ∀ᵐ y ∂ν, Tendsto (fun n : ℕ => (U n y:ℝ)/n) atTop (𝓝 a)) {k : ℕ}
    (hupper : ∀ n y, A n (π y) ≤ U (n+k) y) (hlower : ∀ n y, U n y ≤ A (n+k) (π y)) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (A n x:ℝ)/n) atTop (𝓝 a) := by
  have hme : MeasurableSet {x | Tendsto (fun n : ℕ => (A n x:ℝ)/n) atTop (𝓝 a)} :=
    measurableSet_tendsto _ (fun n => (realMeas (hA n)).div_const _)
  rw [← hπ.map_eq,ae_map_iff hπ.measurable.aemeasurable hme]
  exact hu.mono fun y h => rate_sandwich h (fun n => hupper n y) (fun n => hlower n y)

lemma rare_measures {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (he : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) := by
  let f (n : ℕ) := (E n).indicator (fun _ : X => (1:ℝ))
  have ht : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ _, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun n => (measurable_const.indicator (hE n)).aestronglyMeasurable) (integrable_const 1)
    · intro n; apply ae_of_all; intro x; by_cases hx : x ∈ E n <;> simp [hx]
    · filter_upwards [he] with x hx
      apply tendsto_const_nhds.congr'; filter_upwards [hx] with n hn; simp [hn]
  simpa [f,integral_indicator (hE _)] using ht

/-- Baseline cut tests for the same widths `2*n+2` and half-width `n+1`.
The lower bounds use two *individual* positive bins, not a diffuse direction aggregate. -/
def Good (A B : ℕ → X → ℕ) (a Λ : ℝ) (n : ℕ) (x : X) : Prop :=
    a*((2*n+2:ℕ):ℝ) ≤ A (2*n+2) x ∧ (A (2*n+2) x:ℝ) ≤ Λ*((2*n+2:ℕ):ℝ) ∧
    a*((2*n+2:ℕ):ℝ) ≤ B (2*n+2) x ∧ (B (2*n+2) x:ℝ) ≤ Λ*((2*n+2:ℕ):ℝ) ∧
    (a/4)*((2*n+2:ℕ):ℝ) ≤ A (n+1) x

omit [IsProbabilityMeasure μ] in
theorem eventual_good {C D : ℕ → X → ℕ} {u v : ℝ} (a Λ : ℝ) (hu : a < u) (hv : a < v) (hu' : u < Λ) (hv' : v < Λ) (_ha : 0 ≤ a)
    (hC : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (C n x:ℝ)/n) atTop (𝓝 u)) (hD : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (D n x:ℝ)/n) atTop (𝓝 v)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, Good C D a Λ n x := by
  filter_upwards [hC,hD] with x hc hd
  have h1 : ∀ᶠ n : ℕ in atTop, a*(n:ℝ) ≤ C n x ∧ (C n x:ℝ) ≤ Λ*n ∧ a*(n:ℝ) ≤ D n x ∧ (D n x:ℝ) ≤ Λ*n := by
    filter_upwards [hc.eventually_const_lt hu, hc.eventually_lt_const hu',hd.eventually_const_lt hv,hd.eventually_lt_const hv',eventually_gt_atTop 0] with n hc' hc'' hd' hd'' hn
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨((lt_div_iff₀ hp).mp hc').le,((div_lt_iff₀ hp).mp hc'').le,((lt_div_iff₀ hp).mp hd').le,((div_lt_iff₀ hp).mp hd'').le⟩
  have hw : Tendsto (fun n : ℕ => 2*n+2) atTop atTop := tendsto_atTop_mono (fun n => show n≤2*n+2 by omega) tendsto_id
  filter_upwards [hw.eventually h1,(tendsto_add_atTop_nat 1).eventually h1] with n hn hh
  have hhalf := hh.1
  change a*((n+1:ℕ):ℝ) ≤ C (n+1) x at hhalf
  refine ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,?_⟩
  push_cast at *; nlinarith only [hhalf, mul_nonneg _ha (Nat.cast_nonneg (α := ℝ) n), _ha]

lemma measurableSet_good {C D : ℕ → X → ℕ} (hC : ∀ n, Measurable (C n)) (hD : ∀ n, Measurable (D n)) (a Λ : ℝ) (n : ℕ) : MeasurableSet {x | Good C D a Λ n x} :=
  (measurableSet_le measurable_const (realMeas (hC _))).inter ((measurableSet_le (realMeas (hC _)) measurable_const).inter ((measurableSet_le measurable_const (realMeas (hD _))).inter ((measurableSet_le (realMeas (hD _)) measurable_const).inter (measurableSet_le measurable_const (realMeas (hC _))))))

/-- The two stochastic inputs to the two-color spatial cut: a common
positive narrow- and half-strip lower envelope with arbitrarily high probability,
and negligible **weighted**, not only unweighted, cost on every moving rare set. -/
theorem cross_cut_inputs {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {π : Y → X} (hπ : MeasurePreserving π ν μ) {U V : ℕ → Y → ℕ} (P : Profiles ν U V a b)
    (ha : 0<a) (hb : 0<b) {k : ℕ} (hA : ∀ n y, A n (π y) ≤ U (n+k) y) (hB : ∀ n y, B n (π y) ≤ V (n+k) y)
    (hA' : ∀ n y, U n y ≤ A (n+k) (π y)) (hB' : ∀ n y, V n y ≤ B (n+k) (π y))
    (hmA : ∀ n, Measurable (A n)) (hmB : ∀ n, Measurable (B n)) :
    ∃ (c Λ : ℝ), 0 < c ∧ 0 < Λ ∧ Tendsto (fun n => μ.real {x | ¬ Good A B c Λ n x}) atTop (𝓝 0) ∧
    ∀ E : ℕ → Set X, (∀ n, MeasurableSet (E n)) → Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ x in E n, 1+ENNReal.ofReal (normProduct A B (2*n+2) x) ∂μ) atTop (𝓝 0) := by
  let c := min a b / 2
  let Λ := max a b + 1
  have hc : 0<c := half_pos (lt_min ha hb)
  have h₁ := half_lt_self (lt_min ha hb)
  have hu : a < Λ := lt_of_le_of_lt (le_max_left ..) (lt_add_one _)
  have hv : b < Λ := lt_of_le_of_lt (le_max_right ..) (lt_add_one _)
  refine ⟨c,Λ,hc,ha.trans hu,?_,?_⟩
  · have he := eventual_good c Λ (h₁.trans_le (min_le_left ..)) (h₁.trans_le (min_le_right ..)) hu hv hc.le
      (lattice_rate hπ hmA P.limA hA hA') (lattice_rate hπ hmB P.limB hB hB')
    exact rare_measures (fun n => (measurableSet_good hmA hmB c Λ n).compl) (he.mono fun x hx => hx.mono fun _ hn => not_not_intro hn)
  · exact fun E hE hrare => lattice_rare_cost hπ P hA hB hmA hmB (tendsto_atTop_mono (fun n => show n≤2*n+2 by omega) tendsto_id) hE hrare

end SlabLimits

#print axioms L1_of_mass_convergence
#print axioms eventual_bad_budget
#print axioms lattice_bad_budget
#print axioms lattice_rate
#print axioms cross_cut_inputs
#print axioms mixed_of_mean_product
end E101CrossUI24
