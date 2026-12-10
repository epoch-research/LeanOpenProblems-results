import Submission.Scratch.RelativeStable21

/-!
# Passing exact velocity rows to rank-normalized macroscopic windows

At a genuine fourfold the ordinate increments `t * u i + v i` agree with an
affine function of the four slopes. Replacing rescaled observation time `t`
by a macroscopic site coordinate `T` changes their minors by `O(|t - T|)`.
Small exceptional sets of lines can be removed at fixed local observation
radius: one such line's visibility probability over a normalized square is
`O(1/R)`, uniformly in its intercept. Stable convergence over the unchanged
base, rather than continuity of the base-dependent edge enumeration, passes
the resulting countable family of local row tests to the limit.
-/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace E101MacroRow1

abbrev Vec4 := Fin 4 → ℝ
abbrev Plane := ℝ × ℝ

def AffineIn (m w : Vec4) := ∃ a b : ℝ, ∀ i, w i = a + b * m i

def minor (m w : Vec4) (i : Fin 4) : ℝ :=
  (m 1 - m 0) * (w i - w 0) - (m i - m 0) * (w 1 - w 0)

theorem affine_iff_minors {m w : Vec4} (h : m 1 ≠ m 0) :
    AffineIn m w ↔ ∀ i, minor m w i = 0 := by
  constructor
  · rintro ⟨a,b,hw⟩ i
    simp only [minor,hw]; ring
  · intro hw
    let b := (w 1-w 0)/(m 1-m 0)
    refine ⟨w 0 - b*m 0,b,?_⟩
    intro i
    specialize hw i
    dsimp [minor] at hw
    dsimp [b]; field_simp [sub_ne_zero.mpr h]; linarith only [hw]

/-- The estimate (not its converse) is also valid if slopes within the input pair coincide. -/
theorem minor_clock_error {m u v : Vec4} {s t M C : ℝ} (hm : ∀ i, |m i| ≤ M)
    (hu : ∀ i, |u i| ≤ C) (h : AffineIn m (fun i => s*u i+v i)) (i : Fin 4) :
    |minor m (fun j => t*u j+v j) i| ≤ (8*M*C)*|t-s| := by
  have hmin : minor m (fun j => s*u j+v j) i = 0 := by
    obtain ⟨a,b,h⟩ := h
    simp only [minor,h]; ring
  have he : minor m (fun j => t*u j+v j) i = (t-s)*minor m u i := by
    dsimp [minor] at *; linear_combination hmin
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 0)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hu 0)
  have dm (j k) : |m j-m k| ≤ 2*M := (abs_sub _ _).trans (by linarith [hm j,hm k])
  have du (j k) : |u j-u k| ≤ 2*C := (abs_sub _ _).trans (by linarith [hu j,hu k])
  have hm' : |minor m u i| ≤ 8*M*C := calc
    _ ≤ |(m 1-m 0)*(u i-u 0)|+|(m i-m 0)*(u 1-u 0)| := abs_sub _ _
    _ ≤ (2*M)*(2*C)+(2*M)*(2*C) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (dm ..) (du ..) (abs_nonneg _) (by positivity))
        (mul_le_mul (dm ..) (du ..) (abs_nonneg _) (by positivity))
    _ = _ := by ring
  rw [he,abs_mul,mul_comm (8*M*C)]
  exact mul_le_mul_of_nonneg_left hm' (abs_nonneg _)

/-- A strip swept out by a true bad line in macroscopic observation coordinates. -/
def tube (C R W m b : ℝ) : Set Plane :=
  {z | z.1 ∈ Icc (-C) C ∧ |R * (z.2 - m*z.1) - b| ≤ W}

theorem measurableSet_tube (C R W m b : ℝ) : MeasurableSet (tube C R W m b) := by
  apply MeasurableSet.inter (measurable_fst measurableSet_Icc)
  exact measurableSet_le (f := fun z : Plane => |R*(z.2-m*z.1)-b|) (by fun_prop) measurable_const

theorem tube_volume {C R W : ℝ} (m b : ℝ) (_hc : 0 ≤ C) (hr : 0 < R) (hw : 0 ≤ W) :
    volume (tube C R W m b) = ENNReal.ofReal (4*C*W/R) := by
  classical
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (measurableSet_tube ..)]
  have hs : (fun x => volume (Prod.mk x ⁻¹' tube C R W m b)) =
      (Icc (-C) C).indicator (fun _ => ENNReal.ofReal (2*W/R)) := by
    funext x
    by_cases h : x ∈ Icc (-C) C
    · rw [Set.indicator_of_mem h]
      have heq : Prod.mk x ⁻¹' tube C R W m b = Icc ((b-W)/R+m*x) ((b+W)/R+m*x) := by
        ext y
        change (x ∈ Icc (-C) C ∧ |R*(y-m*x)-b| ≤ W) ↔ _
        rw [and_iff_right h, abs_le]; change _ ↔ _ ∧ _
        constructor
        · rintro ⟨h₁,h₂⟩; constructor
          · apply (le_sub_iff_add_le.mp _); apply (div_le_iff₀ hr).mpr; linarith only [h₁]
          · apply (sub_le_iff_le_add.mp _); apply (le_div_iff₀ hr).mpr; linarith only [h₂]
        · rintro ⟨h₁,h₂⟩
          have h₃ := (div_le_iff₀ hr).mp (le_sub_iff_add_le.mpr h₁)
          have h₄ := (le_div_iff₀ hr).mp (sub_le_iff_le_add.mpr h₂)
          constructor <;> linarith only [h₃,h₄]
      rw [heq,Real.volume_Icc]; congr 1; ring
    · have : Prod.mk x ⁻¹' tube C R W m b = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr; intro y hy; exact h hy.1
      rw [this,measure_empty,Set.indicator_of_notMem h]
  rw [hs,lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem badTube_volume {ι : Type*} (B : Finset ι) (m b : ι → ℝ) {C R W : ℝ}
    (hc : 0 ≤ C) (hr : 0 < R) (hw : 0 ≤ W) :
    volume.real (⋃ i ∈ B, tube C R W (m i) (b i)) ≤ (B.card:ℝ)*(4*C*W/R) := calc
  _ ≤ ∑ i ∈ B, volume.real (tube C R W (m i) (b i)) := measureReal_biUnion_finset_le B _
  _ = _ := by simp [Measure.real, tube_volume _ _ hc hr hw, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*C*W/R)]

/-- A root `z` whose nearby site `c` sees a bounded physical patch meeting a line
in the exceptional roster belongs to one of our tubes. In particular `c` may be
`floor(Rz)`; we do not require uniform origins or absence of boundary ties. -/
theorem mem_tube_of_hit {z c p : Plane} {C R H M J m b : ℝ}
    (hz : z.1 ∈ Icc (-C) C) (hcx : |c.1 - R*z.1| ≤ J) (hcy : |c.2 - R*z.2| ≤ J)
    (hpx : |p.1-c.1| ≤ H) (hpy : |p.2-c.2| ≤ H) (hm : |m| ≤ M) (h : p.2=m*p.1+b) :
    z ∈ tube C R ((1+M)*(H+J)) m b := by
  refine ⟨hz,?_⟩
  have h1 : |p.1-R*z.1| ≤ H+J := calc
    _ = |(p.1-c.1)+(c.1-R*z.1)| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hpx hcx)
  have h2 : |p.2-R*z.2| ≤ H+J := calc
    _ = |(p.2-c.2)+(c.2-R*z.2)| := by ring_nf
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hpy hcy)
  have he : R*(z.2-m*z.1)-b = m*(p.1-R*z.1) - (p.2-R*z.2) := by rw [h]; ring
  rw [he]
  calc
    _ ≤ |m| * |p.1-R*z.1| + |p.2-R*z.2| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ M*(H+J)+(H+J) := add_le_add (mul_le_mul hm h1 (abs_nonneg _) ((abs_nonneg _).trans hm)) h2
    _ = _ := by ring



/-- The source bad event, allowing the finite roster to depend on the sampled
original arrangement. Removed labels need not be chosen equivariantly. -/
def badField {Ω I : Type*} (B : Ω → Finset I) (m b : Ω → I → ℝ) (C R W : ℝ) : Set (Ω × Plane) :=
  {p | ∃ i ∈ B p.1, p.2 ∈ tube C R W (m p.1 i) (b p.1 i)}

theorem measurableSet_badField {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (B : Ω → Finset I) (m b : Ω → I → ℝ) {C R W : ℝ}
    (hB : ∀ i, MeasurableSet {ω | i ∈ B ω})
    (hm : ∀ i, Measurable fun ω => m ω i) (hb : ∀ i, Measurable fun ω => b ω i) :
    MeasurableSet (badField B m b C R W) := by
  rw [badField,show {p : Ω × Plane | ∃ i ∈ B p.1, p.2 ∈ tube C R W (m p.1 i) (b p.1 i)} =
       ⋃ i, ({p : Ω × Plane | i ∈ B p.1} ∩ {p | p.2 ∈ tube C R W (m p.1 i) (b p.1 i)}) by aesop]
  refine MeasurableSet.iUnion fun i => (measurable_fst (hB i)).inter ?_
  apply MeasurableSet.inter (measurable_fst.comp measurable_snd measurableSet_Icc)
  apply measurableSet_le (f := fun p : Ω × Plane => |R * (p.2.2 - m p.1 i * p.2.1) - b p.1 i|) _ measurable_const
  fun_prop

/-- Uniform conditional estimate for variable rosters. The site law `ν` may be
normalized Lebesgue on any measurable bounded macroscopic domain of positive
area (then `D` is its reciprocal area). -/
theorem badField_mass {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Plane) [SFinite ν]
    (B : Ω → Finset I) (m b : Ω → I → ℝ) {D C R W δ : ℝ}
    (hD : 0 ≤ D) (hν : ν ≤ ENNReal.ofReal D • volume)
    (hc : 0 ≤ C) (hr : 0 < R) (hw : 0 ≤ W)
    (hB : ∀ i, MeasurableSet {ω | i ∈ B ω}) (hm : ∀ i, Measurable fun ω => m ω i)
    (hb : ∀ i, Measurable fun ω => b ω i) (hδ : ∀ᵐ ω ∂P, ((B ω).card:ℝ) ≤ δ*R) :
    (P.prod ν) (badField B m b C R W) ≤ ENNReal.ofReal (4*D*C*W*δ) := by
  classical
  rw [Measure.prod_apply (measurableSet_badField _ _ _ hB hm hb)]
  calc
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (4*D*C*W*δ) ∂P := by
      apply lintegral_mono_ae; filter_upwards [hδ] with ω hk
      have he : Prod.mk ω ⁻¹' badField B m b C R W =
          ⋃ i ∈ B ω, tube C R W (m ω i) (b ω i) := by ext z; simp [badField]
      rw [he]
      calc
        _ ≤ ENNReal.ofReal D * volume (⋃ i ∈ B ω, tube C R W (m ω i) (b ω i)) :=
          hν _
        _ ≤ ENNReal.ofReal D * ∑ i ∈ B ω, volume (tube C R W (m ω i) (b ω i)) :=
          mul_le_mul_right (measure_biUnion_finset_le ..) _
        _ = ENNReal.ofReal (D * ((B ω).card * (4*C*W/R))) := by
          simp only [tube_volume _ _ hc hr hw,Finset.sum_const,nsmul_eq_mul,
            ENNReal.ofReal_mul hD,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (B ω).card),
            ENNReal.ofReal_natCast]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ D * ((δ*R) * (4*C*W/R)) := by gcongr
            _ = _ := by field_simp
    _ = _ := by simp

/-- An interior macro site sees only lines from the centered intercept slab. -/
theorem intercept_in_slab {z c p : Plane} {R H M J m b : ℝ}
    (hr : 0 < R) (hcx : |c.1 - R*z.1| ≤ J) (hcy : |c.2 - R*z.2| ≤ J)
    (hpx : |p.1-c.1| ≤ H) (hpy : |p.2-c.2| ≤ H) (hm : |m| ≤ M) (h : p.2=m*p.1+b)
    (hin : |z.2|+M*|z.1| ≤ 1-(1+M)*(H+J)/R) : |b| ≤ R := by
  have hM := (abs_nonneg m).trans hm
  have ht := (mem_tube_of_hit (C := |z.1|) ⟨neg_abs_le _,le_abs_self _⟩ hcx hcy hpx hpy hm h).2
  calc
    |b| = |R * (z.2-m*z.1) - (R*(z.2-m*z.1)-b)| := by ring_nf
    _ ≤ |R * (z.2-m*z.1)| + |R*(z.2-m*z.1)-b| := abs_sub _ _
    _ ≤ R*(|z.2|+M*|z.1|)+(1+M)*(H+J) := by
      rw [abs_mul,abs_of_pos hr]; apply add_le_add _ ht
      exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (by rw [abs_mul]; gcongr)) hr.le
    _ ≤ R*(1-(1+M)*(H+J)/R)+(1+M)*(H+J) := by gcongr
    _ = R := by field_simp; ring

section Transfer
variable {X K ι : Type*} [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K]
  [MeasurableSpace K] [BorelSpace K] {l : Filter ι} [l.NeBot]
  {p : ι → ProbabilityMeasure (X × K)} {μ : ProbabilityMeasure (X × K)} {P : ProbabilityMeasure X}

/-- In the fixed-base compactness theorem, bounded local tests that become small
outside sets of vanishing probability vanish a.e. at the limit. -/
theorem ae_zero_of_bad {f : X × K → ℝ} {s : ι → Set (X × K)} {a : ι → ℝ}
    (hp : Tendsto p l (𝓝 μ)) (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P)
    (hf : Measurable f) (hfc : ∀ x, Continuous fun k => f (x,k))
    (h0 : 0 ≤ f) (h1 : ∀ z, f z ≤ 1)
    (hs : ∀ i, MeasurableSet (s i))
    (hz : Tendsto (fun i => (p i : Measure (X × K)).real (s i)) l (𝓝 0))
    (ha : Tendsto a l (𝓝 0)) (ha0 : ∀ i, 0 ≤ a i)
    (hb : ∀ᶠ i in l, ∀ᵐ z ∂(p i : Measure (X × K)), z ∉ s i → f z ≤ a i) :
    f =ᵐ[(μ : Measure (X × K))] 0 := by
  classical
  have hfi (ν : ProbabilityMeasure (X × K)) : Integrable f (ν : Measure _) :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable <| ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (h0 z)] using h1 z
  apply (integral_eq_zero_iff_of_nonneg h0 (hfi μ)).mp
  apply tendsto_nhds_unique
    (E101Relative.tendsto_integral_of_fiber_continuous hp hP (f := f)
      (fun k => (hf.comp measurable_prodMk_right).aemeasurable) (ae_of_all _ hfc)
      (integrable_const (1:ℝ)) (ae_of_all _ fun x k => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (h0 (x,k))] using h1 (x,k)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i => a i+(p i : Measure _).real (s i)) l (𝓝 0) from
      by simpa only [add_zero] using ha.add hz) (Eventually.of_forall fun i => integral_nonneg h0)
  filter_upwards [hb] with i hi
  have hi' : Integrable ((s i).indicator (1 : X × K → ℝ)) (p i : Measure _) :=
    (integrable_const 1).indicator (hs i)
  calc
    _ ≤ ∫ z, (a i + ((s i).indicator (1 : X × K → ℝ)) z) ∂(p i : Measure _) := by
      apply integral_mono_ae (hfi _) ((integrable_const _).add hi')
      filter_upwards [hi] with z hz
      by_cases h : z ∈ s i
      · simp [h]; linarith only [h1 z,ha0 i]
      · simpa only [Pi.add_apply,Set.indicator_of_notMem h,add_zero] using hz h
    _ = _ := by rw [integral_add (integrable_const _) hi',integral_indicator_one (hs i)]; simp

variable {Y : Type*} [MeasurableSpace Y]

/-- One can bound the exceptions before rerooting. No measurability or small
image assumption for the projection of the exceptional set is necessary. -/
theorem ae_zero_of_reroot {f : X × K → ℝ} {s : ι → Set Y} {a : ι → ℝ}
    {Q : ι → ProbabilityMeasure Y} {reroot : ι → Y → X × K}
    (hp : Tendsto p l (𝓝 μ)) (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P)
    (hm : ∀ i, MeasurePreserving (reroot i) (Q i : Measure _) (p i : Measure _))
    (hf : Measurable f) (hfc : ∀ x, Continuous fun k => f (x,k))
    (h0 : 0 ≤ f) (h1 : ∀ z, f z ≤ 1)
    (hz : Tendsto (fun i => (Q i : Measure _).real (s i)) l (𝓝 0))
    (ha : Tendsto a l (𝓝 0)) (ha0 : ∀ i, 0 ≤ a i)
    (hb : ∀ᶠ i in l, ∀ᵐ y ∂(Q i : Measure _), y ∉ s i → f (reroot i y) ≤ a i) :
    f =ᵐ[(μ : Measure (X × K))] 0 := by
  let bad i := {z | a i < f z}
  have hbad i : MeasurableSet (bad i) := measurableSet_lt measurable_const hf
  apply ae_zero_of_bad hp hP hf hfc h0 h1 hbad _ ha ha0
    (Eventually.of_forall fun i => ae_of_all _ fun z h => le_of_not_gt h)
  apply squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) _ hz
  filter_upwards [hb] with i hi
  rw [← (hm i).map_eq, map_measureReal_apply (hm i).measurable (hbad i)]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hi] with y hy h
  exact of_not_not (fun h' => not_lt_of_ge (hy h') h)

variable {E : Type*} [Countable E]

/-- Lattice/continuous-observer neutral interface: test a countable local event family
`vis j e` (events observable inside a fixed window), with no continuity on layouts or
label reindexing, nor convergence of the random number of events required. -/
theorem ae_affine_local {m : E → Fin 4 → X → ℝ} {u v : E → Fin 4 → X × K → ℝ}
    {T : K → ℝ} {M C : ℝ} (hp : Tendsto p l (𝓝 μ))
    (hP : ∀ n, (p n).map measurable_fst.aemeasurable = P)
    (hvmeas : ∀ e i, Measurable (v e i)) (humeas : ∀ e i, Measurable (u e i))
    (hmmeas : ∀ e i, Measurable (m e i)) (hTc : Continuous T)
    (hvc : ∀ e i x, Continuous fun k => v e i (x,k))
    (huc : ∀ e i x, Continuous fun k => u e i (x,k))
    {Q : ι → ProbabilityMeasure Y} {reroot : ι → Y → X × K}
    (hroot : ∀ n, MeasurePreserving (reroot n) (Q n : Measure _) (p n : Measure _))
    (vis : ℕ → E → Set X) (hvis : ∀ J e, MeasurableSet (vis J e))
    (hM : ∀ J e x, x ∈ vis J e → ∀ i, |m e i x| ≤ M)
    (hC : ∀ e i z, |u e i z| ≤ C)
    (hmsep : ∀ J e x, x ∈ vis J e → m e 1 x ≠ m e 0 x)
    (clock : ∀ J e, ∃ (B : ι → Set Y) (a : ι → ℝ),
      Tendsto (fun n => (Q n : Measure _).real (B n)) l (𝓝 0) ∧
      Tendsto a l (𝓝 0) ∧ (∀ n, 0 ≤ a n) ∧
      ∀ᶠ n in l, ∀ᵐ y ∂(Q n : Measure _), let z := reroot n y; z.1 ∈ vis J e → y ∉ B n →
        ∃ s : ℝ, |T z.2 - s| ≤ a n ∧ AffineIn (fun i => m e i z.1) (fun i => s*u e i z+v e i z)) :
    ∀ᵐ z ∂(μ : Measure _), ∀ J e, z.1 ∈ vis J e →
      AffineIn (fun i => m e i z.1) (fun i => T z.2*u e i z+v e i z) := by
  classical
  apply ae_all_iff.mpr; intro J; apply ae_all_iff.mpr; intro e
  obtain ⟨B,a,hz,ha,ha0,hraw⟩ := clock J e
  let r (i : Fin 4) (z : X × K) :=
    minor (fun j => m e j z.1) (fun j => T z.2*u e j z+v e j z) i
  let f (i : Fin 4) (z : X × K) :=
    if z.1 ∈ vis J e then min 1 |r i z| else 0
  have hr (i : Fin 4) : Measurable (r i) := by dsimp [r,minor]; fun_prop
  have hrc (i : Fin 4) (x : X) : Continuous fun k => r i (x,k) := by
    have hc (j) := (hTc.mul (huc e j x)).add (hvc e j x)
    exact ((continuous_const (y := m e 1 x - m e 0 x)).mul ((hc i).sub (hc 0))).sub
      ((continuous_const (y := m e i x - m e 0 x)).mul ((hc 1).sub (hc 0)))
  have hf (i : Fin 4) : Measurable (f i) :=
    Measurable.ite (measurable_fst (hvis J e)) (measurable_const.min (hr i).abs) measurable_const
  have hfc (i : Fin 4) (x : X) : Continuous fun k => f i (x,k) := by
    by_cases h : x ∈ vis J e
    · simpa only [f,h,if_true] using (continuous_const.min (hrc i x).abs : Continuous _)
    · simpa only [f,h,if_false] using (continuous_const : Continuous (fun _ : K => (0:ℝ)))
  have h0 i : 0 ≤ f i := fun z => by dsimp [f]; split <;> positivity
  have h1 i z : f i z ≤ 1 := by dsimp [f]; split <;> simp
  have hb (i : Fin 4) : ∀ᶠ n in l, ∀ᵐ y ∂(Q n : Measure _), y ∉ B n → f i (reroot n y) ≤
      max 0 (8*M*C) * a n := by
    filter_upwards [hraw] with n hn; filter_upwards [hn] with y hh
    let z := reroot n y
    intro hzb
    change f i z ≤ _
    by_cases hvis' : z.1 ∈ vis J e
    · obtain ⟨s,hs,hrow⟩ := hh hvis' hzb
      dsimp only [f]; rw [if_pos hvis']
      apply (min_le_right ..).trans
      apply (minor_clock_error (hM J e z.1 hvis') (fun j => hC e j z) hrow i).trans
      exact mul_le_mul (le_max_right ..) hs (abs_nonneg _) (le_max_left ..)
    · simp only [f,if_neg hvis']; exact mul_nonneg (le_max_left ..) (ha0 _)
  have hsmall i := ae_zero_of_reroot hp hP hroot (hf i) (hfc i) (h0 i) (h1 i) hz
    (show Tendsto (fun n => max 0 (8*M*C)*a n) l (𝓝 0) from by
      simpa only [mul_zero] using ha.const_mul (max 0 (8*M*C)))
    (fun n => mul_nonneg (le_max_left ..) (ha0 n)) (hb i)
  filter_upwards [ae_all_iff.mpr hsmall] with z hz
  intro he; apply (affine_iff_minors (hmsep J e z.1 he)).mpr
  intro i
  have hi : min 1 |r i z| = 0 := by simpa only [f,he,if_true,Pi.zero_apply] using hz i
  have : |r i z| ≤ 0 := by
    by_contra! h
    have hp : (0:ℝ) < min 1 |r i z| := lt_min one_pos h
    linarith
  exact abs_nonpos_iff.mp this

end Transfer


/-- Cutting off a strip of vanishing macroscopic width along the boundary of an
open observation region costs `o(1)` in probability. -/
theorem nearBoundary_mass {Ω ι : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {l : Filter ι} [l.IsCountablyGenerated] (f : Ω → ℝ) (hf : Measurable f)
    (hin : ∀ᵐ z ∂ρ, f z < 1) {a : ι → ℝ} (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun n => ρ.real {z | 1-a n < f z}) l (𝓝 0) := by
  classical
  let S n := {z | 1 - a n < f z}
  have hS n : MeasurableSet (S n) := measurableSet_lt measurable_const hf
  let F n := (S n).indicator (1 : Ω → ℝ)
  have hmeas n : AEStronglyMeasurable (F n) ρ := (measurable_const.indicator (hS n)).aestronglyMeasurable
  have hlim : ∀ᵐ z ∂ρ, Tendsto (fun n => F n z) l (𝓝 0) := by
    filter_upwards [hin] with z hz
    apply tendsto_const_nhds.congr'
    have hlim' : Tendsto (fun n => 1-a n) l (𝓝 1) := by simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub ha
    filter_upwards [hlim'.eventually_const_lt hz] with n hn
    exact (Set.indicator_of_notMem (show z ∉ S n from not_lt_of_ge hn.le) _).symm
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := ρ) (F := F) (f := fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (Eventually.of_forall hmeas) (Eventually.of_forall fun n => ae_of_all _ fun z => by
      by_cases h : z ∈ S n <;> simp [F,h]) (integrable_const _) hlim
  simpa only [F, integral_indicator_one (hS _), integral_zero] using hh

section Geometry
variable {Ω E I ι X K : Type*} [MeasurableSpace Ω] [Countable I] [Countable E]
  [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
  {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
  {p : ι → ProbabilityMeasure (X × K)} {μ : ProbabilityMeasure (X × K)} {P : ProbabilityMeasure X}

/-- End-to-end local row closure: draw a sample and a bounded-density macroscopic site
independently; the layout is subsequently rerooted and can have arbitrary dependence
on both. The exact velocity row is needed only when ALL its lines lie in the old
intercept slab `|b| ≤ R` and none lie in the exceptional roster. No global straightness
of (slope, rescaled velocity) is inferred or assumed. The optional unit-cell observer
rounding error is included in each local observation radius `H j`.
-/
theorem ae_affine_of_strip_rows {m : E → Fin 4 → X → ℝ} {u v : E → Fin 4 → X × K → ℝ}
    {T : K → ℝ} {M U D A : ℝ} {R δ : ι → ℝ}
    (hp : Tendsto p l (𝓝 μ)) (hP : ∀ n, (p n).map measurable_fst.aemeasurable = P)
    (hvmeas : ∀ e i, Measurable (v e i)) (humeas : ∀ e i, Measurable (u e i))
    (hmmeas : ∀ e i, Measurable (m e i)) (hTc : Continuous T)
    (hvc : ∀ e i x, Continuous fun k => v e i (x,k))
    (huc : ∀ e i x, Continuous fun k => u e i (x,k))
    (vis : ℕ → E → Set X) (hvis : ∀ J e, MeasurableSet (vis J e))
    (hM : ∀ J e x, x ∈ vis J e → ∀ i, |m e i x| ≤ M)
    (hU : ∀ e i z, |u e i z| ≤ U)
    (hmsep : ∀ J e x, x ∈ vis J e → m e 1 x ≠ m e 0 x)
    (Ωlaw : Measure Ω) [IsProbabilityMeasure Ωlaw] (site : Measure Plane) [IsProbabilityMeasure site]
    (hsite : site ≤ ENNReal.ofReal D • volume) (hD : 0 ≤ D) (hA : 0 ≤ A) (hM' : 0 ≤ M)
    (hdom : ∀ᵐ z ∂site, |z.2|+M*|z.1| < 1 ∧ z.1 ∈ Icc (-A) A)
    (hR : ∀ n, 0 < R n) (hRlarge : Tendsto R l atTop)
    (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ l (𝓝 0))
    (reroot : ι → Ω × Plane → X × K)
    (hroot : ∀ n, MeasurePreserving (reroot n) (Ωlaw.prod site) (p n : Measure _))
    (hone : ∀ n, ∀ᵐ y ∂Ωlaw.prod site, T (reroot n y).2 = y.2.1)
    (oldM oldB : Ω → I → ℝ) (exc : ι → Ω → Finset I)
    (hme : ∀ i, Measurable fun ω => oldM ω i) (hbe : ∀ i, Measurable fun ω => oldB ω i)
    (hxe : ∀ n i, MeasurableSet {ω | i ∈ exc n ω})
    (hcount : ∀ n, ∀ᵐ ω ∂Ωlaw, ((exc n ω).card:ℝ) ≤ δ n * R n)
    (H : ℕ → ℝ) (hH : ∀ J, 0 ≤ H J)
    (hrows : ∀ J e, ∀ᶠ n in l, ∀ᵐ y ∂Ωlaw.prod site, let z := reroot n y; z.1 ∈ vis J e →
      ∃ (old : Fin 4 → I) (q : Plane),
        |q.1-R n*y.2.1| ≤ H J ∧ |q.2-R n*y.2.2| ≤ H J ∧
        (∀ i, q.2 = oldM y.1 (old i)*q.1 + oldB y.1 (old i)) ∧
        (∀ i, |oldM y.1 (old i)| ≤ M) ∧
        ((∀ i, |oldB y.1 (old i)| ≤ R n ∧ old i ∉ exc n y.1) →
          AffineIn (fun i => m e i z.1) (fun i => q.1/R n * u e i z + v e i z))) :
    ∀ᵐ z ∂(μ : Measure _), ∀ J e, z.1 ∈ vis J e →
      AffineIn (fun i => m e i z.1) (fun i => T z.2*u e i z+v e i z) := by
  classical
  let ρ : Measure (Ω × Plane) := Ωlaw.prod site
  let Q : ι → ProbabilityMeasure (Ω × Plane) := fun _ => ⟨ρ,by dsimp [ρ]; infer_instance⟩
  apply ae_affine_local hp hP hvmeas humeas hmmeas hTc hvc huc (Q := Q) hroot vis hvis hM hU hmsep
  intro J e
  let W := (1+M)*H J
  have hW : 0 ≤ W := mul_nonneg (by linarith) (hH _)
  let B n := badField (exc n) oldM oldB A (R n) W
  let F (y : Ω × Plane) := |y.2.2|+M*|y.2.1|
  let Z (n : ι) := {y : Ω × Plane | 1-W/R n < F y}
  have hmF : Measurable F := by dsimp [F]; fun_prop
  have hdin := (Measure.quasiMeasurePreserving_snd (μ := Ωlaw) (ν := site)).ae hdom
  have hbound := nearBoundary_mass ρ F hmF (hdin.mono fun _ h => h.1) (hRlarge.const_div_atTop W)
  have pB (n) : ρ.real (B n) ≤ (4*D*A*W)*δ n := calc
    _ ≤ (ENNReal.ofReal (4*D*A*W*δ n)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (badField_mass Ωlaw site (exc n) oldM oldB hD hsite hA (hR n) hW (hxe n) hme hbe (hcount n))
    _ = _ := ENNReal.toReal_ofReal (by have := hδ n; positivity)
  refine ⟨fun n => B n ∪ Z n,fun n => H J/R n,?_,hRlarge.const_div_atTop _,fun n => div_nonneg (hH _) (hR _).le,?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
      (show Tendsto (fun n => (4*D*A*W)*δ n+ρ.real (Z n)) l (𝓝 0) from by
        simpa only [mul_zero,add_zero] using (hδ0.const_mul (4*D*A*W)).add hbound)
    exact Eventually.of_forall fun n => (measureReal_union_le _ _).trans
      (add_le_add (pB n) le_rfl)
  · filter_upwards [hrows J e] with n hn
    filter_upwards [hn,hone n,hdin] with y hy hsiteT hi
    dsimp only
    intro hvisible hexc
    obtain ⟨old,q,hx,hy,hq,hm,hr⟩ := hy hvisible
    let c : Plane := (R n*y.2.1,R n*y.2.2)
    have hc1 : |c.1-R n*y.2.1| ≤ 0 := by simp [c]
    have hc2 : |c.2-R n*y.2.2| ≤ 0 := by simp [c]
    refine ⟨q.1/R n,?_,hr fun i => ?_⟩
    · have ha : q.1/R n - y.2.1 = (q.1-R n*y.2.1)/R n := by field_simp [(hR n).ne']
      rw [hsiteT,abs_sub_comm,ha,abs_div,abs_of_pos (hR n)]
      exact div_le_div_of_nonneg_right hx (hR n).le
    · have hin : F y ≤ 1-W/R n := not_lt.mp (fun h => hexc (Or.inr h))
      constructor
      · exact intercept_in_slab (hR n) hc1 hc2 hx hy (hm i) (hq i) (by simpa only [add_zero,W,F] using hin)
      · intro hbad
        apply hexc (Or.inl ⟨old i,hbad,?_⟩)
        exact (by simpa only [W,add_zero] using (mem_tube_of_hit hi.2 hc1 hc2 hx hy (hm i) (hq i)))
end Geometry
end E101MacroRow1
