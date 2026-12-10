import Submission.Scratch.PairBudget20
/-!
# All local crossing tests converge to the frozen source product
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.PairAperture
open SitePalm PairCross FrozenPair
variable {Ω A B U V : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {P : Measure Ω} {m : A → ℝ} {k : B → ℝ} {M R : ℝ}
structure Base (P : Measure Ω) (m : A → ℝ) (k : B → ℝ) where
  shift : Plane → Ω → Ω
  meas : Measurable (Function.uncurry shift)
  preserve : ∀ y, MeasurePreserving (shift y) P P
  left : Ω → Names A Unit
  right : Ω → Names B Unit
  leftBorel : BorelNames left
  rightBorel : BorelNames right
  finite_mean : (∫⁻ ω, localRead (left ω) (right ω) m k (fun _ ↦ (1:ℝ≥0∞)) ∂P) ≠ ∞
abbrev Base.count (b : Base P m k) (ω : Ω) := localRead (b.left ω) (b.right ω) m k (fun _ ↦ (1:ℝ≥0∞))
theorem Base.measurable_count (b : Base P m k) (hm : Measurable m) (hk : Measurable k) : Measurable b.count :=
  measurable_localRead b.leftBorel b.rightBorel hm hk measurable_const
def Reads (b : Base P m k) (s : Cut U m M R) (t : Cut V k M R) (ω : Ω) (x : Plane) : Prop :=
  ((s.view (R • x)).base = b.left (b.shift (R • x) ω)) ∧ ((t.view (R • x)).base = b.right (b.shift (R • x) ω))
theorem Reads.live_one {b : Base P m k} {s : Cut U m M R} {t : Cut V k M R} {ω : Ω} {x : Plane}
    (h : Reads b s t ω x) : live s t x (fun _ ↦ (1:ℝ≥0∞)) = b.count (b.shift (R • x) ω) := by
  rw [live,localRead_base,h.1,h.2]
section OneScale
variable [SFinite P] (b : Base P m k) (s : Ω → Cut U m M R) (t : Ω → Cut V k M R)
private theorem mean_bound (hm : Measurable m) (hk : Measurable k) {Q : Measure Ω} (hQ : Q ≤ P)
    (hR : 0 < R) {D : Set Plane} [SFinite (cond volume D)] (C : ℝ≥0)
    (hb : Measurable (fun ω ↦ charge (s ω) (t ω))) {v w : Ω → Plane → ℝ≥0∞}
    (h : ∀ᵐ ω ∂Q, ∀ᵐ x ∂cond volume D, v ω x ≤ w ω x + C * (((lost (s ω) (t ω)).visible unitWindow (R • x)).card : ℝ≥0∞) +
       (skin M R).indicator (fun y ↦ (C : ℝ≥0∞) * b.count (b.shift (R • y) ω)) x) :
    mean Q D v ≤ mean Q D w + ((C:ℝ≥0∞) * (volume D)⁻¹) * (∫⁻ ω, ENNReal.ofReal (charge (s ω) (t ω)) ∂Q) +
      ((C:ℝ≥0∞) * ∫⁻ ω, b.count ω ∂P) * (cond volume D) (skin M R) := by
  let z := fun ω ↦ (skin M R).indicator (fun y ↦ (C : ℝ≥0∞) * b.count (b.shift (R • y) ω))
  let d := (C : ℝ≥0∞) * (volume D)⁻¹
  have hz : Measurable (Function.uncurry z) :=
    (measurable_const.mul ((b.measurable_count hm hk).comp (b.meas.comp ((measurable_snd.const_smul R).prodMk measurable_fst)))).indicator
      (measurableSet_skin.preimage measurable_snd)
  calc mean Q D v ≤ ∫⁻ ω, (∫⁻ x, w ω x ∂cond volume D) + d * ENNReal.ofReal (charge (s ω) (t ω)) +
          (∫⁻ x, z ω x ∂cond volume D) ∂Q := by
         apply lintegral_mono_ae; filter_upwards [h] with ω hw
         calc _ ≤ _ := lintegral_mono_ae hw
              _ = (∫⁻ x, w ω x ∂cond volume D) + (C:ℝ≥0∞) *
                (∫⁻ x, (((lost (s ω) (t ω)).visible unitWindow (R • x)).card : ℝ≥0∞) ∂cond volume D) +
                ∫⁻ x, z ω x ∂cond volume D := by
                  rw [lintegral_add_right _ (hz.of_uncurry_left (x := ω)),lintegral_add_right (w ω) (g := fun x ↦ (C:ℝ≥0∞) * ((lost (s ω) (t ω)).visible unitWindow (R • x)).card)
                    (measurable_const.mul (measurable_visible_card _ hR.ne')),lintegral_const_mul' _ _ ENNReal.coe_ne_top]
              _ ≤ _ := by dsimp only [d]; rw [mul_assoc]; gcongr; exact cond_lost_le _ _ hR D
       _ = mean Q D w + d * (∫⁻ ω, ENNReal.ofReal (charge (s ω) (t ω)) ∂Q) + mean Q D z := by
         rw [lintegral_add_right _ hz.lintegral_prod_right,lintegral_add_right _ (g := fun ω ↦ d * ENNReal.ofReal (charge (s ω) (t ω))) (measurable_const.mul hb.ennreal_ofReal),
           lintegral_const_mul _ hb.ennreal_ofReal]; rfl
       _ ≤ _ := add_le_add_right (stationary_skin (M := M) (R := R) hQ (cond volume D) b.meas b.preserve (b.measurable_count hm hk) C) _
end OneScale
section Sequence
variable {r : ℕ → ℝ} {D : Set Plane}
structure Input (U V : Type*) (b : Base P m k) (M : ℝ) (r : ℕ → ℝ) (D : Set Plane) where
  Q : ℕ → FiniteMeasure Ω
  dominated : ∀ n, (Q n : Measure Ω) ≤ P
  left : ∀ n, Ω → Cut U m M (r n)
  right : ∀ n, Ω → Cut V k M (r n)
  reads : ∀ n, ∀ᵐ ω ∂(Q n : Measure Ω), ∀ᵐ x ∂cond volume D, Reads b (left n ω) (right n ω) ω x
  bill_meas : ∀ n, Measurable fun ω ↦ charge (left n ω) (right n ω)
  loss : Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (charge (left n ω) (right n ω)) ∂(Q n : Measure Ω)) atTop (𝓝 0)
variable [SFinite P] {b : Base P m k} (I : Input U V b M r D)
private theorem eventual_bounds (hm : Measurable m) (hk : Measurable k)
    (hr : Tendsto r atTop atTop) (hD : MeasurableSet D) (hi : D ⊆ diamond M) (hp : volume D ≠ 0) (hfin : volume D ≠ ∞)
    (C : ℝ≥0) :
    ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ (v w : Ω → Plane → ℝ≥0∞),
        (∀ ω x, v ω x ≤ w ω x + C * (((lost (I.left n ω) (I.right n ω)).visible unitWindow (r n • x)).card : ℝ≥0∞) +
          (skin M (r n)).indicator (fun y ↦ (C:ℝ≥0∞)*live (I.left n ω) (I.right n ω) y (fun _ ↦ 1)) x) →
        mean (I.Q n) D v ≤ mean (I.Q n) D w + err n := by
  let μ := cond volume D
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hp hfin
  let d := (C:ℝ≥0∞) * (volume D)⁻¹
  let e := (C:ℝ≥0∞) * ∫⁻ ω, b.count ω ∂P
  have hd : d ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr hp)
  have he : e ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top b.finite_mean
  refine ⟨fun n ↦ d * (∫⁻ ω, ENNReal.ofReal (charge (I.left n ω) (I.right n ω)) ∂(I.Q n)) + e * μ (skin M (r n)),?_,?_⟩
  · have hs := skin_vanish hr μ ((ae_cond_mem hD).mono fun _ hx ↦ hi hx)
    simpa using (ENNReal.Tendsto.const_mul (a := d) I.loss (.inr hd)).add (ENNReal.Tendsto.const_mul (a := e) hs (.inr he))
  · filter_upwards [hr.eventually_gt_atTop 0] with n hn v w hw
    rw [← add_assoc]; apply mean_bound b _ _ hm hk (I.dominated n) hn C (I.bill_meas n)
    filter_upwards [I.reads n] with ω hh; filter_upwards [hh] with x hx
    specialize hw ω x; by_cases hs : x ∈ skin M (r n)
    · simpa only [indicator_of_mem hs,hx.live_one] using hw
    · simpa only [indicator_of_notMem hs] using hw
theorem tendsto_gap (hm : Measurable m) (hk : Measurable k) (sep : ∀ a b, m a ≠ k b)
    (hr : Tendsto r atTop atTop) (hD : MeasurableSet D) (hi : D ⊆ diamond M) (hp : volume D ≠ 0) (hfin : volume D ≠ ∞)
    {C : ℝ≥0} (f : ℕ → Ω → Plane → Tag A B U V → ℝ≥0∞) (hf : ∀ n ω x z, f n ω x z ≤ C) :
    Tendsto (fun n ↦ mean (I.Q n) D fun ω x ↦ live (I.left n ω) (I.right n ω) x (f n ω x) -
      kept (I.left n ω) (I.right n ω) x (f n ω x)) atTop (𝓝 0) := by
  obtain ⟨err,he,hu⟩ := eventual_bounds I hm hk hr hD hi hp hfin C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _ ↦ bot_le)
  filter_upwards [hu,hr.eventually_ge_atTop 0] with n hn hr'
  have h := hn (fun ω x ↦ live (I.left n ω) (I.right n ω) x (f n ω x) - kept (I.left n ω) (I.right n ω) x (f n ω x)) (fun _ _ ↦ 0) (fun ω x ↦ by
    rw [zero_add,tsub_le_iff_left]; simpa only [add_assoc] using live_le (I.left n ω) (I.right n ω) sep hr' x (hf n ω x))
  simpa only [mean,lintegral_zero,zero_add] using h
theorem tendsto_live_of_kept (hm : Measurable m) (hk : Measurable k) (sep : ∀ a b, m a ≠ k b)
    (hr : Tendsto r atTop atTop) (hD : MeasurableSet D) (hi : D ⊆ diamond M) (hp : volume D ≠ 0) (hfin : volume D ≠ ∞)
    {C : ℝ≥0} (f : ℕ → Ω → Plane → Tag A B U V → ℝ≥0∞) (hf : ∀ n ω x z, f n ω x z ≤ C) {z : ℝ≥0∞}
    (hz : Tendsto (fun n ↦ mean (I.Q n) D fun ω x ↦ kept (I.left n ω) (I.right n ω) x (f n ω x)) atTop (𝓝 z)) :
    Tendsto (fun n ↦ mean (I.Q n) D fun ω x ↦ live (I.left n ω) (I.right n ω) x (f n ω x)) atTop (𝓝 z) := by
  obtain ⟨err,he,hu⟩ := eventual_bounds I hm hk hr hD hi hp hfin C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hz (by simpa only [add_zero] using hz.add he)
  · exact .of_forall fun n ↦ lintegral_mono fun ω ↦ lintegral_mono fun x ↦ kept_le_live _ _ sep x _
  · filter_upwards [hu,hr.eventually_ge_atTop 0] with n hn hr'
    exact hn _ _ (fun ω x ↦ live_le (I.left n ω) (I.right n ω) sep hr' x (hf n ω x))
end Sequence
end Erdos101.PairAperture
