import Submission.Scratch.PairAperture20
/-!
# Counting the effect of pruning on an observed, ordered slot pair
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Erdos101.PairAperture
open SitePalm PairCross FrozenPair
structure Cut {A : Type*} (U : Type*) (m : A → ℝ) (M R : ℝ) where
  src : Names A U
  full : Finset ℕ
  keep : Finset ℕ
  slab : Slab src R full
  sub : keep ⊆ full
  bounded : ∀ i ∈ src.active, |m (src.label i)| ≤ M
  view : Plane → Names A U
  perm : Plane → Equiv.Perm ℕ
  move : ∀ y, Move m y src (view y) (perm y)
variable {A B U V : Type*} {m : A → ℝ} {k : B → ℝ} {M R : ℝ}
abbrev Cut.retained (s : Cut U m M R) := s.src.roster s.keep
def Cut.fullRate (s : Cut U m M R) : ℝ := s.full.card / R
def Cut.badRate (s : Cut U m M R) : ℝ := (s.full \ s.keep).card / R
variable (s : Cut U m M R) (t : Cut V k M R)
abbrev keptCloud := s.retained.cloud t.retained m k
abbrev fullCloud := cloud s.src t.src s.full t.full m k
def lost : Crossings NamePair Unit :=
  ⟨(s.full ×ˢ t.full) \ (s.keep ×ˢ t.keep),pos s.src t.src m k,fun _ ↦ ()⟩
def charge : ℝ := s.badRate * t.fullRate + s.fullRate * t.badRate
def live {W : Type*} [AddCommMonoid W] [TopologicalSpace W] (x : Plane) (f : Tag A B U V → W) : W :=
  localRead (s.view (R • x)) (t.view (R • x)) m k f
abbrev kept {W : Type*} [AddCommMonoid W] (x : Plane) (f : Tag A B U V → W) : W :=
  ∑ p ∈ (keptCloud s t).visible unitWindow (R • x), f ((keptCloud s t).tag p)
theorem live_eq_add {W : Type*} [AddCommMonoid W] [TopologicalSpace W] (sep : ∀ a b, m a ≠ k b)
    (hR : 0 ≤ R) {x : Plane} (hx : Safe M R x) (f : Tag A B U V → W) :
    live s t x f = (∑ p ∈ (lost s t).visible unitWindow (R • x), f (tag s.src t.src p)) + kept s t x f := by
  rw [live, local_eq_visible (s.move _) (t.move _) s.slab t.slab hR s.bounded t.bounded sep hx f]
  classical
  have hs : (keptCloud s t).visible unitWindow (R • x) ⊆ (fullCloud s t).visible unitWindow (R • x) :=
    Finset.filter_subset_filter _ (Finset.product_subset_product s.sub t.sub)
  have hd : (lost s t).visible unitWindow (R • x) =
      (fullCloud s t).visible unitWindow (R • x) \ (keptCloud s t).visible unitWindow (R • x) := by
    ext p; simp only [Crossings.visible,Finset.mem_filter,Finset.mem_sdiff]
    change (p ∈ (_ : Finset NamePair) \ _ ∧ _ ) ↔ _
    rw [Finset.mem_sdiff]; dsimp [fullCloud,keptCloud,cloud,Roster.cloud,Names.roster,pos,lost]; tauto
  rw [hd]; exact (Finset.sum_sdiff hs).symm
theorem kept_le_live (sep : ∀ a b, m a ≠ k b) (x : Plane) (f : Tag A B U V → ℝ≥0∞) :
    kept s t x f ≤ live s t x f := by
  classical
  let y := R • x
  let e := (s.perm y).prodCongr (t.perm y)
  let v := (keptCloud s t).visible unitWindow y
  let h := hits (s.view y) (t.view y) m k 0
  let g := fun p ↦ f (tag (s.view y) (t.view y) p)
  calc kept s t x f = ∑ q ∈ v.map e.toEmbedding, h.indicator g q := by
         rw [Finset.sum_map]; apply Finset.sum_congr rfl; intro p hp
         obtain ⟨h1,h2,h3⟩ := mem_visible.mp hp
         have ha := ((s.slab _).mp (s.sub h1)).1
         have hb := ((t.slab _).mp (t.sub h2)).1
         have hq := (hits_reindex (s.move y) (t.move y) sep p).mpr ⟨ha,hb,h3⟩
         rw [indicator_of_mem (show e.toEmbedding p ∈ h from hq)]; exact congrArg f (tag_reindex (s.move y) (t.move y) ha hb).symm
       _ ≤ _ := ENNReal.sum_le_tsum _
theorem lost_card : (lost s t).ids.card ≤
    (s.full \ s.keep).card * t.full.card + s.full.card * (t.full \ t.keep).card := by
  let a := (s.full \ s.keep) ×ˢ t.full
  let b := s.full ×ˢ (t.full \ t.keep)
  have h : (lost s t).ids ⊆ a ∪ b := by
    intro p; simp only [lost,a,b,Finset.mem_sdiff,Finset.mem_union,Finset.mem_product]; tauto
  simpa only [a,b,Finset.card_product] using (Finset.card_le_card h).trans (Finset.card_union_le a b)
theorem integral_visible_card {I T : Type*} [MeasurableSpace T] (c : Crossings I T) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ x : Plane, ((c.visible unitWindow (r • x)).card : ℝ≥0∞) = (areaWeight r : ℝ≥0∞) * c.ids.card := by
  have h := c.lintegral_visible hr measurableSet_unitWindow (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [Crossings.observed,lintegral_sampleLaw _ _ _ _ (c.measurable_site r) measurable_const] at h
  simpa using h.symm
theorem measurable_visible_card {I T : Type*} [MeasurableSpace T] (c : Crossings I T) {r : ℝ} (hr : r ≠ 0) :
    Measurable fun x : Plane ↦ ((c.visible unitWindow (r • x)).card : ℝ≥0∞) := by
  have h := (c.measurable_localSum r measurableSet_unitWindow (measurable_const (a := (1:ℝ≥0∞)))).comp
    (show Measurable (fun x : Plane ↦ r • x) from measurable_const_smul r)
  simpa only [Function.comp_def,c.localSum_macro_eq hr,Finset.sum_const,nsmul_eq_mul,mul_one] using h
theorem area_lost_le (hR : 0 < R) :
    (areaWeight R : ℝ≥0∞) * (lost s t).ids.card ≤ ENNReal.ofReal (charge s t) := by
  have hw : (areaWeight R : ℝ≥0∞) = ENNReal.ofReal ((R^2)⁻¹) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl
  rw [hw,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc : ((lost s t).ids.card : ℝ) ≤ (s.full \ s.keep).card * (t.full.card : ℝ) +
      s.full.card * ((t.full \ t.keep).card : ℝ) := by exact_mod_cast lost_card s t
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (R^2)⁻¹)
       _ = _ := by unfold charge Cut.fullRate Cut.badRate; ring
theorem cond_lost_le (hR : 0 < R) (D : Set Plane) :
    ∫⁻ x : Plane, (((lost s t).visible unitWindow (R • x)).card : ℝ≥0∞) ∂cond volume D ≤
      (volume D)⁻¹ * ENNReal.ofReal (charge s t) := by
  rw [ProbabilityTheory.cond,lintegral_smul_measure, smul_eq_mul]
  gcongr; calc _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
               _ = _ := integral_visible_card (lost s t) hR.ne'
               _ ≤ _ := area_lost_le s t hR
theorem signed_error_le (sep : ∀ a b, m a ≠ k b) (hR : 0 < R) {D : Set Plane} (hD : MeasurableSet D)
    {f : Plane → Tag A B U V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x z, |f x z| ≤ C)
    (hcut : ∀ x ∈ D, Safe M R x ∨ ∀ z, f x z = 0) :
    ∫⁻ x : Plane, ENNReal.ofReal |live s t x (f x) - kept s t x (f x)| ∂cond volume D ≤
      ENNReal.ofReal C * ((volume D)⁻¹ * ENNReal.ofReal (charge s t)) := by
  calc _ ≤ ∫⁻ x : Plane, ENNReal.ofReal C * ((lost s t).visible unitWindow (R • x)).card ∂cond volume D := by
         apply lintegral_mono_ae; filter_upwards [ae_cond_mem hD] with x hx
         rcases hcut x hx with h | h
         · rw [live_eq_add s t sep hR.le h,add_sub_cancel_right]
           rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hC]
           apply ENNReal.ofReal_le_ofReal
           exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ hf x _).trans_eq
             (by simp [nsmul_eq_mul,mul_comm]))
         · simp [live,localRead,kept,h]
       _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
       _ ≤ _ := mul_le_mul_right (cond_lost_le s t hR D) _
theorem live_le_count (x : Plane) {f : Tag A B U V → ℝ≥0∞} {C : ℝ≥0∞} (hf : ∀ z, f z ≤ C) :
    live s t x f ≤ C * live s t x (fun _ ↦ 1) := by
  classical
  unfold live localRead; rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro p; simp only [indicator_apply]; split <;> simp [hf]
def skin (M R : ℝ) : Set Plane := {x | ¬ Safe M R x}
theorem measurableSet_skin : MeasurableSet (skin M R) := by
  apply MeasurableSet.compl
  exact measurableSet_le (measurable_const (a := 1+M)) (show Measurable (fun x : Plane ↦ R*(1-radius M x)) by unfold radius; fun_prop)
theorem live_le (sep : ∀ a b, m a ≠ k b) (hR : 0 ≤ R) (x : Plane)
    {f : Tag A B U V → ℝ≥0∞} {C : ℝ≥0∞} (hf : ∀ z, f z ≤ C) :
    live s t x f ≤ kept s t x f + C * ((lost s t).visible unitWindow (R • x)).card +
      (skin M R).indicator (fun y ↦ C * live s t y (fun _ ↦ 1)) x := by
  by_cases h : Safe M R x
  · rw [indicator_of_notMem (by exact not_not.mpr h : x ∉ skin M R),add_zero,live_eq_add s t sep hR h,add_comm _ (kept ..)]
    gcongr; exact (Finset.sum_le_sum fun p _ ↦ hf _).trans_eq (by simp [nsmul_eq_mul,mul_comm])
  · exact (live_le_count s t x hf).trans (by rw [indicator_of_mem (show x ∈ skin M R from h)]; exact le_add_self)
end Erdos101.PairAperture
