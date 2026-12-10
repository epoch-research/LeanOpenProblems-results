import Submission.Sel.Basic

/-! Support replacement in rotation-equivariant coordinates `t + ψ i x`.
The hypothesis on the differences is absolute continuity, not a bounded Jacobian.
We first prove stability of positive simultaneous memberships under small changes
of finitely many offsets. No interior of any angular mask is required. -/
namespace HNSel.PosBoundary
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff

lemma esupp_eq (S : Set ℝ) : esupp S = (volume.restrict S).support := by
  ext x
  simp only [esupp, mem_ofPred_eq, Metric.nhds_basis_ball.mem_measureSupport,
    Measure.restrict_apply Metric.isOpen_ball.measurableSet, pos_iff_ne_zero]

lemma measurable_esupp (S : Set ℝ) : MeasurableSet (esupp S) := by
  rw [esupp_eq]; exact Measure.isClosed_support.measurableSet

lemma shift_symmDiff {S : Set ℝ} (hS : MeasurableSet S) (hfin : volume S ≠ ∞) (v : ℝ) :
    Tendsto (fun w : ℝ => volume (((fun x : ℝ => w + x) ⁻¹' S) ∆
        ((fun x : ℝ => v + x) ⁻¹' S))) (𝓝 v) (𝓝 0) := by
  let f (w : ℝ) : C(ℝ,ℝ) := ⟨fun x => w + x, continuous_const.add continuous_id⟩
  have hc : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ continuous_add
  change Tendsto (fun w => volume ((f w ⁻¹' S) ∆ (f v ⁻¹' S))) (𝓝 v) (𝓝 0)
  exact tendsto_measure_symmDiff_preimage_nhds_zero (μ := volume) (ν := volume) (hc.tendsto v)
    (.of_forall fun w => measurePreserving_add_left volume w)
    (measurePreserving_add_left volume v) hS.nullMeasurableSet hfin

lemma ac_tendsto_zero {Y : Type*} [MeasurableSpace Y] {ν μ : Measure Y}
    [IsFiniteMeasure μ] [SigmaFinite ν] (h : μ ≪ ν) {T : Type*} {l : Filter T}
    {E : T → Set Y} (hm : ∀ t, MeasurableSet (E t)) (ht : Tendsto (ν ∘ E) l (𝓝 0)) :
    Tendsto (μ ∘ E) l (𝓝 0) := by
  have H := Measure.withDensity_rnDeriv_eq μ ν h
  have hi : ∫⁻ y, μ.rnDeriv ν y ∂ν ≠ ∞ := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      (show ν.withDensity (μ.rnDeriv ν) univ ≠ ∞ by rw [H]; exact measure_ne_top _ _)
  have ht' := tendsto_setLIntegral_zero hi ht
  exact ht'.congr fun t => by rw [Function.comp_apply, ← H, withDensity_apply _ (hm t), H]

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A single angle with a.c. law is stable in measure under changes of offset. -/
lemma offset_stability {g : X → ℝ} (hg : Measurable g) (h : μ.map g ≪ volume)
    {S : Set ℝ} (hS : MeasurableSet S) (hf : volume S ≠ ∞) (v : ℝ) :
    Tendsto (fun w : ℝ => μ (((fun x => w + g x) ⁻¹' S) ∆
      ((fun x => v + g x) ⁻¹' S))) (𝓝 v) (𝓝 0) := by
  let E (w : ℝ) := ((fun u : ℝ => w + u) ⁻¹' S) ∆ ((fun u : ℝ => v + u) ⁻¹' S)
  have hm (w : ℝ) : MeasurableSet (E w) :=
    (hS.preimage (measurable_const.add measurable_id)).symmDiff
      (hS.preimage (measurable_const.add measurable_id))
  have H := ac_tendsto_zero h hm (shift_symmDiff hS hf v)
  exact H.congr fun w => Measure.map_apply hg (hm w)

/-- Positivity of a fiber is open in all offsets for arbitrary measurable masks,
provided each one-coordinate distribution is absolutely continuous. No independence
of the coordinates is needed. -/
lemma isOpen_positive_fibers [Fintype ι] (g : ι → X → ℝ) (hg : ∀ i, Measurable (g i))
    (h : ∀ i, μ.map (g i) ≪ volume) (S : ι → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    IsOpen {v : ι → ℝ | μ {x | ∀ i, v i + g i x ∈ S i} ≠ 0} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro v hv
  change μ {x | ∀ i, v i + g i x ∈ S i} ≠ 0 at hv
  let K (n : ℕ) (i : ι) := S i ∩ Icc (-(n : ℝ)) n
  let G (n : ℕ) (w : ι → ℝ) := {x | ∀ i, w i + g i x ∈ K n i}
  obtain ⟨n,hn⟩ : ∃ n, μ (G n v) ≠ 0 := by
    by_contra! H
    apply hv
    refine measure_mono_null ?_ (measure_iUnion_null H)
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (∑ i, |v i + g i x|)
    refine mem_iUnion.mpr ⟨n, fun i => ⟨hx i, abs_le.mp ?_⟩⟩
    exact (Finset.single_le_sum (f := fun i => |v i + g i x|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hn.le
  let E (w : ι → ℝ) (i : ι) := ((fun x => w i + g i x) ⁻¹' K n i) ∆
      ((fun x => v i + g i x) ⁻¹' K n i)
  have hz (i : ι) : Tendsto (fun w => μ (E w i)) (𝓝 v) (𝓝 0) := by
    apply (offset_stability (hg i) (h i) ((hS i).inter measurableSet_Icc)
      (ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono inter_subset_right)) (v i)).comp
    exact continuousAt_apply i v
  have hs : Tendsto (fun w => ∑ i, μ (E w i)) (𝓝 v) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hz i)
  filter_upwards [hs.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hn))] with w hw
  intro H
  have hGn : μ (G n w) = 0 := measure_mono_null (fun x hx i => (hx i).1) H
  have hsub : G n v ⊆ G n w ∪ ⋃ i, E w i := by
    intro x hx
    by_cases hw' : x ∈ G n w
    · exact Or.inl hw'
    · right
      change ¬∀ i, w i + g i x ∈ K n i at hw'
      push Not at hw'
      obtain ⟨i, hi⟩ := hw'
      exact mem_iUnion.mpr ⟨i, Or.inr ⟨hx i,hi⟩⟩
  have := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  rw [hGn, zero_add] at this
  exact hw.not_ge (this.trans (measure_iUnion_fintype_le μ _))

/-- The measured pose event with one angular test for each mark. -/
def angularEvent (ψ : ι → X → ℝ) (S : ι → Set ℝ) : Set (X × ℝ) :=
  {p | ∀ i, p.2 + ψ i p.1 ∈ S i}

lemma measurable_angularEvent [Countable ι] {ψ : ι → X → ℝ} {S : ι → Set ℝ}
    (hψ : ∀ i, Measurable (ψ i)) (hS : ∀ i, MeasurableSet (S i)) :
    MeasurableSet (angularEvent ψ S) := by
  unfold angularEvent
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (hS i).preimage (measurable_snd.add ((hψ i).comp measurable_fst))

/-- The pose measure is unchanged by rewriting the rotation offset as the absolute
angle of a distinguished mark (and putting this angle first). -/
lemma shear_preserving (f : X → ℝ) (hf : Measurable f) :
    MeasurePreserving (fun p : X × ℝ => (p.2 + f p.1, p.1)) (μ.prod volume) (volume.prod μ) := by
  have h₁ : MeasurePreserving (fun p : X × ℝ => (p.1, p.2 + f p.1))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun x t => t + f x)
      (measurable_snd.add (hf.comp measurable_fst))
      (.of_forall fun x => (measurePreserving_add_right volume (f x)).map_eq)
  exact Measure.measurePreserving_swap.comp h₁

/-- Single support substitution. The positive slices in the distinguished angle
form an open set even when all the other factors are only measurable. -/
lemma replace_one [Fintype ι] [DecidableEq ι] (ψ : ι → X → ℝ) (hψ : ∀ j, Measurable (ψ j))
    (i : ι) (hd : ∀ j, j ≠ i → μ.map (fun x => ψ j x - ψ i x) ≪ volume)
    (S : ι → Set ℝ) (hS : ∀ j, MeasurableSet (S j)) (B : Set ℝ) (hB : MeasurableSet B)
    (H : (μ.prod volume) (angularEvent ψ (fun j => if j = i then esupp B else S j)) ≠ 0) :
    (μ.prod volume) (angularEvent ψ (fun j => if j = i then B else S j)) ≠ 0 := by
  let J := {j : ι // j ≠ i}
  let d (j : J) (x : X) := ψ j.val x - ψ i x
  have hm (j : J) : Measurable (d j) := (hψ _).sub (hψ _)
  let V (t : ℝ) := {x | ∀ j : J, t + d j x ∈ S j.val}
  let U := {t : ℝ | μ (V t) ≠ 0}
  have hU : IsOpen U := (isOpen_positive_fibers d hm (fun j => hd _ j.property)
    (fun j => S j.val) (fun j => hS _)).preimage (show Continuous (fun t : ℝ => fun _ : J => t) by fun_prop)
  have test (T : Set ℝ) (hT : MeasurableSet T) :
      (μ.prod volume) (angularEvent ψ (fun j => if j = i then T else S j)) = 0 ↔
        volume (U ∩ T) = 0 := by
    let E := {p : ℝ × X | p.1 ∈ T ∧ p.2 ∈ V p.1}
    have hE : MeasurableSet E := by
      refine (hT.preimage measurable_fst).inter ?_
      change MeasurableSet {p : ℝ × X | ∀ j : J, p.1 + d j p.2 ∈ S j.val}
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => (hS _).preimage (measurable_fst.add ((hm j).comp measurable_snd))
    have heq : angularEvent ψ (fun j => if j = i then T else S j) =
        (fun p : X × ℝ => (p.2 + ψ i p.1, p.1)) ⁻¹' E := by
      ext ⟨x,t⟩
      change (∀ j, t + ψ j x ∈ if j = i then T else S j) ↔
        t + ψ i x ∈ T ∧ ∀ j : J, t + ψ i x + (ψ j.val x - ψ i x) ∈ S j.val
      simp only [add_add_sub_cancel]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun j => ?_⟩
        simpa [j.property, add_sub_assoc, add_comm, add_left_comm, add_assoc] using h j.val
      · rintro ⟨ht,h⟩ j
        split_ifs with he
        · simpa [he] using ht
        · simpa [add_sub_assoc, add_comm, add_left_comm, add_assoc] using h ⟨j,he⟩
    rw [heq, (shear_preserving (ψ i) (hψ i)).measure_preimage hE.nullMeasurableSet,
      Measure.measure_prod_null hE, Filter.EventuallyEq, ae_iff]
    suffices {t | μ (Prod.mk t ⁻¹' E) ≠ 0} = U ∩ T by rw [← this]; rfl
    ext t
    by_cases ht : t ∈ T <;> simp [E, ht, U, preimage, V]
  obtain ⟨t,ht,hk⟩ := nonempty_of_measure_ne_zero (mt (test (esupp B) (measurable_esupp B)).mpr H)
  have hb : 0 < volume.restrict B U := (Measure.mem_support_iff_forall t).mp
    ((esupp_eq B) ▸ hk) U (hU.mem_nhds ht)
  rw [Measure.restrict_apply hU.measurableSet] at hb
  exact mt (test B hB).mp hb.ne'

/-- On the equivariant pose chart, all supports may be replaced simultaneously.
The base measure may be restricted to an arbitrarily small finite-measure patch. -/
theorem support_transfer [Fintype ι] (ψ : ι → X → ℝ) (hψ : ∀ i, Measurable (ψ i))
    (hd : ∀ i j, j ≠ i → μ.map (fun x => ψ j x - ψ i x) ≪ volume)
    (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (H : (μ.prod volume) (angularEvent ψ (fun i => esupp (B i))) ≠ 0) :
    (μ.prod volume) (angularEvent ψ B) ≠ 0 := by
  classical
  let S (s : Finset ι) (i : ι) := if i ∈ s then B i else esupp (B i)
  have go (s : Finset ι) : (μ.prod volume) (angularEvent ψ (S s)) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => simpa [S] using H
    | @insert i s hi ih =>
      have hm (j : ι) : MeasurableSet (S s j) := by
        dsimp [S]; split_ifs <;> first | exact hB _ | exact measurable_esupp _
      have h₁ : (fun j => if j = i then esupp (B i) else S s j) = S s := by
        funext j; by_cases h : j = i <;> simp [h,S,hi]
      have h₂ : (fun j => if j = i then B i else S s j) = S (insert i s) := by
        funext j; by_cases h : j = i <;> simp [h,S]
      rw [← h₂]
      exact replace_one ψ hψ i (hd i) (S s) hm (B i) (hB i) (h₁.symm ▸ ih)
  simpa [S] using go Finset.univ

end HNSel.PosBoundary
