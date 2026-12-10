import Submission.SquareErgodic15

/-! # Uniform stationary finite-fibre extension of a lattice world

A finite family of options may be measurable as a *countable list* even when it has no
measurable equivariant first element.  The law that samples uniformly among the *distinct*
options transports under reindexing and under injective relabelings of each fibre.  Applied
to connected-component masks on a countable lattice, it selects one component without any
choice of origin.  No deterministic bound for the number of components is required.
-/

namespace Erdos101.Component15
set_option maxHeartbeats 1000000
open Function Filter Set MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section
variable {Ω Y I : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- A family of masks with countably many names. Names may repeat arbitrarily often. -/
structure Menu (Ω I Y : Type*) [MeasurableSpace Ω] [MeasurableSpace Y] where
  name : Ω → I → Y
  meas : ∀ i, Measurable (name · i)
  fallback : Y

namespace Menu
variable (M : Menu Ω I Y)

/-- The fallback is included if the menu is empty or infinite. -/
def options (ω : Ω) : Finset Y := by
  classical exact if h : (range (M.name ω)).Finite ∧ (range (M.name ω)).Nonempty
    then h.1.toFinset else {M.fallback}

lemma options_ne (ω : Ω) : (M.options ω).Nonempty := by
  classical unfold options; split
  · exact (Set.Finite.toFinset_nonempty _).mpr ‹_ ∧ _›.2
  · simp

lemma coe_options [Nonempty I] {ω : Ω} (h : (range (M.name ω)).Finite) :
    ↑(M.options ω) = range (M.name ω) := by
  classical simp [options,h,range_nonempty]

private def firsts [Encodable I] (ω : Ω) : Set I :=
  {i | ∀ j, M.name ω i = M.name ω j → Encodable.encode i ≤ Encodable.encode j}

private lemma firsts_inj [Encodable I] (ω : Ω) : InjOn (M.name ω) (M.firsts ω) := by
  intro i hi j hj h
  exact Encodable.encode_injective <| le_antisymm (hi j h) (hj i h.symm)

private lemma image_firsts [Encodable I] (ω : Ω) : M.name ω '' M.firsts ω = range (M.name ω) := by
  classical
  ext y; constructor
  · rintro ⟨i,_,rfl⟩; exact mem_range_self i
  · rintro ⟨i,rfl⟩
    have ex : ∃ n : ℕ, ∃ j, n=Encodable.encode j ∧ M.name ω j = M.name ω i :=
      ⟨_,i,rfl,rfl⟩
    rcases Nat.find_spec ex with ⟨j,hj,hv⟩
    refine ⟨j,fun k hk ↦ ?_,hv⟩
    exact hj ▸ Nat.find_min' ex ⟨k,rfl,hk.symm.trans hv⟩

private lemma range_finite_iff [Encodable I] (ω : Ω) :
    (range (M.name ω)).Finite ↔ (M.firsts ω).Finite := by
  rw [← M.image_firsts]; exact ⟨(·.of_finite_image (M.firsts_inj ω)),(·.image _)⟩

private lemma meas_firsts [MeasurableEq Y] [Encodable I] (i : I) : Measurable (fun ω ↦ i ∈ M.firsts ω) := by
  apply Measurable.forall; intro j
  apply Measurable.imp
  · exact measurableSet_setOfPred.mp (measurableSet_eq_fun (M.meas i) (M.meas j))
  · exact measurable_const

private lemma meas_range_finite [Encodable I] [MeasurableEq Y] :
    Measurable (fun ω ↦ (range (M.name ω)).Finite) := by
  classical
  have he (ω) : (M.firsts ω).Finite ↔ ∃ u : Finset I, ∀ i, i ∈ M.firsts ω → i ∈ u :=
    ⟨fun h ↦ ⟨h.toFinset,fun _ ↦ h.mem_toFinset.mpr⟩,fun ⟨u,hu⟩ ↦ u.finite_toSet.subset hu⟩
  simp only [M.range_finite_iff,he]
  exact Measurable.exists (fun u ↦ Measurable.forall fun i ↦ (M.meas_firsts i).imp measurable_const)

private def indices [Encodable I] (ω : Ω) : Finset I := by
  classical exact if h : (M.firsts ω).Finite then h.toFinset else ∅

private lemma indices_spec [Encodable I] {ω : Ω} (h : (range (M.name ω)).Finite) :
    ↑(M.indices ω) = M.firsts ω := by simp [indices,(M.range_finite_iff _).mp h]

private lemma indices_meas [Encodable I] [MeasurableEq Y] : Measurable M.indices := by
  classical apply measurable_finset_iff.mpr; intro i
  have he (ω) : i ∈ M.indices ω ↔ (range (M.name ω)).Finite ∧ i ∈ M.firsts ω := by
    by_cases h : (M.firsts ω).Finite <;> simp [indices,h,M.range_finite_iff]
  exact (show (fun ω ↦ i ∈ M.indices ω) = _ from funext fun ω ↦ propext (he ω)) ▸
    (M.meas_range_finite.and (M.meas_firsts i))

/-- Weighted finite atomic law, retaining the base point in the first coordinate. -/
def choose (ω : Ω) : Measure (Ω × Y) :=
  ((M.options ω).card : ℝ≥0∞)⁻¹ • ∑ y ∈ M.options ω, Measure.dirac (ω,y)

lemma choose_apply (ω : Ω) {s : Set (Ω × Y)} (hs : MeasurableSet s) :
    M.choose ω s = ((M.options ω).card : ℝ≥0∞)⁻¹ * ∑ y ∈ M.options ω, s.indicator 1 (ω,y) := by
  simp only [choose,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply,Measure.dirac_apply' _ hs]

lemma choose_prob (ω : Ω) : IsProbabilityMeasure (M.choose ω) := by
  constructor
  rw [M.choose_apply ω MeasurableSet.univ]; simp
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (M.options_ne ω))) (ENNReal.natCast_ne_top _)

/-- Distinct-option sampling is measurable despite moves of all the options with `ω`.
The menu bound and the enumeration of its least names can vary from sample to sample. -/
theorem choose_measurable [MeasurableEq Y] [Countable I] [Nonempty I] : Measurable M.choose := by
  classical
  let _ := Encodable.ofCountable I
  apply Measure.measurable_of_measurable_coe; intro s hs
  let F (ω : Ω) (u : Finset I) := (u.card : ℝ≥0∞)⁻¹ *
    ∑ i ∈ u, s.indicator (1 : Ω × Y → ℝ≥0∞) (ω,M.name ω i)
  have hF : Measurable (fun p : Ω × Finset I ↦ F p.1 p.2) := by
    apply measurable_from_prod_countable_left; intro u
    dsimp only [F]; apply Measurable.const_mul; apply Finset.measurable_fun_sum; intro i _
    exact ((measurable_one : Measurable (1 : Ω × Y → ℝ≥0∞)).indicator hs).comp (measurable_id.prodMk (M.meas i))
  have hrepr (ω : Ω) (hh : (range (M.name ω)).Finite) :
      M.options ω = (M.indices ω).image (M.name ω) := by
    apply Finset.coe_injective; rw [Finset.coe_image,M.coe_options hh,M.indices_spec hh,M.image_firsts]
  let P := {ω | (range (M.name ω)).Finite}
  have eq : (fun ω ↦ M.choose ω s) = P.piecewise (fun ω ↦ F ω (M.indices ω))
    (fun ω ↦ s.indicator 1 (ω,M.fallback)) := by
    funext ω; by_cases hw : ω ∈ P
    · have hh : (range (M.name ω)).Finite := hw
      rw [Set.piecewise_eq_of_mem _ _ _ hw,M.choose_apply ω hs,hrepr ω hh]
      have hinj : InjOn (M.name ω) ↑(M.indices ω) := by rw [M.indices_spec hh]; exact M.firsts_inj _
      rw [Finset.card_image_of_injOn hinj,Finset.sum_image hinj]
    · change ¬ (range (M.name ω)).Finite at hw
      simp [Set.piecewise,P,hw,M.choose_apply ω hs,options]
  rw [eq]; apply Measurable.piecewise (measurableSet_setOfPred.mpr M.meas_range_finite)
  · change Measurable ((fun p : Ω × Finset I ↦ F p.1 p.2) ∘ fun ω ↦ (ω,M.indices ω))
    apply hF.comp; apply Measurable.prodMk measurable_id; exact M.indices_meas
  · exact ((measurable_one : Measurable (1 : Ω × Y → ℝ≥0∞)).indicator hs).comp (measurable_id.prodMk measurable_const)


/-- The joint law of the original world and a uniformly chosen distinct option. -/
def law (μ : Measure Ω) := μ.bind M.choose

variable [MeasurableEq Y] [Countable I] [Nonempty I]

lemma law_apply (μ : Measure Ω) {s : Set (Ω × Y)} (hs : MeasurableSet s) :
    M.law μ s = ∫⁻ ω, M.choose ω s ∂μ := Measure.bind_apply hs M.choose_measurable.aemeasurable

instance law_probability (μ : Measure Ω) [IsProbabilityMeasure μ] : IsProbabilityMeasure (M.law μ) := by
  constructor
  rw [M.law_apply _ MeasurableSet.univ]; simp only [(M.choose_prob _).measure_univ, lintegral_one, measure_univ]

/-- Forgetting the choice recovers exactly the original law. -/
theorem project (μ : Measure Ω) : MeasurePreserving Prod.fst (M.law μ) μ := by
  classical
  refine ⟨measurable_fst,?_⟩; ext s hs
  rw [Measure.map_apply measurable_fst hs,M.law_apply _ (hs.preimage measurable_fst)]
  have he (ω : Ω) : M.choose ω (Prod.fst ⁻¹' s) = s.indicator 1 ω := by
    rw [M.choose_apply _ (hs.preimage measurable_fst)]
    by_cases hw : ω ∈ s
    · simp [hw,Set.indicator, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr <|
        Finset.card_ne_zero.mpr (M.options_ne ω)) (ENNReal.natCast_ne_top _)]
    · simp [hw,Set.indicator]
  simp only [he,lintegral_indicator hs,Pi.one_apply,lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter]

/-- On finite menus, the sampled option is one of the actual names, a.s. -/
theorem sampled_name (μ : Measure Ω) (h : ∀ᵐ ω ∂μ, (range (M.name ω)).Finite) :
    ∀ᵐ z ∂(M.law μ), ∃ i, M.name z.1 i = z.2 := by
  let s : Set (Ω × Y) := {z | ¬ ∃ i, M.name z.1 i = z.2}
  have hs : MeasurableSet s := (measurableSet_setOfPred.mpr <| Measurable.exists fun i ↦
    measurableSet_setOfPred.mp <| measurableSet_eq_fun ((M.meas i).comp measurable_fst) measurable_snd).compl
  rw [ae_iff]; change M.law μ s = 0
  rw [M.law_apply _ hs]
  apply (lintegral_eq_zero_iff (f := fun ω ↦ M.choose ω s) ((Measure.measurable_coe hs).comp M.choose_measurable)).mpr
  filter_upwards [h] with ω hw
  rw [M.choose_apply _ hs,Finset.sum_eq_zero (fun y hy ↦ ?_),mul_zero]
  all_goals first | rfl | rename_i y hy
  have hh : y ∈ range (M.name ω) := by rw [← M.coe_options hw]; exact hy
  exact Set.indicator_of_notMem (show (ω,y) ∉ s from fun hn ↦ hn hh) _

/-- A predicate seen with positive probability among available names remains positive under
uniform finite sampling, even if there is no deterministic size bound. -/
theorem visits (μ : Measure Ω) {s : Set (Ω × Y)} (hs : MeasurableSet s)
    (h : ∀ᵐ ω ∂μ, (range (M.name ω)).Finite)
    (hp : 0 < μ {ω | ∃ i, (ω,M.name ω i) ∈ s}) : 0 < M.law μ s := by
  classical
  rw [M.law_apply _ hs,lintegral_pos_iff_support (f := fun ω ↦ M.choose ω s) ((Measure.measurable_coe hs).comp M.choose_measurable)]
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [h] with ω hh
  rintro ⟨i,hi⟩
  apply ne_of_gt
  change 0 < M.choose ω s
  rw [M.choose_apply _ hs]; apply ENNReal.mul_pos (ne_of_gt (ENNReal.inv_pos.mpr <| ENNReal.natCast_ne_top _)); apply ne_of_gt
  have hin : M.name ω i ∈ M.options ω := by change M.name ω i ∈ (↑(M.options ω) : Set Y); rw [M.coe_options hh]; exact mem_range_self i
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j ↦ s.indicator (1 : Ω × Y → ℝ≥0∞) (ω,j)) (fun j _ ↦ zero_le) hin)
  simp [hi]

/-- If a fibre transport takes the *whole* (unbased, unweighted) set of options bijectively
onto the next fibre, the product transport preserves the joint law. No equivariant section
of the naming list is needed. -/
theorem invariant (μ : Measure Ω) (T : Ω → Ω) (G : Y → Y) (hT : MeasurePreserving T μ μ)
    (hG : Measurable G) (hi : Injective G)
    (hc : ∀ᵐ ω ∂μ, G '' (range (M.name ω)) = range (M.name (T ω)))
    (hf : ∀ᵐ ω ∂μ, (range (M.name ω)).Finite) :
    MeasurePreserving (Prod.map T G) (M.law μ) (M.law μ) := by
  classical
  have hm : Measurable (Prod.map T G) := hT.measurable.prodMap hG
  refine ⟨hm,?_⟩; ext s hs
  rw [Measure.map_apply hm hs,M.law_apply _ (hs.preimage hm),M.law_apply _ hs,
    ← hT.lintegral_comp (f := fun ω ↦ M.choose ω s) ((Measure.measurable_coe hs).comp M.choose_measurable)]
  apply lintegral_congr_ae
  filter_upwards [hc,hf,hT.quasiMeasurePreserving.ae hf] with ω hcov hfin hfin'
  have he : M.options (T ω) = (M.options ω).image G := by
    apply Finset.coe_injective; rw [Finset.coe_image,M.coe_options hfin,M.coe_options hfin',hcov]
  rw [M.choose_apply _ hs,M.choose_apply _ (hs.preimage hm),he,
    Finset.card_image_of_injective _ hi,Finset.sum_image hi.injOn]
  rfl

end Menu

open SquareErgodic15
abbrev Site := ℤ × ℤ
abbrev Mask := Site → Bool

def move (g : Site) (m : Mask) : Mask := fun i ↦ m (g+i)

theorem move_inj (g : Site) : Injective (move g) := by
  intro a b he; funext i
  simpa [move] using congrFun he (-g+i)

theorem move_meas (g : Site) : Measurable (move g) := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (g+i)

/-- `rel` is usually the transitive closure of the relation that two occupied events share
a row. Reflexivity/transitivity and covariance are only needed almost everywhere. -/
structure Diagram (Ω : Type*) [MeasurableSpace Ω] where
  hot : Ω → Site → Prop
  rel : Ω → Site → Site → Prop
  hot_meas : ∀ i, Measurable (fun ω ↦ hot ω i)
  rel_meas : ∀ i j, Measurable (fun ω ↦ rel ω i j)

namespace Diagram
variable (C : Diagram Ω)

private abbrev en : ℕ ≃ Site := (Denumerable.eqv Site).symm
private theorem has_first (ω : Ω) : ∃ n, (∃ i, C.hot ω i) → C.hot ω (en n) := by
  by_cases h : ∃ i, C.hot ω i
  · obtain ⟨i,hi⟩ := h; exact ⟨en.symm i,fun _ ↦ by simpa using hi⟩
  · exact ⟨0,fun he ↦ False.elim (h he)⟩

private def anchor (ω : Ω) : Site := by classical exact en (Nat.find (C.has_first ω))
private theorem anchor_hot {ω} (h : ∃ i, C.hot ω i) : C.hot ω (C.anchor ω) := by
  classical exact Nat.find_spec (C.has_first ω) h

private theorem anchor_meas : Measurable C.anchor := by
  classical
  have hm (n : ℕ) : MeasurableSet {ω | (∃ i, C.hot ω i) → C.hot ω (en n)} :=
    measurableSet_setOfPred.mpr ((Measurable.exists C.hot_meas).imp (C.hot_meas _))
  exact (Measurable.of_discrete : Measurable (en : ℕ → Site)).comp (measurable_find C.has_first hm)

/-- Actual connected hot mask of a site. -/
def block (ω : Ω) (i : Site) : Mask := by classical exact fun j ↦ decide (C.hot ω j ∧ C.rel ω i j)

@[simp] lemma block_true {ω i j} : C.block ω i j = true ↔ C.hot ω j ∧ C.rel ω i j := by classical simp [block]

lemma block_meas (i : Site) : Measurable (fun ω ↦ C.block ω i) := by
  classical apply measurable_pi_iff.mpr; intro j
  apply measurable_to_bool; change MeasurableSet {ω | C.block ω i j = true}; simpa only [block_true] using
    (measurableSet_setOfPred.mpr <| (C.hot_meas j).and (C.rel_meas i j))

/-- A cold index names the first hot block, NOT a spurious empty block. If there are no
marks, every option is empty. This convention never changes the set of available marks. -/
def menu : Menu Ω Site Mask := by
  classical
  exact { name := fun ω i ↦ if C.hot ω i then C.block ω i else C.block ω (C.anchor ω),
          fallback := fun _ ↦ false,
          meas := fun i ↦ Measurable.ite (measurableSet_setOfPred.mpr (C.hot_meas i)) (C.block_meas i)
            ((measurable_from_prod_countable_left (f := fun p : Ω × Site ↦ C.block p.1 p.2)
              C.block_meas).comp (measurable_id.prodMk C.anchor_meas)) }

lemma menu_hot {ω i} (hi : C.hot ω i) : C.menu.name ω i = C.block ω i := by simp [menu,hi]

lemma range_hot {ω} (he : ∃ i, C.hot ω i) : range (C.menu.name ω) = C.block ω '' {i | C.hot ω i} := by
  classical ext m; constructor
  · rintro ⟨i,rfl⟩
    by_cases h : C.hot ω i
    · exact ⟨i,h,(C.menu_hot h).symm⟩
    · exact ⟨_,C.anchor_hot he,by simp [menu,h]⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨i,C.menu_hot hi⟩

lemma range_cold {ω} (he : ¬ ∃ i, C.hot ω i) : range (C.menu.name ω) = {fun _ ↦ false} := by
  classical
  have h (i) : ¬ C.hot ω i := fun hh ↦ he ⟨_,hh⟩
  have m (i) : C.menu.name ω i = fun _ ↦ false := by funext j; simp [menu,block,h]
  ext u; simp only [mem_range,mem_singleton_iff,m,exists_const,eq_comm]

/-- Finiteness from any (possibly sample-dependent, nonmeasurable) finite seed meeting
every hot component. `Equivalence` can be supplied by a symmetric path relation. -/
theorem finite_of_seed (ω : Ω) (hs : Equivalence (C.rel ω))
    (s : Finset Site) (h : ∀ i, C.hot ω i → ∃ j ∈ s, C.rel ω i j) :
    (range (C.menu.name ω)).Finite := by
  by_cases he : ∃ i, C.hot ω i
  · rw [C.range_hot he]; apply (s.finite_toSet.image (C.block ω)).subset
    rintro _ ⟨i,hi,rfl⟩; obtain ⟨j,hj,hr⟩ := h i hi
    refine ⟨j,hj,?_⟩; funext t; apply Bool.eq_iff_iff.mpr; simp only [block_true]
    exact and_congr_right fun _ ↦ ⟨fun ht ↦ hs.trans hr ht, fun ht ↦ hs.trans (hs.symm hr) ht⟩
  · rw [C.range_cold he]; exact finite_singleton _

variable {μ : Measure Ω}

/-- The joint law of a world and a chosen connected mask. -/
abbrev extension (μ : Measure Ω) := C.menu.law μ

/-- Exact covariance of the finite menu. The first hot name chosen internally need not
transform equivariantly: only the SET of names enters. -/
lemma transport {T : Ω → Ω} (g : Site) (ω : Ω)
    (hh : ∀ i, C.hot (T ω) i ↔ C.hot ω (g+i))
    (hr : ∀ i j, C.rel (T ω) i j ↔ C.rel ω (g+i) (g+j)) :
    move g '' range (C.menu.name ω) = range (C.menu.name (T ω)) := by
  have hb (i : Site) : move g (C.block ω (g+i)) = C.block (T ω) i := by
    funext j; apply Bool.eq_iff_iff.mpr; simp only [move,block_true,hh,hr]
  by_cases he : ∃ i, C.hot ω i
  · have hne : ∃ i, C.hot (T ω) i := by
      obtain ⟨i,hi⟩ := he; exact ⟨-g+i,(hh _).mpr (by simpa using hi)⟩
    rw [C.range_hot he,C.range_hot hne]
    ext y; constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨-g+i,(hh _).mpr (by simpa using hi),by simpa using (hb (-g+i)).symm⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨_,⟨g+i,(hh _).mp hi,rfl⟩,hb i⟩
  · have hne : ¬ ∃ i, C.hot (T ω) i := by rintro ⟨i,hi⟩; exact he ⟨_,(hh i).mp hi⟩
    rw [C.range_cold he,C.range_cold hne,Set.image_singleton]; rfl

/-- Lift the full lattice action and its stationary law. -/
def action (A : ZAction μ)
    (hh : ∀ g, ∀ᵐ ω ∂μ, ∀ i, C.hot (A.run g ω) i ↔ C.hot ω (g+i))
    (hr : ∀ g, ∀ᵐ ω ∂μ, ∀ i j, C.rel (A.run g ω) i j ↔ C.rel ω (g+i) (g+j))
    (hf : ∀ᵐ ω ∂μ, (range (C.menu.name ω)).Finite) : ZAction (C.extension μ) where
  run g := Prod.map (A.run g) (move g)
  zero_run := by ext ⟨ω,m⟩ : 2 <;> simp [A.zero_run]; ext i; simp [move]
  add_run p q := by intro ⟨ω,m⟩; simp [A.add_run]; ext i; simp [move,add_assoc]
  preserves g := C.menu.invariant _ _ _ (A.preserves g) (move_meas _) (move_inj _) (by
    filter_upwards [hh g,hr g] with ω h₁ h₂; exact C.transport g ω h₁ h₂) hf

/-- The mask is a true complete component if the sample has any old marks, and otherwise
is the empty mask. Hence induced subwebs lose no partners on any retained row. -/
theorem chosen (hf : ∀ᵐ ω ∂μ, (range (C.menu.name ω)).Finite) :
    ∀ᵐ z ∂(C.extension μ),
      (∃ i, C.hot z.1 i ∧ z.2 = C.block z.1 i) ∨ ((∀ i, ¬ C.hot z.1 i) ∧ z.2 = fun _ ↦ false) := by
  filter_upwards [C.menu.sampled_name μ hf] with z hz
  have hm : z.2 ∈ range (C.menu.name z.1) := hz
  by_cases he : ∃ i, C.hot z.1 i
  · rw [C.range_hot he] at hm; obtain ⟨i,hi,heq⟩ := hm; exact Or.inl ⟨i,hi,heq.symm⟩
  · rw [C.range_cold he] at hm; exact Or.inr ⟨fun i hi ↦ he ⟨i,hi⟩,hm⟩

/-- Positive root intensity does not depend on a uniform bound for the number of components. -/
theorem retained_pos (hf : ∀ᵐ ω ∂μ, (range (C.menu.name ω)).Finite)
    (hrefl : ∀ᵐ ω ∂μ, C.hot ω 0 → C.rel ω 0 0) (hp : 0 < μ {ω | C.hot ω 0}) :
    0 < C.extension μ {z | z.2 0 = true} := by
  apply C.menu.visits _ (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd) measurable_const) hf
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [hrefl] with ω hr hω
  exact ⟨0,(C.menu_hot hω) ▸ C.block_true.mpr ⟨hω,hr hω⟩⟩

/-- All retained sites lie in the same original component, and a retained site keeps
*every* hot site from its own component. -/
theorem saturated (hf : ∀ᵐ ω ∂μ, (range (C.menu.name ω)).Finite)
    (he : ∀ᵐ ω ∂μ, Equivalence (C.rel ω)) :
    ∀ᵐ z ∂(C.extension μ), ∀ x, z.2 x = true → ∀ y, z.2 y = true ↔ C.hot z.1 y ∧ C.rel z.1 x y := by
  filter_upwards [C.chosen hf,(C.menu.project μ).quasiMeasurePreserving.ae he] with z h hr
  obtain ⟨r,_,hm⟩|⟨_,hm⟩ := h
  · simp only [hm,block_true]
    exact fun x hx y ↦ and_congr_right fun _ ↦ ⟨fun hy ↦ hr.trans (hr.symm hx.2) hy,hr.trans hx.2⟩
  · simp [hm]

end Diagram

end
end Erdos101.Component15
