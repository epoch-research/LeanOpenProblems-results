import Submission.FlexProfile

/-! # Counted unit rosters and deterministic intrinsic frames
-/
noncomputable section
namespace E101FrameRoster
open Filter Set MeasureTheory TopologicalSpace E101FlexProfile

variable {Ω A I : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
structure UnitRoster (Ω A I : Type*) [MeasurableSpace Ω] [MeasurableSpace A] where
  tag : I → Ω → A
  cell : I → Set Ω
  htag : ∀ i, Measurable (tag i)
  hcell : ∀ i, MeasurableSet (cell i)

namespace UnitRoster
variable [Countable I] (R : UnitRoster Ω A I) (P : Measure Ω)

def law : Measure A := Measure.sum fun i => (P.restrict (R.cell i)).map (R.tag i)

def full (T : ℕ → Ω → Ω) (x : Ω) : Set A := {a | ∃ k i, T k x ∈ R.cell i ∧ R.tag i (T k x) = a}

theorem ae_law_cell {p : A → Prop} (hp : MeasurableSet {a | p a}) :
    (∀ᵐ a ∂(R.law P), p a) ↔ ∀ᵐ x ∂P, ∀ i, x∈R.cell i → p (R.tag i x) := by
  simp only [law,Measure.ae_sum_iff,ae_map_iff (R.htag _).aemeasurable hp,ae_restrict_iff' (R.hcell _),ae_all_iff]

variable (T : ℕ → Ω → Ω) (T0 : T 0 = id) (hT : ∀ k, MeasurePreserving (T k) P P)
include T0 hT in
theorem ae_law_full {p : A → Prop} (hp : MeasurableSet {a | p a}) :
    (∀ᵐ a ∂(R.law P), p a) ↔ ∀ᵐ x ∂P, ∀ a ∈ R.full T x, p a := by
  rw [R.ae_law_cell P hp]
  constructor
  · intro h
    have hh := ae_all_iff.mpr fun k => (hT k).quasiMeasurePreserving.ae h
    filter_upwards [hh] with x hx a ha
    obtain ⟨k,i,hi,rfl⟩ := ha
    exact hx k i hi
  · intro h;filter_upwards [h] with x hx i hi
    apply hx;exact ⟨0,i,by simpa [T0],by simp [T0]⟩

include hT in
theorem measurable_hit {p : A → Prop} (hp : MeasurableSet {a | p a}) :
    MeasurableSet {x | ∃ a ∈ R.full T x, p a} := by
  have eq : {x | ∃ a ∈ R.full T x, p a} =
      ⋃ k : ℕ, ⋃ i : I, (T k ⁻¹' R.cell i) ∩ ((R.tag i ∘ T k) ⁻¹' {a | p a}) := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,Function.comp_apply]
    exact ⟨fun ⟨_,⟨k,i,h,rfl⟩,hi⟩ => ⟨k,i,h,hi⟩,fun ⟨k,i,h,hi⟩ => ⟨_,⟨k,i,h,rfl⟩,hi⟩⟩
  rw [eq];exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun i =>
    ((R.hcell i).preimage (hT k).measurable).inter (hp.preimage ((R.htag i).comp (hT k).measurable))

variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
variable (G : Type*) [VAdd G Ω] [ErgodicVAdd G Ω P]
variable (inv : ∀ t : G, ∀ᵐ x ∂P, R.full T (t+ᵥx)=R.full T x)
include T0 hT inv in
/-- All positive-mass open readout neighborhoods are hit in a typical *single* sample,
simultaneously. Therefore the common full support is contained in its roster closure. -/
theorem ae_support_le_closure (f : A → Y) (hf : Measurable f) :
    ∀ᵐ x ∂P, ((R.law P).map f).support ⊆ closure (f '' R.full T x) := by
  let μ := (R.law P).map f
  have vis (U : Set Y) (hU : IsOpen U) (mu : μ U ≠ 0) : ∀ᵐ x ∂P, ∃ a ∈ R.full T x, f a∈U := by
    let hit := {x | ∃ a ∈ R.full T x, f a∈U}
    have hh : MeasurableSet hit := R.measurable_hit P T hT (hU.measurableSet.preimage hf)
    have hl (t : G) : (fun x => t+ᵥx) ⁻¹' hit =ᵐ[P] hit := by
      filter_upwards [inv t] with x hx
      change (∃ a ∈ R.full T (t+ᵥx), f a∈U) = (∃ a ∈ R.full T x, f a∈U)
      rw [hx]
    rcases eventuallyConst_set.mp (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq hh hl) with h|h
    · exact h
    exfalso;apply mu
    change (R.law P).map f U=0
    rw [Measure.map_apply hf hU.measurableSet]
    have av : ∀ᵐ a ∂(R.law P), f a∉U :=
      (R.ae_law_full P T T0 hT (hU.measurableSet.preimage hf).compl).2
        (h.mono fun x hx a ha hfa => hx ⟨a,ha,hfa⟩)
    change (R.law P) {a | f a∈U}=0
    simpa using ae_iff.mp av
  have hh : ∀ᵐ x ∂P, ∀ B : countableBasis Y, μ B.val ≠ 0 → ∃ a ∈ R.full T x, f a∈B.val := by
    apply ae_all_iff.2;intro B
    by_cases h : μ B.val=0
    · simp [h]
    · exact (vis B.val (isOpen_of_mem_countableBasis B.property) h).mono fun _ hx _ => hx
  filter_upwards [hh] with x hx y hy
  rw [mem_closure_iff]
  intro U hU hyU
  obtain ⟨B,hB,hyB,hBU⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hyU hU
  have hb := (Measure.mem_support_iff_forall y).mp hy B ((isOpen_of_mem_countableBasis hB).mem_nhds hyB)
  obtain ⟨a,ha,hfa⟩ := hx ⟨B,hB⟩ hb.ne'
  exact ⟨f a,hBU hfa,mem_image_of_mem _ ha⟩

include T0 hT inv in
/-- Measurable type maps may be nonlinear. A fit of the full roster in one of an arbitrary
family of closed sets yields one deterministic a.e. fit under the unary law, without a
selection or measurability hypothesis on the family. -/
theorem exists_common_closed [NeZero P] {Θ : Type*} (f : A → Y) (hf : Measurable f)
    (C : Θ → Set Y) (hc : ∀ θ, IsClosed (C θ))
    (hfit : ∀ᵐ x ∂P, ∃ θ, ∀ a ∈ R.full T x, f a∈C θ) : ∃ θ, ∀ᵐ a ∂(R.law P), f a∈C θ := by
  obtain ⟨x,⟨hs,θ,hθ⟩⟩ := ((R.ae_support_le_closure P T T0 hT G inv f hf).and hfit).exists
  have incl : closure (f '' R.full T x) ⊆ C θ := closure_minimal (image_subset_iff.mpr hθ) (hc θ)
  have hsupp : ∀ᵐ y ∂((R.law P).map f), y∈((R.law P).map f).support := Measure.support_mem_ae
  exact ⟨θ,ae_of_ae_map hf.aemeasurable (hsupp.mono fun _ hy => incl (hs hy))⟩

section Frames
variable {J : Type*} [Countable J] (E : UnitRoster Ω (Fin 4 → A) J)

include T0 hT in
/-- If every active line occurs at some mark, its type law is absolutely continuous w.r.t.
the sum of the four true event marginals. No quantitative intensity estimate is required. -/
theorem unary_ac_event_marginals (covered : ∀ᵐ x ∂P, ∀ a ∈ R.full T x,
    ∃ e ∈ E.full T x, ∃ i, e i = a) :
    R.law P ≪ Measure.sum (fun i : Fin 4 => (E.law P).map fun e => e i) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_
  have zero : ∀ᵐ a ∂(Measure.sum (fun i : Fin 4 => (E.law P).map fun e => e i)), a∉s := by
    simpa [ae_iff] using hnull
  have ee : ∀ᵐ e ∂(E.law P), ∀ i, e i∉s := ae_all_iff.2 fun i =>
    ae_of_ae_map (measurable_pi_apply i).aemeasurable (Measure.ae_sum_iff.mp zero i)
  have hm : MeasurableSet {e : Fin 4 → A | ∀ i, e i∉s} := by
    rw [ofPred_forall];exact MeasurableSet.iInter fun i => (hs.preimage (measurable_pi_apply i)).compl
  have hE := (E.ae_law_full P T T0 hT hm).1 ee
  have hA : ∀ᵐ a ∂(R.law P), a∉s := (R.ae_law_full P T T0 hT hs.compl).2 <| by
    filter_upwards [hE,covered] with x hx hc a ha
    obtain ⟨e,he,i,rfl⟩ := hc a ha
    exact hx e he i
  simpa [ae_iff] using hA

def lineNeighbor (F : Set (Fin 4 → A)) (a b : A) : Prop := ∃ e ∈ F, ∃ i j, e i=a ∧ e j=b

omit [MeasurableSpace A] in
private theorem same_of_connected {F : Set (Fin 4 → A)} {p : A → ℝ} (h : ∀ e∈F, ∀ i j, p (e i)=p (e j))
    {a b : A} (hab : Relation.ReflTransGen (lineNeighbor F) a b) : p a=p b := by
  induction hab with
  | refl => rfl
  | tail _ htail ih => obtain ⟨e,he,i,j,rfl,rfl⟩ := htail; exact ih.trans (h e he i j)

theorem measurable_affine {m f : A → ℝ} (hm : Measurable m) (hf : Measurable f) :
    MeasurableSet {e : Fin 4 → A | ∃ c k : ℝ, ∀ i, f (e i) = c + k * m (e i)} := by
  let K (i : Fin 4) (e : Fin 4 → A) := (f (e i)-f (e 0))/(m (e i)-m (e 0))
  have hK (i) : Measurable (K i) := ((hf.comp (measurable_pi_apply i)).sub (hf.comp (measurable_pi_apply 0))).div
    ((hm.comp (measurable_pi_apply i)).sub (hm.comp (measurable_pi_apply 0)))
  have iff (e : Fin 4 → A) : (∃ c k : ℝ, ∀ i, f (e i) = c + k * m (e i)) ↔
      (∀ i, f (e i)=f (e 0)) ∨ ∃ i, ∀ j, f (e j) = f (e 0)-K i e*m (e 0)+K i e*m (e j) := by
    constructor
    · rintro ⟨c,k,hck⟩;by_cases hh : ∃ i, m (e i) ≠ m (e 0)
      · obtain ⟨i,hi⟩ := hh;right;refine ⟨i,?_⟩
        have eqk : K i e=k := by apply (div_eq_iff (sub_ne_zero.mpr hi)).mpr;rw [hck i,hck 0];ring
        intro j;rw [hck j,hck 0,eqk];ring
      · left;push Not at hh;intro i;rw [hck i,hck 0,hh i]
    · rintro (h | ⟨i,hi⟩)
      · exact ⟨f (e 0),0,fun i => by simpa using h i⟩
      · exact ⟨_,K i e,hi⟩
  simp_rw [iff,ofPred_or]
  apply MeasurableSet.union
  · rw [ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      (hf.comp (measurable_pi_apply i)) (hf.comp (measurable_pi_apply 0))
  · rw [ofPred_exists];apply MeasurableSet.iUnion;intro i;rw [ofPred_forall];apply MeasurableSet.iInter;intro j
    exact measurableSet_eq_fun (hf.comp (measurable_pi_apply j))
      (((hf.comp (measurable_pi_apply 0)).sub ((hK i).mul (hm.comp (measurable_pi_apply 0)))).add
        ((hK i).mul (hm.comp (measurable_pi_apply j))))

include T0 hT inv in
/-- If the geometric rich graph is connected and the bounded intrinsic flex frame fits
samplewise, the **same** linear coefficients work on the unary intensity. The fit need
not be chosen measurably in the sample. Projected tag rosters can include duplicates. -/
theorem intrinsicFrame_of_connected [NeZero P] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {g : A → F} (hg : Measurable g)
    {m : A → ℝ} (hm : Measurable m)
    (hconn : ∀ᵐ x ∂P, ∀ a ∈ R.full T x, ∀ b ∈ R.full T x,
      Relation.ReflTransGen (lineNeighbor (E.full T x)) a b)
    (span : ∀ f : A → ℝ, Measurable f → (∃ B : ℝ, ∀ᵐ x ∂P, ∀ a ∈ R.full T x, |f a| ≤ B) →
      (∀ᵐ x ∂P, ∀ e ∈ E.full T x, ∃ c k : ℝ, ∀ i, f (e i)=c+k*m (e i)) →
      ∀ᵐ x ∂P, ∃ L : F →ₗ[ℝ] ℝ, ∀ a ∈ R.full T x, f a=L (g a)) :
    IntrinsicFrame (R.law P) (E.law P) m g := by
  constructor
  · intro f hf hB hAff
    obtain ⟨B,hB⟩ := hB
    have hs := span f hf ⟨B,(R.ae_law_full P T T0 hT (measurableSet_le hf.abs measurable_const)).1 hB⟩
      ((E.ae_law_full P T T0 hT (measurable_affine hm hf)).1 hAff)
    exact R.exists_common_closed P T T0 hT G inv (fun a => (g a,f a)) (hg.prodMk hf)
      (fun L : F →ₗ[ℝ] ℝ => {z : F × ℝ | z.2=L z.1})
      (fun L => isClosed_eq continuous_snd (L.continuous_of_finiteDimensional.comp continuous_fst)) hs
  · intro f hf _ hconst
    have mes : MeasurableSet {e : Fin 4 → A | ∀ i j, f (e i)=f (e j)} := by
      simp_rw [ofPred_forall]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun (hf.comp (measurable_pi_apply i)) (hf.comp (measurable_pi_apply j))
    apply R.exists_common_closed P T T0 hT G inv f hf (fun c : ℝ => {y | y=c})
      (fun _ => isClosed_eq continuous_id continuous_const)
    filter_upwards [hconn,(E.ae_law_full P T T0 hT mes).1 hconst] with x hx he
    by_cases h : (R.full T x).Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨f a,fun b hb => same_of_connected he (hx b hb a ha)⟩
    · exact ⟨0,fun b hb => False.elim (h ⟨b,hb⟩)⟩

end Frames
end UnitRoster
end E101FrameRoster
