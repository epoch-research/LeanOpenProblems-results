import FormalConjecturesUtil

/-! Discrete Palm intensity for variable token sets at each site of a stationary countable
lattice. A bijective token transport preserves this intensity under re-rooting. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace Erdos104.DiscretePalm
variable {Ω G ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSpace κ]

/-- The (unnormalized) Palm measure of all tokens active at the origin. Distinct tokens may
occupy the same spatial site. `A i` denotes the event that token `i` is present at the origin. -/
noncomputable def palm (μ : Measure Ω) (A : ι → Set Ω) : Measure (Ω × ι) :=
  Measure.sum fun i => Measure.map (fun ω => (ω, i)) (μ.restrict (A i))

lemma palm_apply (μ : Measure Ω) (A : ι → Set Ω) {s : Set (Ω × ι)} (hs : MeasurableSet s) :
    palm μ A s = ∑' i, μ {ω | (ω,i) ∈ s ∧ ω ∈ A i} := by
  rw [palm, Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [Measure.map_apply measurable_prodMk_right hs,
    Measure.restrict_apply (measurable_prodMk_right hs)]
  rfl

/-- Under a conull Palm assertion, at almost every configuration it holds for every token
at the origin. This requires no measurability of the asserted predicate. -/
lemma ae_palm_iff [Countable ι] [MeasurableSingletonClass ι] {μ : Measure Ω} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {p : Ω × ι → Prop} :
    (∀ᵐ u ∂palm μ A, p u) ↔ ∀ᵐ ω ∂μ, ∀ i, ω ∈ A i → p (ω,i) := by
  rw [palm, Measure.ae_sum_iff, ae_all_iff]
  exact forall_congr' fun i => (measurableEmbedding_prod_mk_right i).ae_map_iff.trans
    (ae_restrict_iff' (hA i))

/-- The pathwise conull assertion holds at all tokens, even after any of countably many
fixed (nonsingular) changes of spatial root. -/
lemma ae_all_shifts [Countable G] [Countable ι] [MeasurableSingletonClass ι] {μ : Measure Ω}
    {τ : G → Ω → Ω} (hτ : ∀ z, MeasurePreserving (τ z) μ μ) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {p : Ω × ι → Prop} (hp : ∀ᵐ u ∂palm μ A, p u) :
    ∀ᵐ ω ∂μ, ∀ z i, τ z ω ∈ A i → p (τ z ω,i) :=
  ae_all_iff.mpr fun z => (hτ z).quasiMeasurePreserving.tendsto_ae.eventually
    ((ae_palm_iff hA).mp hp)

/-- Expected mass per unit area = total weighted Palm mass of the rooted token. -/
lemma lintegral_palm [Countable ι] {μ : Measure Ω} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {f : Ω × ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂palm μ A = ∫⁻ ω, ∑' i, (A i).indicator (fun v => f (v,i)) ω ∂μ := by
  rw [palm, lintegral_sum_measure, lintegral_tsum]
  · refine tsum_congr fun i => ?_
    exact (lintegral_map hf measurable_prodMk_right).trans (lintegral_indicator (hA i) _).symm
  · exact fun i => ((hf.comp measurable_prodMk_right).indicator (hA i)).aemeasurable

lemma palm_univ [Countable ι] {μ : Measure Ω} {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    palm μ A univ = ∫⁻ ω, ∑' i, (A i).indicator 1 ω ∂μ := by
  change _ = ∫⁻ ω, ∑' i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
  simpa only [lintegral_one] using lintegral_palm (μ := μ) hA (measurable_const (a := (1 : ℝ≥0∞)))

lemma measurable_active [Countable ι] [MeasurableSingletonClass ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) : MeasurableSet {u : Ω × ι | u.1 ∈ A u.2} := by
  have hh : {u : Ω × ι | u.1 ∈ A u.2} = ⋃ i, A i ×ˢ {i} := by ext p; simp
  rw [hh]
  exact MeasurableSet.iUnion fun i => (hA i).prod (measurableSet_singleton i)

section Transport
variable [MeasurableSpace G] [AddGroup G] [Countable G] [MeasurableSingletonClass G]
    [Countable ι] [Countable κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ]
    {τ : G → Ω → Ω} {μ : Measure Ω}

/-- Palm re-rooting when `n` tells each token how far to move, and its new token label. -/
def reroot (τ : G → Ω → Ω) (n : Ω × ι → G × κ) (p : Ω × ι) : Ω × κ :=
  (τ (n p).1 p.1, (n p).2)

omit [AddGroup G] [Countable ι] [Countable κ] [MeasurableSingletonClass ι] [MeasurableSingletonClass κ] in
lemma measurable_reroot (hτ : ∀ g, Measurable (τ g)) {n : Ω × ι → G × κ}
    (hn : Measurable n) : Measurable (reroot τ n) := by
  have h : Measurable (fun u : G × Ω => τ u.1 u.2) := measurable_from_prod_countable_right hτ
  exact (h.comp (hn.fst.prodMk measurable_fst)).prodMk hn.snd

private lemma slice {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) {t : Set Ω} (ht : MeasurableSet t) {g : Ω → α} (hg : Measurable g) :
    μ t = ∑' u, μ {ω | ω ∈ t ∧ g ω = u} := by
  have heq : t = ⋃ u : α, {ω | ω ∈ t ∧ g ω = u} := by ext ω; simp
  rw [heq, measure_iUnion]
  · apply tsum_congr
    intro u
    apply congrArg μ
    ext ω
    simp
  · intro u v hne
    exact Set.disjoint_left.mpr fun _ hu hv => hne (hu.2.symm.trans hv.2)
  · exact fun u => ht.inter (hg (measurableSet_singleton u))

/-- Palm transport for any covariant bijection sending origin token `i` to `j` at site `d`,
with inverse a backwards displacement: the only consistency assumption is local. One can
apply this to mark-successors, to unit-time successors, or to a redistribution of every
unit of a Manhattan jump from its start to the corresponding interpolated lattice vertex. -/
theorem measurePreserving_reroot (hτ : ∀ d, MeasurePreserving (τ d) μ μ)
    {A : ι → Set Ω} {B : κ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hB : ∀ j, MeasurableSet (B j)) {n : Ω × ι → G × κ} {p : Ω × κ → G × ι}
    (hn : Measurable n) (hp : Measurable p)
    (hbij : ∀ ω i d j, (ω ∈ A i ∧ n (ω,i) = (d,j)) ↔
      τ d ω ∈ B j ∧ p (τ d ω,j) = (-d,i)) :
    MeasurePreserving (reroot τ n) (palm μ A) (palm μ B) := by
  classical
  have hT := measurable_reroot (fun d => (hτ d).measurable) hn
  refine ⟨hT, ?_⟩
  ext s hs
  rw [Measure.map_apply hT hs, palm_apply _ _ (hT hs), palm_apply _ _ hs]
  let recv (j : κ) (v : G × ι) := {ω | ((ω,j) ∈ s ∧ ω ∈ B j) ∧ p (ω,j) = v}
  have hmrecv (j : κ) (v : G × ι) : MeasurableSet (recv j v) :=
    ((measurable_prodMk_right hs).inter (hB j)).inter
      ((hp.comp measurable_prodMk_right) (measurableSet_singleton v))
  have part (i : ι) : μ {ω | (ω,i) ∈ (reroot τ n) ⁻¹' s ∧ ω ∈ A i} =
      ∑' (d : G) (j : κ), μ (recv j (-d,i)) := by
    rw [slice μ (t := {ω | (ω,i) ∈ (reroot τ n) ⁻¹' s ∧ ω ∈ A i})
      (((measurable_prodMk_right (y := i)) (hT hs)).inter (hA i))
      (hn.comp measurable_prodMk_right : Measurable (fun ω => n (ω,i))),
      ← ENNReal.tsum_prod' (f := fun u : G × κ => μ (recv u.2 (-u.1,i)))]
    apply tsum_congr
    rintro ⟨d,j⟩
    rw [← (hτ d).measure_preimage (hmrecv j (-d,i)).nullMeasurableSet]
    apply congrArg μ
    ext ω
    constructor
    · rintro ⟨⟨hsω,ha⟩,hni⟩
      change n (ω,i) = (d,j) at hni
      change reroot τ n (ω,i) ∈ s at hsω
      obtain ⟨hb,hp⟩ := (hbij ω i d j).mp ⟨ha,hni⟩
      exact ⟨⟨by simpa [reroot,hni] using hsω,hb⟩,hp⟩
    · rintro ⟨⟨hsω,hb⟩,hp⟩
      obtain ⟨ha,hni⟩ := (hbij ω i d j).mpr ⟨hb,hp⟩
      exact ⟨⟨by simpa [reroot,hni] using hsω,ha⟩,hni⟩
  simp_rw [part]
  calc
    (∑' (i : ι) (d : G) (j : κ), μ (recv j (-d,i))) =
      ∑' (j : κ) (d : G) (i : ι), μ (recv j (-d,i)) := by
        rw [ENNReal.tsum_comm (f := fun i d => ∑' j, μ (recv j (-d,i)))]
        simp_rw [ENNReal.tsum_comm (f := fun i j => μ (recv j (-_,i)))]
        rw [ENNReal.tsum_comm]
    _ = ∑' (j : κ), μ {ω | (ω,j) ∈ s ∧ ω ∈ B j} := by
      refine tsum_congr fun j => ?_
      rw [show (∑' (d : G) (i : ι), μ (recv j (-d,i))) = ∑' (d : G) (i : ι), μ (recv j (d,i))
        from (Equiv.neg G).tsum_eq (fun d => ∑' i, μ (recv j (d,i))),
        ← ENNReal.tsum_prod' (f := fun v => μ (recv j v))]
      exact (slice μ ((measurable_prodMk_right hs).inter (hB j))
        (hp.comp measurable_prodMk_right : Measurable (fun ω => p (ω,j)))).symm

end Transport

/-- Palm measure normalized to total mass one when the intensity is finite and positive. -/
noncomputable def palmProb (μ : Measure Ω) (A : ι → Set Ω) : Measure (Ω × ι) :=
  ((palm μ A) univ)⁻¹ • palm μ A

lemma palmProb_isProbabilityMeasure {μ : Measure Ω} {A : ι → Set Ω}
    (h₁ : palm μ A univ ≠ 0) (h₂ : palm μ A univ ≠ ∞) : IsProbabilityMeasure (palmProb μ A) :=
  ⟨by rw [palmProb, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h₁ h₂]⟩

lemma ae_palmProb_iff {μ : Measure Ω} {A : ι → Set Ω} (h : palm μ A univ ≠ ∞) {p : Ω × ι → Prop} :
    (∀ᵐ u ∂palmProb μ A, p u) ↔ ∀ᵐ u ∂palm μ A, p u :=
  Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr h)

section Equiv
variable [AddGroup G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
    [Countable ι] [MeasurableSingletonClass ι] {A : ι → Set Ω} {τ : G → Ω → Ω}

/-- A doubly infinite token shift specified by its forward/backward displacements and local
consistency on active tokens. Inactive tokens need not have meaningful displacements. -/
structure Shift (τ : G → Ω → Ω) (A : ι → Set Ω) where
  next : Ω × ι → G × ι
  prev : Ω × ι → G × ι
  next_meas : Measurable next
  prev_meas : Measurable prev
  active_meas : ∀ i, MeasurableSet (A i)
  reroot_meas : ∀ z, Measurable (τ z)
  shift_neg : ∀ z ω, τ (-z) (τ z ω) = ω
  balance : ∀ ω i z j, (ω ∈ A i ∧ next (ω,i) = (z,j)) ↔
    τ z ω ∈ A j ∧ prev (τ z ω,j) = (-z,i)

variable (S : Shift τ A)

omit [Countable G] [MeasurableSingletonClass G] [Countable ι] [MeasurableSingletonClass ι] in
lemma Shift.balance_rev (ω : Ω) (i : ι) (z : G) (j : ι) :
    (ω ∈ A i ∧ S.prev (ω,i) = (z,j)) ↔
    τ z ω ∈ A j ∧ S.next (τ z ω,j) = (-z,i) := by
  simpa only [S.shift_neg, neg_neg] using (S.balance (τ z ω) j (-z) i).symm

open scoped Classical in
/-- Extend a move by the identity on inactive tokens. -/
noncomputable def move (τ : G → Ω → Ω) (A : ι → Set Ω) (n : Ω × ι → G × ι)
    (u : Ω × ι) : Ω × ι := if u.1 ∈ A u.2 then reroot τ n u else u

omit [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSpace G] [Countable G]
    [MeasurableSingletonClass G] [Countable ι] [MeasurableSingletonClass ι] in
private lemma move_leftInv {n p : Ω × ι → G × ι}
    (hτ : ∀ z ω, τ (-z) (τ z ω) = ω)
    (h : ∀ ω i z j, (ω ∈ A i ∧ n (ω,i) = (z,j)) ↔
      τ z ω ∈ A j ∧ p (τ z ω,j) = (-z,i)) :
    Function.LeftInverse (move τ A p) (move τ A n) := by
  classical
  rintro ⟨ω,i⟩
  by_cases hi : ω ∈ A i
  · obtain ⟨z,j,hz⟩ : ∃ z j, n (ω,i) = (z,j) := ⟨_,_,rfl⟩
    obtain ⟨ha,hp⟩ := (h ω i z j).mp ⟨hi,hz⟩
    simp [move,reroot,hi,hz,ha,hp,hτ]
  · simp [move,hi]

/-- The actual invertible transformation to use with bilateral ergodic averages. -/
noncomputable def Shift.equiv : (Ω × ι) ≃ᵐ (Ω × ι) where
  toFun := move τ A S.next
  invFun := move τ A S.prev
  left_inv := move_leftInv S.shift_neg S.balance
  right_inv := move_leftInv S.shift_neg S.balance_rev
  measurable_toFun := Measurable.ite (measurable_active S.active_meas)
    (measurable_reroot S.reroot_meas S.next_meas) measurable_id
  measurable_invFun := Measurable.ite (measurable_active S.active_meas)
    (measurable_reroot S.reroot_meas S.prev_meas) measurable_id

lemma Shift.equiv_apply_of_active {ω : Ω} {i : ι} (h : ω ∈ A i) :
    S.equiv (ω,i) = (τ (S.next (ω,i)).1 ω, (S.next (ω,i)).2) := by
  change move τ A _ _ = _
  simp [move, reroot, h]

lemma Shift.preserves {μ : Measure Ω} (hτ : ∀ d, MeasurePreserving (τ d) μ μ) :
    MeasurePreserving S.equiv (palm μ A) (palm μ A) := by
  apply (measurePreserving_reroot hτ S.active_meas S.active_meas S.next_meas S.prev_meas
    S.balance).congr S.equiv.measurable
  refine (ae_palm_iff S.active_meas).mpr ?_
  exact ae_of_all _ fun _ _ h => (S.equiv_apply_of_active h).symm

lemma Shift.preservesProb {μ : Measure Ω} (hτ : ∀ d, MeasurePreserving (τ d) μ μ) :
    MeasurePreserving S.equiv (palmProb μ A) (palmProb μ A) :=
  (S.preserves hτ).smul_measure _

end Equiv
end Erdos104.DiscretePalm
