import Submission.Stationary17

/-!
# Palm transport along a stationary matching of countably many roles

At a root with several occurrences, **each role counts once**. `law` is the
unnormalized measure on configuration–role pairs. An edge tile `i` specifies
an event in the source configuration, a source and target role, and a signed
lattice displacement. In the target frame its event is read after the shift
by the *negative* displacement.

`exists_transport` constructs a measurable permutation realizing the tiles in
both directions almost surely and preserving `law`. No ergodicity, choice of
strand representatives, or finite bound on the number of roles is needed.
`probability` normalizes a positive finite intensity; `ae_law_iff_all_roots`
transfers conull trajectory properties back to all occurrences in an area sample.
-/

open MeasureTheory Filter Set
open scoped ENNReal Function

namespace Erdos104.Stationary.Palm

variable {Ω L I X : Type*} [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace X]

/-- Re-root at `u`. The sign and composition convention agrees with `Stationary.shift`. -/
structure Action (μ : Measure Ω) where
  atSite : Grid → Ω → Ω
  at_zero : ∀ x, atSite 0 x = x
  at_add : ∀ u v x, atSite (u + v) x = atSite v (atSite u x)
  preserving : ∀ u, MeasurePreserving (atSite u) μ μ

/-- Use the exact re-rooting of a countable bit configuration. -/
def Action.ofConf {J : Type*} [Countable J] {μ : Measure (Conf J)}
    (h : ∀ u, MeasurePreserving (shift u) μ μ) : Action μ :=
  ⟨shift, shift_zero, shift_add, h⟩

variable {μ : Measure Ω}

@[simp] theorem Action.undo (a : Action μ) (u : Grid) (x : Ω) :
    a.atSite (-u) (a.atSite u x) = x := by rw [← a.at_add, add_neg_cancel, a.at_zero]

@[simp] theorem Action.redo (a : Action μ) (u : Grid) (x : Ω) :
    a.atSite u (a.atSite (-u) x) = x := by rw [← a.at_add, neg_add_cancel, a.at_zero]

/-- The occurrence set in the tagged space; overlaps of *different* roles do not cancel. -/
def rooted (A : L → Set Ω) : Set (Ω × L) := {z | z.1 ∈ A z.2}

/-- Area law times counting measure, restricted to actual roles at the root. -/
noncomputable def law (μ : Measure Ω) (A : L → Set Ω) : Measure (Ω × L) :=
  (μ.prod Measure.count).restrict (rooted A)

/-- Total occurrence intensity (possibly zero or infinite). -/
noncomputable def intensity (μ : Measure Ω) (A : L → Set Ω) : ℝ≥0∞ := ∑' l, μ (A l)

/-- Exact Campbell first moment, also useful for a cost attached to each edge tile. -/
theorem lintegral_weighted_count [Countable I] (B : I → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (w : I → ℝ≥0∞) :
    ∫⁻ x, ∑' i, (B i).indicator (fun _ => w i) x ∂μ = ∑' i, w i * μ (B i) := by
  rw [lintegral_tsum (fun i => (measurable_const.indicator (hB i)).aemeasurable)]
  simp [lintegral_indicator, hB]

omit [MeasurableSpace L] in
/-- Finite intensity gives local finiteness at *all* sites of almost every configuration. -/
theorem ae_finite_roles [Countable L] (a : Action μ) {A : L → Set Ω} (h : intensity μ A ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ u, {l | a.atSite u x ∈ A l}.Finite :=
  ae_all_iff.2 fun u => (a.preserving u).quasiMeasurePreserving.ae (ae_finite_setOfPred_mem h)

section CountableRoles
variable [Countable L] [MeasurableSingletonClass L] [SFinite μ] {A : L → Set Ω}

private theorem slice_restrict (s : Set Ω) (l : L) :
    (μ.prod Measure.count).restrict (s ×ˢ {l}) = (μ.restrict s).prod (Measure.dirac l) := by
  rw [← Measure.prod_restrict, Measure.restrict_singleton, Measure.count_singleton, one_smul]

/-- The explicit Palm sum. No mutual disjointness of the `A l` in `Ω` is assumed. -/
theorem law_eq_sum (hA : ∀ l, MeasurableSet (A l)) :
    law μ A = Measure.sum (fun l => (μ.restrict (A l)).prod (Measure.dirac l)) := by
  have hU : rooted A = ⋃ l, A l ×ˢ {l} := by ext ⟨x,l⟩; simp [rooted]
  have hd : Pairwise (Disjoint on (fun l => A l ×ˢ {l})) := fun i j hij =>
    Set.disjoint_prod.2 (Or.inr (Set.disjoint_singleton.2 hij))
  rw [law, hU, Measure.restrict_iUnion hd (fun l => (hA l).prod (measurableSet_singleton l))]
  simp only [slice_restrict]

theorem law_univ (hA : ∀ l, MeasurableSet (A l)) : law μ A univ = intensity μ A := by
  rw [law_eq_sum hA, Measure.sum_apply _ MeasurableSet.univ]
  simp [intensity, Measure.prod_dirac, Measure.map_apply measurable_prodMk_right]

/-- Countable Campbell null-set criterion; `p` itself need not be measurable. -/
theorem ae_law_iff (hA : ∀ l, MeasurableSet (A l)) {p : Ω × L → Prop} :
    (∀ᵐ z ∂law μ A, p z) ↔ ∀ l, ∀ᵐ x ∂μ, x ∈ A l → p (x,l) := by
  rw [law_eq_sum hA, Measure.ae_sum_iff]
  apply forall_congr'
  intro l
  rw [Measure.prod_dirac, (measurableEmbedding_prod_mk_right l).ae_map_iff, ae_restrict_iff' (hA l)]

/-- A conull test under occurrence Palm holds simultaneously at every site and
role of almost every unrooted sample. No measurability of the test is required. -/
theorem ae_law_iff_all_roots (a : Action μ) (hA : ∀ l, MeasurableSet (A l)) {p : Ω × L → Prop} :
    (∀ᵐ z ∂law μ A, p z) ↔ ∀ᵐ x ∂μ, ∀ u l, a.atSite u x ∈ A l → p (a.atSite u x,l) := by
  rw [ae_law_iff hA]
  constructor
  · intro h
    exact ae_all_iff.2 fun u => ae_all_iff.2 fun l => (a.preserving u).quasiMeasurePreserving.ae (h l)
  · intro h l
    filter_upwards [h] with x hx
    simpa only [a.at_zero] using hx 0 l

/-- The step Palm probability, defined only after proving that intensity is positive and finite. -/
noncomputable def probability (μ : Measure Ω) [SFinite μ] (A : L → Set Ω)
    (hA : ∀ l, MeasurableSet (A l)) (h0 : intensity μ A ≠ 0) (hfin : intensity μ A ≠ ∞) :
    ProbabilityMeasure (Ω × L) :=
  ⟨(intensity μ A)⁻¹ • law μ A, ⟨by simpa [law_univ hA] using ENNReal.inv_mul_cancel h0 hfin⟩⟩

theorem preserving_probability {T : Ω × L → Ω × L} (hT : MeasurePreserving T (law μ A) (law μ A))
    (hA : ∀ l, MeasurableSet (A l)) (h0 : intensity μ A ≠ 0) (hfin : intensity μ A ≠ ∞) :
    MeasurePreserving T (probability μ A hA h0 hfin : Measure _) (probability μ A hA h0 hfin) :=
  hT.smul_measure _

theorem ae_probability (hA : ∀ l, MeasurableSet (A l)) (h0 : intensity μ A ≠ 0)
    (hfin : intensity μ A ≠ ∞) : ae (probability μ A hA h0 hfin : Measure _) = ae (law μ A) :=
  Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr hfin) _
end CountableRoles

/- ### Measurable gluing on a countable exact partition -/

private noncomputable def paste (S : I → Set X) (f : I → X → X) (x : X) : X := by
  classical exact if h : ∃ i, x ∈ S i then f h.choose x else x

omit [MeasurableSpace X] in
private theorem paste_hit {S : I → Set X} (hd : Pairwise (Disjoint on S)) (f : I → X → X)
    {i : I} {x : X} (hx : x ∈ S i) : paste S f x = f i x := by
  classical
  have h : ∃ j, x ∈ S j := ⟨i, hx⟩
  have hi : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) h.choose_spec hx
  simp [paste, h, hi]

omit [MeasurableSpace X] in
private theorem paste_miss {S : I → Set X} (f : I → X → X) {x : X} (hx : x ∉ ⋃ i, S i) :
    paste S f x = x := by classical simp [paste, mt mem_iUnion.2 hx]

private theorem measurable_paste [Countable I] {S : I → Set X} {f : I → X → X}
    (hd : Pairwise (Disjoint on S)) (hS : ∀ i, MeasurableSet (S i)) (hf : ∀ i, Measurable (f i)) :
    Measurable (paste S f) := by
  intro b hb
  have e : paste S f ⁻¹' b = (b \ ⋃ i, S i) ∪ ⋃ i, (S i ∩ f i ⁻¹' b) := by
    ext x
    by_cases h : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      simp only [mem_preimage, paste_hit hd f hi, mem_union, Set.mem_sdiff, h, not_true_eq_false,
        and_false, false_or, mem_iUnion, mem_inter_iff]
      refine ⟨fun hx => ⟨i, hi, hx⟩, ?_⟩
      rintro ⟨j, hj, hx⟩
      rwa [← paste_hit hd f hj, paste_hit hd f hi] at hx
    · simp only [mem_preimage, paste_miss f h, mem_union, Set.mem_sdiff, h, not_false_eq_true,
        and_true, mem_iUnion, mem_inter_iff]
      exact ⟨Or.inl, fun hb' => hb'.elim id fun ⟨i,hi,_⟩ => (h (mem_iUnion.2 ⟨i, hi⟩)).elim⟩
  rw [e]
  exact (hb.diff (.iUnion hS)).union (.iUnion fun i => (hS i).inter ((hf i) hb))

/-- Glue measurable partial bijections. Both exact partitions cover `U`; off `U`
the permutation is the identity. Only the restrictions of `f i` and `b i` to
the relevant tiles need to be inverses. -/
theorem glue_disjoint [Countable I] (ν : Measure X) {S D : I → Set X} {U : Set X}
    (hS : ∀ i, MeasurableSet (S i)) (hD : ∀ i, MeasurableSet (D i))
    (ds : Pairwise (Disjoint on S)) (dd : Pairwise (Disjoint on D))
    (cs : (⋃ i, S i) = U) (cd : (⋃ i, D i) = U) (f b : I → X → X)
    (hf : ∀ i, MeasurePreserving (f i) (ν.restrict (S i)) (ν.restrict (D i)))
    (hb : ∀ i, Measurable (b i))
    (fb : ∀ i x, x ∈ S i → f i x ∈ D i ∧ b i (f i x) = x)
    (bf : ∀ i x, x ∈ D i → b i x ∈ S i ∧ f i (b i x) = x) :
    ∃ T : X ≃ᵐ X, MeasurePreserving T (ν.restrict U) (ν.restrict U) ∧
      (∀ i x, x ∈ S i → T x = f i x) ∧ (∀ i x, x ∈ D i → T.symm x = b i x) := by
  have inv {S D : I → Set X} {f b : I → X → X}
      (ds : Pairwise (Disjoint on S)) (dd : Pairwise (Disjoint on D))
      (cc : (⋃ i, S i) = ⋃ i, D i) (fb : ∀ i x, x ∈ S i → f i x ∈ D i ∧ b i (f i x) = x) :
      Function.LeftInverse (paste D b) (paste S f) := by
    intro x
    by_cases h : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [paste_hit ds f hi, paste_hit dd b (fb i x hi).1, (fb i x hi).2]
    · rw [paste_miss f h, paste_miss b (cc ▸ h)]
  let T : X ≃ᵐ X :=
    { toFun := paste S f, invFun := paste D b
      left_inv := inv ds dd (cs.trans cd.symm) fb
      right_inv := inv dd ds (cd.trans cs.symm) bf
      measurable_toFun := measurable_paste ds hS (fun i => (hf i).measurable)
      measurable_invFun := measurable_paste dd hD hb }
  have hit (i x) (hx : x ∈ S i) : T x = f i x := paste_hit ds f hx
  refine ⟨T, ⟨T.measurable, ?_⟩, hit, fun i x hx => paste_hit dd b hx⟩
  have H i := (hf i).congr T.measurable <| (ae_restrict_mem (hS i)).mono fun x hx => (hit i x hx).symm
  calc
    (ν.restrict U).map T = (Measure.sum (fun i => ν.restrict (S i))).map T := by
      rw [← Measure.restrict_iUnion ds hS, cs]
    _ = Measure.sum (fun i => ν.restrict (D i)) := by simp only [Measure.map_sum T.measurable.aemeasurable, (H _).map_eq]
    _ = ν.restrict U := by rw [← Measure.restrict_iUnion dd hD, cd]

/- ### Stationary slot rules -/

/-- The type `I` names tiles, not strands; a displacement and both roles may be
part of a tile's name. Overlapping paths must use separate occurrence roles. -/
structure Tiles (Ω L I : Type*) where
  src : I → L
  dst : I → L
  disp : I → Grid
  event : I → Set Ω

/-- The tiles whose predicate is `hit` mention only live occurrences and match
each live occurrence exactly once. -/
structure PartitionAt (live : Prop) (hit : I → Prop) : Prop where
  sound : ∀ i, hit i → live
  unique : live → ∃! i, hit i

/-- Local hypotheses, only required almost surely. `incoming` reads the very
same source event in the previous frame; no independent backwards kernel. -/
structure Tiles.Matches (R : Tiles Ω L I) (a : Action μ) (A : L → Set Ω) (x : Ω) : Prop where
  outgoing : ∀ l, PartitionAt (x ∈ A l) (fun i => R.src i = l ∧ x ∈ R.event i)
  incoming : ∀ l, PartitionAt (x ∈ A l) (fun i => R.dst i = l ∧ a.atSite (-(R.disp i)) x ∈ R.event i)

/-- Both arrows are realized on a single conull set of configurations, for *all* tiles. -/
structure Tiles.Transport (R : Tiles Ω L I) (a : Action μ) (A : L → Set Ω)
    (T : (Ω × L) ≃ᵐ (Ω × L)) : Prop where
  preserving : MeasurePreserving T (law μ A) (law μ A)
  arrows : ∀ᵐ x ∂μ, (∀ i, x ∈ R.event i → T (x,R.src i) = (a.atSite (R.disp i) x,R.dst i)) ∧
    (∀ i, a.atSite (-(R.disp i)) x ∈ R.event i → T.symm (x,R.dst i) = (a.atSite (-(R.disp i)) x,R.src i))

/-- The same step and prior formulas hold simultaneously at every lattice root. -/
theorem Tiles.Transport.arrows_all_roots {R : Tiles Ω L I} {a : Action μ} {A : L → Set Ω}
    {T : (Ω × L) ≃ᵐ (Ω × L)} (h : R.Transport a A T) :
    ∀ᵐ x ∂μ, ∀ u,
      (∀ i, a.atSite u x ∈ R.event i → T (a.atSite u x,R.src i) = (a.atSite (u + R.disp i) x,R.dst i)) ∧
      (∀ i, a.atSite (u - R.disp i) x ∈ R.event i → T.symm (a.atSite u x,R.dst i) =
        (a.atSite (u - R.disp i) x,R.src i)) := by
  apply ae_all_iff.2
  intro u
  simpa only [sub_eq_add_neg, a.at_add] using (a.preserving u).quasiMeasurePreserving.ae h.arrows

private theorem invariant_good (a : Action μ) {p : Ω → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ G : Set Ω, MeasurableSet G ∧ (∀ᵐ x ∂μ, x ∈ G) ∧ (∀ x ∈ G, p x) ∧
      ∀ u x, a.atSite u x ∈ G ↔ x ∈ G := by
  obtain ⟨g,hg,hgm,hgp⟩ := h.exists_measurable_mem
  let G : Set Ω := ⋂ u, a.atSite u ⁻¹' g
  have memG {x} : x ∈ G ↔ ∀ u, a.atSite u x ∈ g := mem_iInter
  have stay (u x) (hx : x ∈ G) : a.atSite u x ∈ G :=
    memG.2 fun v => a.at_add u v x ▸ memG.1 hx (u+v)
  exact ⟨G, .iInter fun u => (a.preserving u).measurable hgm,
    (ae_all_iff.2 (fun u => (a.preserving u).quasiMeasurePreserving.ae hg)).mono fun _ => memG.2,
    fun x hx => hgp x (a.at_zero x ▸ memG.1 hx 0),
    fun u x => ⟨fun hx => a.undo u x ▸ stay (-u) _ hx, stay u x⟩⟩

omit [MeasurableSpace Ω] [MeasurableSpace L] in
private theorem partition_slices {A : L → Set Ω} {G : Set Ω} {s : I → L} {B : I → Set Ω}
    (h : ∀ x ∈ G, ∀ l, PartitionAt (x ∈ A l) (fun i => s i = l ∧ x ∈ B i)) :
    Pairwise (Disjoint on fun i => (G ∩ B i) ×ˢ {s i}) ∧
    (⋃ i, (G ∩ B i) ×ˢ {s i}) = (Prod.fst ⁻¹' G) ∩ rooted A := by
  constructor
  · intro i j hij
    apply Set.disjoint_left.2
    rintro ⟨x,l⟩ ⟨⟨hx,hi⟩, hli⟩ ⟨⟨_,hj⟩,hlj⟩
    have pi : s i = l ∧ x ∈ B i := ⟨(mem_singleton_iff.1 hli).symm,hi⟩
    have pj : s j = l ∧ x ∈ B j := ⟨(mem_singleton_iff.1 hlj).symm,hj⟩
    exact hij (((h x hx l).unique ((h x hx l).sound i pi)).unique pi pj)
  · ext ⟨x,l⟩
    simp only [mem_iUnion, mem_prod, mem_inter_iff, mem_singleton_iff, mem_preimage, rooted, mem_ofPred_eq]
    constructor
    · rintro ⟨i,⟨hx,hi⟩,rfl⟩
      exact ⟨hx, (h x hx _).sound i ⟨rfl,hi⟩⟩
    · rintro ⟨hx,ha⟩
      obtain ⟨i,hi,_⟩ := (h x hx l).unique ha
      exact ⟨i, ⟨hx,hi.2⟩,hi.1.symm⟩

private theorem restrict_good_rooted [Countable L] [MeasurableSingletonClass L] {G : Set Ω}
    (hG : ∀ᵐ x ∂μ, x ∈ G) (A : L → Set Ω) :
    (μ.prod Measure.count).restrict ((Prod.fst ⁻¹' G) ∩ rooted A) = law μ A := by
  have hGprod : ∀ᵐ z ∂μ.prod (Measure.count : Measure L), z.1 ∈ G := Measure.quasiMeasurePreserving_fst.ae hG
  apply Measure.restrict_congr_set
  filter_upwards [hGprod] with z hz
  exact propext (and_iff_right hz)

/-- Sum by *edge tiles* instead of by roles, allowing a.e. partitions. -/
theorem law_eq_sum_tiles [Countable I] [Countable L] [MeasurableSingletonClass L] [SFinite μ]
    (A : L → Set Ω) (s : I → L) (B : I → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (h : ∀ᵐ x ∂μ, ∀ l, PartitionAt (x ∈ A l) (fun i => s i = l ∧ x ∈ B i)) :
    law μ A = Measure.sum (fun i => (μ.restrict (B i)).prod (Measure.dirac (s i))) := by
  obtain ⟨G,hG,hGm,hpart⟩ := h.exists_measurable_mem
  obtain ⟨ds,cs⟩ := partition_slices hpart
  rw [← restrict_good_rooted hG A, ← cs,
    Measure.restrict_iUnion ds (fun i => (hGm.inter (hB i)).prod (measurableSet_singleton _))]
  congr 1
  funext i
  rw [slice_restrict]
  have he : (G ∩ B i : Set Ω) =ᵐ[μ] B i := by
    filter_upwards [hG] with x hx
    exact propext (and_iff_right hx)
  rw [Measure.restrict_congr_set he]

theorem intensity_eq_sum_tiles [Countable I] [Countable L] [MeasurableSingletonClass L] [SFinite μ]
    {A : L → Set Ω} (hA : ∀ l, MeasurableSet (A l)) (s : I → L) (B : I → Set Ω)
    (hB : ∀ i, MeasurableSet (B i))
    (h : ∀ᵐ x ∂μ, ∀ l, PartitionAt (x ∈ A l) (fun i => s i = l ∧ x ∈ B i)) :
    intensity μ A = ∑' i, μ (B i) := by
  rw [← law_univ hA, law_eq_sum_tiles A s B hB h, Measure.sum_apply _ MeasurableSet.univ]
  simp [Measure.prod_dirac, Measure.map_apply measurable_prodMk_right]

/-- **Palm transport.** Local Borel rules giving exactly one outgoing and one
incoming edge at each live role almost surely induce an actual measurable
permutation of the tagged space. It agrees with the rules almost surely and
preserves the occurrence law, hence also its positive finite normalization. -/
theorem exists_transport [Countable I] [Countable L] [MeasurableSingletonClass L] [SFinite μ]
    (a : Action μ) (A : L → Set Ω) (R : Tiles Ω L I) (hB : ∀ i, MeasurableSet (R.event i))
    (h : ∀ᵐ x ∂μ, R.Matches a A x) : ∃ T : (Ω × L) ≃ᵐ (Ω × L), R.Transport a A T := by
  obtain ⟨G, hG, hGae, matchG, invG⟩ := invariant_good a h
  let C i := a.atSite (-(R.disp i)) ⁻¹' R.event i
  let S i := (G ∩ R.event i) ×ˢ {R.src i}
  let D i := (G ∩ C i) ×ˢ {R.dst i}
  have hC i : MeasurableSet (C i) := (a.preserving _).measurable (hB i)
  have hs i : MeasurableSet (S i) := (hG.inter (hB i)).prod (measurableSet_singleton _)
  have hd i : MeasurableSet (D i) := (hG.inter (hC i)).prod (measurableSet_singleton _)
  obtain ⟨ds, cs⟩ := partition_slices (fun x hx => (matchG x hx).outgoing)
  obtain ⟨dd, cd⟩ := partition_slices (B := C) (fun x hx => (matchG x hx).incoming)
  let f (i : I) (z : Ω × L) := (a.atSite (R.disp i) z.1, R.dst i)
  let b (i : I) (z : Ω × L) := (a.atSite (-(R.disp i)) z.1, R.src i)
  have hp i : MeasurePreserving (f i) ((μ.prod Measure.count).restrict (S i))
      ((μ.prod Measure.count).restrict (D i)) := by
    have hpre : a.atSite (R.disp i) ⁻¹' (G ∩ C i) = G ∩ R.event i := by
      ext x
      simp [C, invG]
    have hr := (a.preserving (R.disp i)).restrict_preimage (hG.inter (hC i))
    rw [hpre] at hr
    have hc : MeasurePreserving (fun _ : L => R.dst i) (Measure.dirac (R.src i)) (Measure.dirac (R.dst i)) :=
      ⟨measurable_const, Measure.map_dirac' measurable_const _⟩
    have heq : f i = Prod.map (a.atSite (R.disp i)) (fun _ : L => R.dst i) := funext fun ⟨_,_⟩ => rfl
    simpa only [heq, S, D, slice_restrict] using hr.prod hc
  have fb i z (hz : z ∈ S i) : f i z ∈ D i ∧ b i (f i z) = z := by
    obtain ⟨⟨hg,hi⟩,hl⟩ := hz
    exact ⟨⟨⟨(invG _ _).2 hg, by simpa [C, f] using hi⟩,rfl⟩, Prod.ext (a.undo _ _) (mem_singleton_iff.1 hl).symm⟩
  have bf i z (hz : z ∈ D i) : b i z ∈ S i ∧ f i (b i z) = z := by
    obtain ⟨⟨hg,hi⟩,hl⟩ := hz
    exact ⟨⟨⟨(invG _ _).2 hg, hi⟩,rfl⟩, Prod.ext (a.redo _ _) (mem_singleton_iff.1 hl).symm⟩
  obtain ⟨T, hT, Hf, Hb⟩ := glue_disjoint (μ.prod Measure.count) hs hd ds dd cs cd f b hp
    (fun i => ((a.preserving _).measurable.comp measurable_fst).prodMk measurable_const) fb bf
  refine ⟨T, restrict_good_rooted hGae A ▸ hT, ?_⟩
  filter_upwards [hGae] with x hx
  exact ⟨fun i hi => Hf i _ ⟨⟨hx,hi⟩,rfl⟩, fun i hi => Hb i _ ⟨⟨hx,hi⟩,rfl⟩⟩

/-- Attach a measurable observable to the chosen outgoing tile (e.g. its
signed displacement). This does not infer a displacement from two rooted
configurations, which would be ambiguous for a periodic configuration. -/
theorem exists_observable {Y : Type*} [MeasurableSpace Y] [Countable I] [MeasurableSingletonClass L]
    (a : Action μ) {A : L → Set Ω} (R : Tiles Ω L I) (hB : ∀ i, MeasurableSet (R.event i))
    (h : ∀ᵐ x ∂μ, R.Matches a A x) (y : Y) (v : I → Y) :
    ∃ f : Ω × L → Y, Measurable f ∧ ∀ᵐ x ∂μ, ∀ i, x ∈ R.event i → f (x,R.src i) = v i := by
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨fun _ => y, measurable_const, ae_of_all _ fun _ i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨G,hG,hGm,hM⟩ := h.exists_measurable_mem
    let S i := (G ∩ R.event i) ×ˢ {R.src i}
    have ds := (partition_slices (fun x hx => (hM x hx).outgoing)).1
    obtain ⟨f,hf,hfS⟩ := exists_measurable_piecewise S
      (fun i => (hGm.inter (hB i)).prod (measurableSet_singleton _)) (fun i _ => v i)
      (fun _ => measurable_const) (fun i j hij z hz => (Set.disjoint_left.1 (ds hij) hz.1 hz.2).elim)
    refine ⟨f,hf,?_⟩
    filter_upwards [hG] with x hx
    exact fun i hi => hfS i ⟨⟨hx,hi⟩,rfl⟩

/-- Move tilewise a.e. assertions under the area law to typical Palm steps. -/
theorem ae_law_of_tiles [Countable L] [MeasurableSingletonClass L] [SFinite μ]
    (a : Action μ) {A : L → Set Ω} (hA : ∀ l, MeasurableSet (A l)) {R : Tiles Ω L I}
    (h : ∀ᵐ x ∂μ, R.Matches a A x) {p : Ω × L → Prop}
    (hp : ∀ᵐ x ∂μ, ∀ i, x ∈ R.event i → p (x,R.src i)) : ∀ᵐ z ∂law μ A, p z := by
  apply (ae_law_iff hA).2
  intro l
  filter_upwards [h,hp] with x hx hpx
  intro hl
  obtain ⟨i,⟨hs,he⟩,_⟩ := (hx.outgoing l).unique hl
  exact hs ▸ hpx i he

end Erdos104.Stationary.Palm
