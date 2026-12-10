import Submission.Proof.Work.BarePolarWitness
import Submission.Proof.Work.RQETactic
import Submission.Proof.Work.RQERealRank

/-! # Uniform real formats of the bare endpoint/witness incidences

Labels, witnesses and the code of a wall are distinct blocks of **free** coordinates.
Only the auxiliary vectors in the simple-cone and wedge tests are existentially bound.
The wall is intersected before projecting the witness fiber. All sets below are sets of
real points, even when their sign dictionaries are over a smaller field.
-/

noncomputable section
namespace Erdos1083.BareFormat8
open RQE RealRank BareRankGlue
open scoped Matrix

universe u

abbrev Label (ι : Type*) := ι ⊕ ι
abbrev Witness (ι : Type*) := ι × ι

/-- Restrict the right block of a joint relation, not its coordinate image. -/
def onWall {η σ : Type*} (R : Set (η ⊕ σ → ℝ)) (W : Set (σ → ℝ)) : Set (η ⊕ σ → ℝ) :=
  {v | v ∘ Sum.inr ∈ W ∧ v ∈ R}

section Incidence
variable {ι : Type*} [Fintype ι]

/-- f456 normalization, including the nonzero **left** vector and either unit slot. -/
def normalizedSet (ι : Type*) [Fintype ι] : Set (Label ι → ℝ) :=
  {q | Normalized (q ∘ Sum.inl) (q ∘ Sum.inr)}

/-- Both endpoints of the actual f661 scalar query are free. -/
def evalZero (ι : Type*) [Fintype ι] : Set (Label ι ⊕ Label ι → ℝ) :=
  {v | BarePolarWitness.eval (v ∘ Sum.inl) (v ∘ Sum.inr) = 0}

/-- The wall-independent part of f456 trace, with one free label and one free matrix. -/
def incidence (ι : Type*) [Fintype ι] : Set (Label ι ⊕ Witness ι → ℝ) :=
  {v | ∃ t : ι → ℝ, ((v ∘ Sum.inl) ∘ Sum.inr) ⬝ᵥ t = 1 ∧
    v ∘ Sum.inr = SkewWall.wedge ((v ∘ Sum.inl) ∘ Sum.inl) t}

/-- Endpoint wall query with variable opposite endpoint. -/
abbrev jointEnd (W : Set (Label ι → ℝ)) := onWall (evalZero ι) W

/-- Exact trace in joint coordinates; in particular it does not require normalization. -/
abbrev jointWitness (W : Set (Witness ι → ℝ)) := onWall (incidence ι) W

@[simp] theorem mem_jointWitness (W : Set (Witness ι → ℝ)) (v : Label ι ⊕ Witness ι → ℝ) :
    v ∈ jointWitness W ↔ v ∘ Sum.inr ∈ Trace W ((v ∘ Sum.inl) ∘ Sum.inl)
      ((v ∘ Sum.inl) ∘ Sum.inr) := Iff.rfl

@[simp] theorem fiber_jointWitness (W : Set (Witness ι → ℝ)) (q : Label ι → ℝ) :
    fiberSet (jointWitness W) q = Trace W (q ∘ Sum.inl) (q ∘ Sum.inr) := rfl

@[simp] theorem fiber_jointEnd (W : Set (Label ι → ℝ)) (q : Label ι → ℝ) :
    fiberSet (jointEnd W) q = {y | y ∈ W ∧ BarePolarWitness.eval q y = 0} := rfl

variable {A : Type*} [CommRing A] (g : A →+* ℝ)

theorem simpleCone_sa (ι : Type*) [Finite ι] : Semialgebraic g (simpleCone ι) := by
  change Semialgebraic g (fun m => ∃ a b : ι → ℝ, m = SkewWall.wedge a b)
  simp only [funext_iff, SkewWall.wedge]
  real_semialgebraic

theorem normalized_sa (ι : Type*) [Fintype ι] : Semialgebraic g (normalizedSet ι) := by
  change Semialgebraic g (fun q : Label ι → ℝ => Normalized (q ∘ Sum.inl) (q ∘ Sum.inr))
  simp only [Normalized, Function.ne_iff, Pi.zero_apply, Function.comp_apply, dotProduct]
  real_semialgebraic

theorem evalZero_sa (ι : Type*) [Fintype ι] : Semialgebraic g (evalZero ι) := by
  change Semialgebraic g (fun v : Label ι ⊕ Label ι → ℝ =>
    BarePolarWitness.eval (v ∘ Sum.inl) (v ∘ Sum.inr) = 0)
  unfold BarePolarWitness.eval
  real_semialgebraic

theorem incidence_sa (ι : Type*) [Fintype ι] : Semialgebraic g (incidence ι) := by
  change Semialgebraic g (fun v : Label ι ⊕ Witness ι → ℝ => ∃ t : ι → ℝ,
    ((v ∘ Sum.inl) ∘ Sum.inr) ⬝ᵥ t = 1 ∧ v ∘ Sum.inr = SkewWall.wedge ((v ∘ Sum.inl) ∘ Sum.inl) t)
  simp only [funext_iff, SkewWall.wedge, Function.comp_apply, dotProduct]
  real_semialgebraic

/-- Both actual real endpoints, with the perpendicularity test imposed on the pair. -/
def endPairs (ι : Type*) [Fintype ι] : Set (Label ι ⊕ Label ι → ℝ) :=
  {v | v ∘ Sum.inl ∈ normalizedSet ι ∧ v ∘ Sum.inr ∈ normalizedSet ι ∧ v ∈ evalZero ι}

/-- Two endpoints at the *same* witness, not two independently projected witnesses. -/
def commonBase (ι : Type*) [Fintype ι] : Set ((Label ι ⊕ Label ι) ⊕ Witness ι → ℝ) :=
  {v | v ∘ Sum.inl ∈ endPairs ι ∧
    Sum.elim ((v ∘ Sum.inl) ∘ Sum.inl) (v ∘ Sum.inr) ∈ incidence ι ∧
    Sum.elim ((v ∘ Sum.inl) ∘ Sum.inr) (v ∘ Sum.inr) ∈ incidence ι}

abbrev commonWitness (W : Set (Witness ι → ℝ)) := onWall (commonBase ι) W

/-- Literal fiber semantics of the two-endpoint query, with neither label specialized. -/
theorem mem_commonWitness (W : Set (Witness ι → ℝ)) (x y : Label ι → ℝ) (m : Witness ι → ℝ) :
    Sum.elim (Sum.elim x y) m ∈ commonWitness W ↔
    Normalized (x ∘ Sum.inl) (x ∘ Sum.inr) ∧ Normalized (y ∘ Sum.inl) (y ∘ Sum.inr) ∧
    BarePolarWitness.eval x y = 0 ∧ m ∈ Trace W (x ∘ Sum.inl) (x ∘ Sum.inr) ∧
      m ∈ Trace W (y ∘ Sum.inl) (y ∘ Sum.inr) := by
  change (_ ∧ (_ ∧ _ ∧ _) ∧ _ ∧ _) ↔ _ ∧ _ ∧ _ ∧ (_ ∧ _) ∧ (_ ∧ _)
  tauto

theorem endPairs_sa (ι : Type*) [Fintype ι] : Semialgebraic g (endPairs ι) :=
  ((normalized_sa g ι).reindex g Sum.inl).and g
    (((normalized_sa g ι).reindex g Sum.inr).and g (evalZero_sa g ι))

theorem commonBase_sa (ι : Type*) [Fintype ι] : Semialgebraic g (commonBase ι) := by
  apply ((endPairs_sa g ι).reindex g Sum.inl).and
  apply Semialgebraic.and <;> apply (incidence_sa g ι).preimage <;>
    rintro (j|s) <;> exact Semiscalar.coord _ _

theorem jointWitness_simpleCone (ι : Type*) [Fintype ι] : jointWitness (simpleCone ι) = incidence ι := by
  ext v
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨t,_,hm⟩ := h
  exact ⟨_,t,hm⟩

end Incidence

section Format
variable {η σ A : Type*}
/-- If the wall is already known semialgebraic, only its right-block pullback is needed. -/
theorem onWall_sa [CommRing A] (g : A →+* ℝ) {R : Set (η ⊕ σ → ℝ)} {W : Set (σ → ℝ)}
    (hR : Semialgebraic g R) (hW : Semialgebraic g W) : Semialgebraic g (onWall R W) :=
  (hW.reindex g Sum.inr).and g hR

private abbrev zmap := Int.castRingHom ℝ

/-- A single integer dictionary gives one format in every coefficient ring. -/
private theorem fixedFormat {S : Set (σ → ℝ)} (hS : Semialgebraic zmap S) :
    ∃ B : ℕ, ∀ (K : Type u) [CommRing K] (g : K →+* ℝ), HasFormat g S B := by
  obtain ⟨B,H⟩ := (hS.reindex _ (Sum.inr : σ → Empty ⊕ σ)).uniform_fiberDictionary _
  exact ⟨B, fun K _ g => H K (Int.castRingHom K) g (RingHom.ext_int ..) Empty.elim⟩

private theorem weakenFormat [CommRing A] {g : A →+* ℝ} {S : Set (σ → ℝ)} {n m : ℕ}
    (hS : HasFormat g S n) (hn : n ≤ m) : HasFormat g S m := by
  obtain ⟨T,hT⟩ := hS
  exact ⟨T,hT.card_le.trans hn,fun p hp => (hT.degree_le p hp).trans hn,hT.controls⟩

/-- Membership and nonmembership are combined in the **whole label space**. Taking a
complement *after projecting* would not compute the projected low-label set. -/
private theorem gatedFormats [CommRing A] {g : A →+* ℝ} {N S : Set (η → ℝ)} {n m : ℕ}
    (hN : HasFormat g N n) (hS : HasFormat g S m) :
    HasFormat g (N ∩ S) (n+m) ∧ HasFormat g (N \ S) (n+m) := by
  classical
  obtain ⟨T,hT⟩ := hN
  obtain ⟨U,hU⟩ := hS
  have hc := (Finset.card_union_le T U).trans (Nat.add_le_add hT.card_le hU.card_le)
  have hd (p) (hp : p ∈ T ∪ U) : p.totalDegree ≤ n+m := by
    rcases Finset.mem_union.mp hp with ht | hu
    · exact (hT.degree_le p ht).trans (Nat.le_add_right ..)
    · exact (hU.degree_le p hu).trans (Nat.le_add_left ..)
  have both (x y) (h : Matches g (T ∪ U) x y) : (x ∈ N ↔ y ∈ N) ∧ (x ∈ S ↔ y ∈ S) :=
    ⟨hT.controls x y (fun p hp => h p (Finset.mem_union_left _ hp)),
     hU.controls x y (fun p hp => h p (Finset.mem_union_right _ hp))⟩
  exact ⟨⟨T ∪ U,hc,hd,fun x y h => and_congr (both x y h).1 (both x y h).2⟩,
    ⟨T ∪ U,hc,hd,fun x y h => and_congr (both x y h).1 (both x y h).2.not⟩⟩

/-- Use the identity projection to retrieve a dictionary for the set itself. -/
private theorem wholeFormat {K : Type*} [Field K] [Algebra K ℝ] [Finite σ]
    {S : Set (σ → ℝ)} {B : ℕ} (H : BoundedProjectionDicts K S B) : HasFormat (algebraMap K ℝ) S B := by
  have h := H.embedding (Function.Embedding.refl σ)
  change BoundedDict K (id '' S) B B at h
  exact hasFormat_iff_boundedDict.mpr (by simpa only [Set.image_id] using h)

section Wall
variable [Finite σ] {R : Set (η ⊕ σ → ℝ)}

/-- Wall code, label and witness are all free in this *one* integer family. -/
theorem onWall_family (hR : Semialgebraic (Int.castRingHom ℝ) R) (D : ℕ) :
    Semialgebraic (Int.castRingHom ℝ) (operatorFamily (universal σ D) (onWall R)) := by
  apply Semialgebraic.and
  · apply (semialgebraic_universal σ D).preimage
    rintro (c|s) <;> exact Semiscalar.coord _ _
  · exact hR.reindex _ Sum.inr

/-- The whole label/witness relation over the **input** coefficient ring. -/
theorem uniform_onWall_format (hR : Semialgebraic (Int.castRingHom ℝ) R) (D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [CommRing K] (g : K →+* ℝ) (W : Set (σ → ℝ)),
      HasFormat g W D → HasFormat g (onWall R W) B := (onWall_family hR D).uniform_operatorFormat

/-- Also allow the label to be specialized, but only *after* bounding all tests of all
projections. Real quantifiers are unchanged by the chosen coefficient field. -/
private theorem uniformSpecialize (hR : Semialgebraic zmap R) (D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [Field K] [Algebra K ℝ] (W : Set (σ → ℝ)),
      HasFormat (algebraMap K ℝ) W D → ∀ q : η → K,
        BoundedProjectionDicts K (fiberSet (onWall R W) (algebraMap K ℝ ∘ q)) B := by
  let P (v : (Slots σ D ⊕ η) ⊕ σ → ℝ) :=
    universal σ D (Sum.elim (fun c => v (.inl (.inl c))) (v ∘ Sum.inr)) ∧
    R (Sum.elim (fun j => v (.inl (.inr j))) (v ∘ Sum.inr))
  have hP : Semialgebraic zmap P := by
    apply Semialgebraic.and
    · apply (semialgebraic_universal σ D).preimage
      rintro (c|s) <;> exact Semiscalar.coord _ _
    · apply hR.preimage
      rintro (j|s) <;> exact Semiscalar.coord _ _
  obtain ⟨B,H⟩ := hP.uniform_projectDicts _
  refine ⟨B,fun K _ _ W hW q => ?_⟩
  obtain ⟨a,rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hW
  exact H K (Int.castRingHom K) (RingHom.ext_int ..) (Sum.elim a q)

end Wall

/-- The dictionary for the wall can be kept (with the same format) over a field
adjoining an arbitrary label. The formula never puts the label in the old field by fiat. -/
private theorem pointFieldFormat {K : Type*} [Field K] [Algebra K ℝ] [Finite σ]
    {W : Set (σ → ℝ)} {D : ℕ} (hW : HasFormat (algebraMap K ℝ) W D) (q : η → ℝ) :
    HasFormat (algebraMap (PointField K q) ℝ) W D := by
  obtain ⟨a,ha⟩ := (hasFormat_iff_exists_code _ _ _).mp hW
  exact (hasFormat_iff_exists_code _ _ _).mpr ⟨algebraMap K (PointField K q) ∘ a, ha⟩

/-- Simultaneous label masks and fiber dictionaries for a joint endpoint or witness
query. `low` means low *within* `N`. At `k = 0` the test still requires a nonempty
fiber. No countability, regularity or dimension assumptions are part of the format. -/
structure JointBounds (K : Type*) [Field K] [Algebra K ℝ] (N : Set (η → ℝ))
    (S : Set (η ⊕ σ → ℝ)) (B : ℕ) : Prop where
  joint : BoundedProjectionDicts K S B
  high (k : ℕ) : BoundedProjectionDicts K (N ∩ rankMask S k) B
  low (k : ℕ) : BoundedProjectionDicts K (N \ rankMask S k) B
  fieldFiber (a : η → K) : BoundedProjectionDicts K (fiberSet S (algebraMap K ℝ ∘ a)) B
  realFiber (q : η → ℝ) : BoundedProjectionDicts (PointField K q) (fiberSet S q) B

/-- One output budget, fixed before the field, the wall or its coefficients, the label,
the threshold (which may depend on the wall), and all coordinate projections. -/
theorem uniform_onWall_dicts [Finite η] [Finite σ] {R : Set (η ⊕ σ → ℝ)} {N : Set (η → ℝ)}
    (hR : Semialgebraic (Int.castRingHom ℝ) R) (hN : Semialgebraic (Int.castRingHom ℝ) N) (D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [Field K] [Algebra K ℝ] (W : Set (σ → ℝ)),
      HasFormat (algebraMap K ℝ) W D → JointBounds K N (onWall R W) B := by
  obtain ⟨a,ha⟩ := uniform_onWall_format.{u} hR D
  obtain ⟨b,hb⟩ := uniform_format_rankMasks.{u} η σ a
  obtain ⟨n,hn⟩ := fixedFormat.{u} hN
  obtain ⟨c,hc⟩ := uniform_format_projectDicts.{u} η (n+b)
  obtain ⟨t,ht⟩ := uniformSpecialize.{u} hR D
  obtain ⟨r,hr⟩ := uniformSpecialize.{0} hR D
  let B := max (max b c) (max t r)
  refine ⟨B,fun K _ _ W hW => ?_⟩
  obtain ⟨hj,hm⟩ := hb K _ (ha K _ W hW)
  have gates (k : ℕ) := gatedFormats (hn K (algebraMap K ℝ)) (wholeFormat (hm k))
  refine ⟨hj.mono_budget (by dsimp [B]; omega),
    fun k => (hc K _ (gates k).1).mono_budget (by dsimp [B]; omega),
    fun k => (hc K _ (gates k).2).mono_budget (by dsimp [B]; omega),
    fun q => (ht K W hW q).mono_budget (by dsimp [B]; omega), fun q => ?_⟩
  let L := PointField K q
  let q' (i : η) : L := ⟨q i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  exact (hr L W (pointFieldFormat hW q) q').mono_budget (by dsimp [B]; omega)

end Format
section Clients

/-- No wall, labels, field or auxiliary vectors as inputs to the format. The last
conjunct is the two-label normalized common-witness test on the actual root cone. -/
theorem uniform_base_format (ι : Type*) [Fintype ι] :
    ∃ B : ℕ, ∀ (K : Type u) [CommRing K] (g : K →+* ℝ),
      HasFormat g (simpleCone ι) B ∧ HasFormat g (normalizedSet ι) B ∧
      HasFormat g (evalZero ι) B ∧ HasFormat g (incidence ι) B ∧
      HasFormat g (commonWitness (simpleCone ι)) B := by
  obtain ⟨a,ha⟩ := fixedFormat.{u} (simpleCone_sa zmap ι)
  obtain ⟨b,hb⟩ := fixedFormat.{u} (normalized_sa zmap ι)
  obtain ⟨c,hc⟩ := fixedFormat.{u} (evalZero_sa zmap ι)
  obtain ⟨d,hd⟩ := fixedFormat.{u} (incidence_sa zmap ι)
  obtain ⟨e,he⟩ := fixedFormat.{u} (onWall_sa zmap (commonBase_sa zmap ι) (simpleCone_sa zmap ι))
  refine ⟨a+b+c+d+e, fun K _ g => ⟨weakenFormat (ha K g) ?_, weakenFormat (hb K g) ?_,
    weakenFormat (hc K g) ?_, weakenFormat (hd K g) ?_, weakenFormat (he K g) ?_⟩⟩ <;> omega

/-- The same budget for three joint queries: variable endpoint/endpoint, variable
endpoint/matrix, and two normalized variable endpoints at a common matrix. -/
theorem uniform_joint_format (ι : Type*) [Fintype ι] (D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [CommRing K] (g : K →+* ℝ),
      (∀ W : Set (Label ι → ℝ), HasFormat g W D → HasFormat g (jointEnd W) B) ∧
      ∀ W : Set (Witness ι → ℝ), HasFormat g W D →
        HasFormat g (jointWitness W) B ∧ HasFormat g (commonWitness W) B := by
  obtain ⟨e,he⟩ := uniform_onWall_format.{u} (evalZero_sa zmap ι) D
  obtain ⟨w,hw⟩ := uniform_onWall_format.{u} (incidence_sa zmap ι) D
  obtain ⟨c,hc⟩ := uniform_onWall_format.{u} (commonBase_sa zmap ι) D
  refine ⟨e+w+c,fun K _ g => ⟨fun W hW => weakenFormat (he K g W hW) ?_,fun W hW =>
    ⟨weakenFormat (hw K g W hW) ?_,weakenFormat (hc K g W hW) ?_⟩⟩⟩ <;> omega

private theorem JointBounds.weaken {η σ K : Type*} [Field K] [Algebra K ℝ]
    {N : Set (η → ℝ)} {S : Set (η ⊕ σ → ℝ)} {B C : ℕ} (H : JointBounds K N S B)
    (hle : B ≤ C) : JointBounds K N S C :=
  ⟨H.joint.mono_budget hle, fun k => (H.high k).mono_budget hle, fun k => (H.low k).mono_budget hle,
   fun q => (H.fieldFiber q).mono_budget hle, fun q => (H.realFiber q).mono_budget hle⟩

/-- One field-independent projection/threshold/fiber budget for the actual three
operators. With an endpoint wall, the tested fiber is `{y ∈ W | eval q y = 0}`; with a
witness wall it is `Trace W (q ∘ Sum.inl) (q ∘ Sum.inr)`. -/
theorem uniform_end_witness (ι : Type*) [Fintype ι] (D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [Field K] [Algebra K ℝ],
      (∀ W : Set (Label ι → ℝ), HasFormat (algebraMap K ℝ) W D →
        JointBounds K (normalizedSet ι) (jointEnd W) B) ∧
      ∀ W : Set (Witness ι → ℝ), HasFormat (algebraMap K ℝ) W D →
        JointBounds K (normalizedSet ι) (jointWitness W) B ∧ JointBounds K (endPairs ι) (commonWitness W) B := by
  obtain ⟨e,he⟩ := uniform_onWall_dicts.{u} (evalZero_sa zmap ι) (normalized_sa zmap ι) D
  obtain ⟨w,hw⟩ := uniform_onWall_dicts.{u} (incidence_sa zmap ι) (normalized_sa zmap ι) D
  obtain ⟨c,hc⟩ := uniform_onWall_dicts.{u} (commonBase_sa zmap ι) (endPairs_sa zmap ι) D
  refine ⟨e+w+c,fun K _ _ => ⟨fun W hW => (he K W hW).weaken ?_,fun W hW =>
    ⟨(hw K W hW).weaken ?_,(hc K W hW).weaken ?_⟩⟩⟩ <;> omega

variable {ι : Type*} [Fintype ι]

/-- This identification uses the f456 existential open-projection test, including at
zero. `0 ≤ dim (Trace ...)` is *not* a replacement for that test. -/
theorem high_eq (W : Set (Witness ι → ℝ)) (k : ℕ) :
    normalizedSet ι ∩ rankMask (jointWitness W) k = highLabelsAt W k := rfl

theorem low_eq (W : Set (Witness ι → ℝ)) (k : ℕ) :
    normalizedSet ι \ rankMask (jointWitness W) k = normalizedSet ι \ highLabelsAt W k := by
  rw [← high_eq]
  ext q
  change (_ ∧ ¬_) ↔ _ ∧ ¬(_ ∧ _)
  tauto

/-- Direct, f456-typed high **and** low label dictionaries, plus dictionaries on the
joint relation and on each actual matrix trace (over the field generated by the label).
`B` bounds both the number and the total degrees of the tests on every projection. -/
theorem uniform_high_low_dicts (ι : Type*) [Fintype ι] (D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [Field K] [Algebra K ℝ] (W : Set (Witness ι → ℝ)),
      HasFormat (algebraMap K ℝ) W D → BoundedProjectionDicts K (jointWitness W) B ∧
      (∀ k, BoundedProjectionDicts K (highLabelsAt W k) B ∧
        BoundedProjectionDicts K (normalizedSet ι \ highLabelsAt W k) B) ∧
      ∀ q : Label ι → ℝ, BoundedProjectionDicts (PointField K q) (Trace W (q ∘ Sum.inl) (q ∘ Sum.inr)) B := by
  obtain ⟨B,H⟩ := uniform_onWall_dicts.{u} (incidence_sa zmap ι) (normalized_sa zmap ι) D
  refine ⟨B,fun K _ _ W hW => ?_⟩
  let h := H K W hW
  exact ⟨h.joint, fun k => ⟨h.high k, low_eq W k ▸ h.low k⟩, h.realFiber⟩

/-- Feed the dictionaries to the peer's existing high/low vanisher theorems. Only
this dimension consequence uses countability and `3 ≤ card ι`; QE above does not. -/
theorem uniform_wallDeps (ι : Type*) [Fintype ι] (hn : 3 ≤ Fintype.card ι) (D : ℕ) :
    ∃ C : ℕ, ∀ (K : Type u) [Field K] [Algebra K ℝ] [Countable K] (W : Set (Witness ι → ℝ)),
      HasFormat (algebraMap K ℝ) W D → WallDep (highLabels W) (2 * Fintype.card ι - 4) C ∧
      ∀ q ∈ normalizedSet ι \ highLabels W, WallDep (Trace W (q ∘ Sum.inl) (q ∘ Sum.inr))
        (halfUp (dim W) - 1) C := by
  obtain ⟨B,H⟩ := uniform_high_low_dicts.{u} ι D
  refine ⟨B*B, fun K _ _ _ W hW => ?_⟩
  obtain ⟨_,hm,ht⟩ := H K W hW
  refine ⟨high_wallDep hn hW.choose_spec.semialgebraic.projectionDicts
    (relations_of_dicts fun f => (hm (halfUp (dim W))).1.embedding f), ?_⟩
  rintro q ⟨hN,hq⟩
  have he : SkewWall.projectCoords (q ∘ Sum.inl) (q ∘ Sum.inr) = q := by
    funext i; cases i <;> rfl
  exact low_wallDep hN (he.symm ▸ hq) (relations_of_dicts fun f => (ht q).embedding f)

end Clients
end Erdos1083.BareFormat8
