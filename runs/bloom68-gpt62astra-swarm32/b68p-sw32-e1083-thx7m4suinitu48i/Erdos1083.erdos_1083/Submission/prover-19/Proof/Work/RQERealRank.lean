import Submission.Proof.Work.RQERankLocus
import Submission.Proof.Work.RQEUniversal
import Submission.Proof.Work.RealCoordRank
import Submission.Proof.Work.DictFinite

/-! # From real quantifier elimination to coordinate-rank dictionaries

`RealRank.BoundedProjectionDicts` certifies the **actual coordinate images** with one
cardinality and degree bound. `RQE.Semialgebraic.uniform_projectDicts` chooses this bound
while coefficient slots are still variables. `RQE.uniform_format_rankMasks` does not even
fix a formula for the input: only its sign-dictionary format is fixed. It handles both the
input set and projections of its high-fiber loci. All quantifiers defining those loci are
real; only the dictionary coefficients live in the specified field. No countability is
required to construct the dictionaries.
-/

noncomputable section

namespace Erdos1083

open MvPolynomial Set

namespace RealRank

variable {σ τ K : Type*} [Field K] [Algebra K ℝ] {S : Set (σ → ℝ)} {B B' : ℕ}

/-- All coordinate-subset projections have `≤ B` tests over `K` of degree `≤ B`. -/
def BoundedProjectionDicts (K : Type*) [Field K] [Algebra K ℝ] (S : Set (σ → ℝ)) (B : ℕ) : Prop :=
  ∀ I : Finset σ, BoundedDict K (project ((↑) : I → σ) S) B B

theorem BoundedProjectionDicts.projectionDicts (H : BoundedProjectionDicts K S B) :
    ProjectionDicts K S := by
  intro I
  obtain ⟨T, hT, _, _⟩ := H I
  exact ⟨T, hT⟩

theorem BoundedDict.mono_budget {A D A' D' : ℕ} (H : BoundedDict K S A D)
    (hA : A ≤ A') (hD : D ≤ D') : BoundedDict K S A' D' := by
  obtain ⟨T, hT, hc, hd⟩ := H
  exact ⟨T, hT, hc.trans hA, fun p hp => (hd p hp).trans hD⟩

theorem BoundedProjectionDicts.mono_budget (H : BoundedProjectionDicts K S B) (hB : B ≤ B') :
    BoundedProjectionDicts K S B' := fun I => (H I).mono_budget hB hB

/-- A coordinate list with distinct entries costs exactly as much as its coordinate subset,
regardless of the finite type used to index the list (including the empty list). -/
theorem BoundedProjectionDicts.embedding [Finite τ] (H : BoundedProjectionDicts K S B) (j : τ ↪ σ) :
    BoundedDict K (project j S) B B := by
  classical
  let _ := Fintype.ofFinite τ
  let I := Finset.univ.map j
  let e : τ ≃ I := (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := τ))).symm.trans
    (Finset.equivMap j Finset.univ)
  have hj (i : I) : j (e.symm i) = (i : σ) := congrArg Subtype.val (e.apply_symm_apply i)
  have mem (v : τ → ℝ) : v ∈ project j S ↔ v ∘ e.symm ∈ project ((↑) : I → σ) S := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, funext fun i => congrArg x (hj i).symm⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, funext fun i => (congrFun he (e i)).trans (congrArg v (e.symm_apply_apply i))⟩
  obtain ⟨T, hT, hc, hd⟩ := H I
  refine ⟨T.image (rename e.symm), ?_, Finset.card_image_le.trans hc, ?_⟩
  · intro x hx y hxy
    apply (mem y).mpr
    apply hT _ ((mem x).mp hx)
    intro p hp
    simpa only [aeval_rename] using hxy _ (Finset.mem_image_of_mem (rename e.symm) hp)
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (totalDegree_rename_le _ _).trans (hd p hp)

end RealRank

namespace RQE

open RealRank

universe w
variable {ρ ι σ τ R K : Type*} [CommRing R] [Field K] [Algebra K ℝ]

/-- No change of tests: invariance of membership under matching signs in either direction
and the one-directional `RealRank.Dict` give one another by symmetry of sign equality. -/
theorem controls_iff_dict {S : Set (σ → ℝ)} {T : Finset (MvPolynomial σ K)} :
    (∀ x y, Matches (algebraMap K ℝ) T x y → (x ∈ S ↔ y ∈ S)) ↔ Dict S T := by
  constructor
  · exact fun H x hx y hxy => (H x y hxy).mp hx
  · exact fun H x y hxy => ⟨fun hx => H x hx y hxy, fun hy => H y hy x fun p hp => (hxy p hp).symm⟩

theorem hasFormat_iff_boundedDict {S : Set (σ → ℝ)} {B : ℕ} :
    HasFormat (algebraMap K ℝ) S B ↔ BoundedDict K S B B := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, controls_iff_dict.mp hT.controls, hT.card_le, hT.degree_le⟩
  · rintro ⟨T, hT, hc, hd⟩
    exact ⟨T, hc, hd, controls_iff_dict.mpr hT⟩

private theorem finite_project [Finite σ] [Finite τ] (h : R →+* ℝ) {S : Set (σ → ℝ)}
    (hS : Semialgebraic h S) (j : τ → σ) : Semialgebraic h (project j S) :=
  ((hS.reindex h (Sum.inr : σ → Empty ⊕ σ)).coordinateImage h j).reindex h (Sum.elim Empty.elim id)

/-- The RealRank projection test, with no parameter summand to introduce at the call site.
Only the *output* type must be finite: the original tests mention finitely many variables. -/
theorem Semialgebraic.realRankProject [Finite τ] (h : R →+* ℝ) {S : Set (σ → ℝ)}
    (hS : Semialgebraic h S) (j : τ → σ) : Semialgebraic h (project j S) := by
  classical
  let _ := Fintype.ofFinite τ
  obtain ⟨T, hT⟩ := hS
  let I := T.biUnion vars ∪ Finset.univ.image j
  let k (t : τ) : I := ⟨j t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩
  let term (i : σ) : MvPolynomial I R := if hi : i ∈ I then X ⟨i, hi⟩ else 0
  let lift (u : I → ℝ) (i : σ) := eval₂ h u (term i)
  have hl (u : I → ℝ) (i : I) : lift u i = u i := by simp [lift, term, i.property]
  have hV : Semialgebraic h {u | lift u ∈ S} := (show Semialgebraic h S from ⟨T, hT⟩).polyMap h term
  apply (finite_project h hV k).congr h
  intro y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨lift u, hu, funext fun t => hl u (k t)⟩
  · rintro ⟨x, hx, rfl⟩
    let u := fun i : I => x i
    refine ⟨u, (hT x (lift u) ?_).mp hx, rfl⟩
    intro p hp
    apply congrArg SignType.sign
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    exact (hl u ⟨i, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hp, hi⟩)⟩).symm

/-- Supply `rank_le_dim` directly from a semialgebraic predicate over the rank field. -/
theorem Semialgebraic.projectionDicts {S : Set (σ → ℝ)} (hS : Semialgebraic (algebraMap K ℝ) S) :
    ProjectionDicts K S := by
  intro I
  obtain ⟨T, hT⟩ := hS.realRankProject _ ((↑) : I → σ)
  exact ⟨T, controls_iff_dict.mp hT⟩

section Families

variable (h : R →+* ℝ) {P : (ρ ⊕ σ → ℝ) → Prop} [Finite σ]

/-- Fixed coordinate map (it need not be injective). The output bound is independent of
both the coefficient tuple and the field in which the tuple is supplied. -/
theorem Semialgebraic.uniform_projectDict [Finite τ] (hP : Semialgebraic h P) (j : τ → σ) :
    ∃ B : ℕ, ∀ (L : Type w) [Field L] [Algebra L ℝ] (f : R →+* L),
      (algebraMap L ℝ).comp f = h → ∀ a : ρ → L,
      BoundedDict L (project j (fiberSet P (algebraMap L ℝ ∘ a))) B B := by
  obtain ⟨B, H⟩ := (hP.coordinateImage h j).uniform_fiberDictionary h
  exact ⟨B, fun L _ _ f hf a => hasFormat_iff_boundedDict.mp (H L f _ hf a)⟩

/-- Simultaneous fixed-format dictionaries on all projected fibers. The bound precedes
all specializations and the choice of projection. -/
theorem Semialgebraic.uniform_projectDicts (hP : Semialgebraic h P) :
    ∃ B : ℕ, ∀ (L : Type w) [Field L] [Algebra L ℝ] (f : R →+* L),
      (algebraMap L ℝ).comp f = h → ∀ a : ρ → L,
      BoundedProjectionDicts L (fiberSet P (algebraMap L ℝ ∘ a)) B := by
  classical
  let _ := Fintype.ofFinite σ
  choose b hb using fun I : Finset σ => hP.uniform_projectDict h ((↑) : I → σ)
  refine ⟨Finset.univ.sup b, fun L _ _ f hf a I => ?_⟩
  have H := hb I L f hf a
  exact H.mono_budget (Finset.le_sup (Finset.mem_univ I)) (Finset.le_sup (Finset.mem_univ I))

/-- With arbitrary real specialization, the smallest field generated by the parameter values
and original coefficients suffices. This is often used with a countable base for RealRank. -/
theorem Semialgebraic.uniform_parameterField_projectDicts (hP : Semialgebraic h P) :
    ∃ B : ℕ, ∀ a : ρ → ℝ, BoundedProjectionDicts (parameterField h a) (fiberSet P a) B := by
  obtain ⟨B, H⟩ := hP.uniform_projectDicts h
  refine ⟨B, fun a => ?_⟩
  let L := parameterField h a
  exact H L (h.codRestrict L (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))) rfl
    (fun i => ⟨a i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩)

end Families

/-- High labels of a joint label/witness set. This is literally the existential real
projection-interior test, not a comparison of natural-number dimensions at the empty set. -/
def rankMask (S : Set (ι ⊕ σ → ℝ)) (k : ℕ) : Set (ι → ℝ) := RankGE S k

private theorem fiberSet_assoc (P : (ρ ⊕ (ι ⊕ σ) → ℝ) → Prop) (u : ρ ⊕ ι → ℝ) :
    fiberSet (fun w => P (w ∘ (Equiv.sumAssoc ρ ι σ).symm)) u =
      fiberSet (fiberSet P (u ∘ Sum.inl)) (u ∘ Sum.inr) := by
  ext x
  apply iff_of_eq (congrArg P ?_)
  funext i
  rcases i with i | i | i <;> rfl

/-- Keep the coefficient *and* label slots free when applying the QE rank test. -/
theorem Semialgebraic.rankMaskFamily [Finite σ] (h : R →+* ℝ)
    {P : (ρ ⊕ (ι ⊕ σ) → ℝ) → Prop} (hP : Semialgebraic h P) (k : ℕ) :
    Semialgebraic h (operatorFamily P (fun S => rankMask S k)) := by
  apply ((hP.reindex h (Equiv.sumAssoc ρ ι σ).symm).rankGE h k).congr h
  intro u
  change RankGE _ k u ↔ RankGE (fiberSet P (u ∘ Sum.inl)) k (u ∘ Sum.inr)
  simp only [RankGE, fiberSet_assoc]

/-- Compile high labels and all their coordinate projections *before* choosing coefficients. -/
theorem Semialgebraic.uniform_rankMask_projectDicts [Finite ι] [Finite σ] (h : R →+* ℝ)
    {P : (ρ ⊕ (ι ⊕ σ) → ℝ) → Prop} (hP : Semialgebraic h P) (k : ℕ) :
    ∃ B : ℕ, ∀ (L : Type w) [Field L] [Algebra L ℝ] (f : R →+* L),
      (algebraMap L ℝ).comp f = h → ∀ a : ρ → L,
      BoundedProjectionDicts L (rankMask (fiberSet P (algebraMap L ℝ ∘ a)) k) B :=
  (hP.rankMaskFamily h k).uniform_projectDicts h

/-- A high mask for a *specified* projection of the witness fiber. The result is still a
joint predicate in coefficient slots and label coordinates, so it can be intersected with
a label-normalization condition before calling `uniform_projectDicts`. -/
theorem Semialgebraic.coordInteriorFamily [Finite σ] [Finite τ] (h : R →+* ℝ)
    {P : (ρ ⊕ (ι ⊕ σ) → ℝ) → Prop} (hP : Semialgebraic h P) (j : τ → σ) :
    Semialgebraic h (operatorFamily P (fun S => {a | (interior (project j (fiberSet S a))).Nonempty})) := by
  apply ((hP.reindex h (Equiv.sumAssoc ρ ι σ).symm).coordinateInterior h j).congr h
  intro u
  change (interior (project j _)).Nonempty ↔ (interior (project j _)).Nonempty
  rw [fiberSet_assoc]

/-- A bounded-format real set admits the *same input format* over a countable extension
of any preassigned countable base field. Use its finite integer-family code, not one
arbitrary real coefficient field per projected dictionary. -/
theorem HasFormat.exists_countable_model [Finite σ] (K : Type*) [Field K] [Algebra K ℝ] [Countable K]
    {S : Set (σ → ℝ)} {n : ℕ} (H : HasFormat (RingHom.id ℝ) S n) :
    ∃ L : IntermediateField K ℝ, Countable L ∧ HasFormat (algebraMap L ℝ) S n := by
  obtain ⟨a, ha⟩ := (hasFormat_iff_exists_code _ _ _).mp H
  let L := PointField K a
  refine ⟨L, countable_pointField a, (hasFormat_iff_exists_code _ _ _).mpr ?_⟩
  exact ⟨fun i => ⟨a i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, ha⟩

/-- The input is now an *arbitrary* set of bounded sign format, not a fixed predicate.
Use the integer universal family and its original-field coefficient code. -/
theorem uniform_format_projectDicts (σ : Type*) [Finite σ] (n : ℕ) :
    ∃ B : ℕ, ∀ (K : Type w) [Field K] [Algebra K ℝ] (S : Set (σ → ℝ)),
      HasFormat (algebraMap K ℝ) S n → BoundedProjectionDicts K S B := by
  obtain ⟨B, H⟩ := (semialgebraic_universal σ n).uniform_projectDicts _
  refine ⟨B, fun K _ _ S hS => ?_⟩
  obtain ⟨a, rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  exact H K (Int.castRingHom K) (RingHom.ext_int ..) a

/-- One output budget for a bounded input relation and all its high-fiber label masks.
`B` precedes the field, all polynomial coefficients, the sign truth table, the threshold,
and the projected slots. Arbitrary finite label and witness index types, including empty. -/
theorem uniform_format_rankMasks (ι σ : Type*) [Finite ι] [Finite σ] (n : ℕ) :
    ∃ B : ℕ, ∀ (K : Type w) [Field K] [Algebra K ℝ] (S : Set (ι ⊕ σ → ℝ)),
      HasFormat (algebraMap K ℝ) S n → BoundedProjectionDicts K S B ∧
        ∀ k : ℕ, BoundedProjectionDicts K (rankMask S k) B := by
  classical
  let _ := Fintype.ofFinite σ
  let m := Fintype.card σ
  have hU := semialgebraic_universal (ι ⊕ σ) n
  choose b hb using fun k : Fin (m+1) => hU.uniform_rankMask_projectDicts _ (k : ℕ)
  obtain ⟨d, hd⟩ := uniform_format_projectDicts (ι ⊕ σ) n
  let B := max d (Finset.univ.sup b)
  refine ⟨B, fun K _ _ S hS => ⟨(hd K S hS).mono_budget (le_max_left ..), fun k => ?_⟩⟩
  by_cases hk : k ≤ m
  · let i : Fin (m+1) := ⟨k, by omega⟩
    obtain ⟨a, rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
    exact (hb i K (Int.castRingHom K) (RingHom.ext_int ..) a).mono_budget
      ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right ..))
  · have he : rankMask S k = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨j, _⟩ =>
      hk (by simpa only [Fintype.card_fin, m] using Fintype.card_le_of_embedding j)
    intro I
    rw [he, project, image_empty]
    exact ⟨∅, fun _ hx => hx.elim, by simp, by simp⟩

end RQE
end Erdos1083
