import Submission.Proof.Work.RealRank

/-! # Restricting coordinate transcendence degree via real sign dictionaries -/
namespace Erdos1083.RealRank
open MvPolynomial Set Algebra
noncomputable section
variable {ι J K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev PointField (K : Type*) [Field K] [Algebra K L] (x : ι → L) :=
  IntermediateField.adjoin K (Set.range x)

theorem countable_pointField [Countable K] [Countable ι] (x : ι → L) : Countable (PointField K x) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lift_le_aleph0.mp
  have : Countable (Set.range x) := Set.countable_range x
  have H := IntermediateField.lift_cardinalMk_adjoin_le K (Set.range x)
  exact H.trans (sup_le (sup_le (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)
    (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0)) le_rfl)

/-- An independent subtuple in an extension gives a lower bound on the coordinate field,
not just on the ambient field. -/
theorem rank_ge_of_indep [Fintype J] {x : ι → L} (f : J → ι) (h : AlgebraicIndependent K (x ∘ f)) :
    (Fintype.card J : Cardinal) ≤ trdeg K (PointField K x) := by
  let F := PointField K x
  let y (j : J) : F := ⟨x (f j),IntermediateField.subset_adjoin _ _ ⟨f j,rfl⟩⟩
  have hi : AlgebraicIndependent K y := (F.val.algebraicIndependent_iff F.val.injective).mp h
  simpa only [Cardinal.mk_fintype,Cardinal.lift_natCast,Cardinal.nat_le_lift_iff] using hi.lift_cardinalMk_le_trdeg

/-- Conversely the transcendence basis can be taken as a sublist of the coordinates. -/
theorem exists_basis_coords [Fintype ι] (x : ι → L) : ∃ I : Finset ι,
    trdeg K (PointField K x) = I.card ∧ AlgebraicIndependent K (fun j : I ↦ x j) := by
  classical
  let F := PointField K x
  let y (i : ι) : F := ⟨x i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have htop : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map,← Set.range_comp,← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  have : FaithfulSMul K F := (faithfulSMul_iff_algebraMap_injective K F).mpr (algebraMap K F).injective
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,htop]
    infer_instance
  obtain ⟨B,hB,hbase⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range y)
  have hfin := (finite_range y).subset hB
  let := hfin.fintype
  choose g hg using (fun b : B ↦ hB b.property)
  have hinj : Function.Injective g := fun i j h ↦ Subtype.ext ((hg i).symm.trans ((congrArg y h).trans (hg j)))
  let I := Finset.univ.image g
  have hcard : I.card = Fintype.card B := by rw [show I = _ from rfl,Finset.card_image_of_injective _ hinj,Finset.card_univ]
  have H (i : I) : ∃ b, g b = i.val := (Finset.mem_image.mp i.property).imp fun _ hb ↦ hb.2
  choose f hf using H
  have hf' : Function.Injective f := fun i j h ↦ Subtype.ext ((hf i).symm.trans ((congrArg g h).trans (hf j)))
  refine ⟨I,by rw [hcard,← Cardinal.mk_fintype]; exact hbase.cardinalMk_eq_trdeg.symm,?_⟩
  have hh := (hbase.1.map F.val.injective.injOn).comp f hf'
  convert! hh using 1
  funext j
  change x j.val = (f j).val.val
  rw [← hf j]
  exact congrArg Subtype.val (hg (f j))

section Real
variable [Algebra K ℝ] [Fintype ι]

/-- Projection dimension via active coordinate subsets; zero for the empty locus too. -/
def dim (S : Set (ι → ℝ)) := (active S).sup Finset.card

/-- Certificate sufficient for an UPPER bound on transcendence degrees. -/
def ProjectionDicts (K : Type*) [Field K] [Algebra K ℝ] (S : Set (ι → ℝ)) : Prop :=
  ∀ I : Finset ι, ∃ T : Finset (MvPolynomial I K), Dict (project (fun i : I ↦ (i:ι)) S) T

theorem rank_le_dim {S : Set (ι → ℝ)} (h : ProjectionDicts K S) {x : ι → ℝ} (hx : x∈S) :
    trdeg K (PointField K x) ≤ (dim S : Cardinal) := by
  obtain ⟨I,hi,hind⟩ := exists_basis_coords (K := K) x
  obtain ⟨T,hT⟩ := h I
  have hm : I ∈ active S := mem_active.mpr ⟨_, mem_interior_of_nv hT ⟨x,hx,rfl⟩
    (fun p _ hp hh ↦ hp (hind.eq_zero_of_aeval_eq_zero p hh))⟩
  rw [hi]
  exact_mod_cast Finset.le_sup (f := Finset.card) hm

omit [Fintype ι] in
/-- Nonempty-interior coordinate projections supply points of high rank over ANY given
countable field, even one containing all coordinates of a fixed other label. -/
theorem rank_point_of_open [Countable K] [Fintype J] {S : Set (ι → ℝ)} (f : J → ι)
    (h : (interior (project f S)).Nonempty) :
    ∃ x∈S, (Fintype.card J : Cardinal) ≤ trdeg K (PointField K x) := by
  obtain ⟨_,⟨x,hx,rfl⟩,hi⟩ := exists_independent (K := K) h
  exact ⟨x,hx,rank_ge_of_indep f hi⟩

omit [Fintype ι] in
/-- Rank bound -> actual common bounded-degree polynomial on EACH coordinate
projection. The dictionary belongs to the projected locus, allowing much larger
ambient dimension; no finite-degree bound on the equations defining each point is needed. -/
theorem project_vanisher [Countable K] [Fintype J] {S : Set (ι → ℝ)} (f : J → ι)
    {h D : ℕ} (hj : h < Fintype.card J) (hr : ∀ x∈S, trdeg K (PointField K x) ≤ h)
    {T : Finset (MvPolynomial J K)} (hT : Dict (project f S) T) (hd : ∀ p∈T, p.totalDegree ≤ D) :
    ∃ p : MvPolynomial J K, p ≠ 0 ∧ p.totalDegree ≤ T.card * D ∧ ∀ x∈S, aeval (x ∘ f) p = 0 := by
  obtain ⟨p,hp,hpd,hz⟩ := vanisher hT (by
    intro ho
    obtain ⟨x,hx,hb⟩ := rank_point_of_open (K := K) f ho
    exact (not_le.mpr hj) (by exact_mod_cast hb.trans (hr x hx))) hd
  exact ⟨p,hp,hpd,fun x hx ↦ hz _ ⟨x,hx,rfl⟩⟩

end Real
end
end Erdos1083.RealRank
