import Submission.Proof.Work.ExchangeRank6

/-! # Generic ordinary resection of arbitrary real endpoint supports

Choose the section matrix *after* the parameters of the old exceptional locus. A true
nonzero marker satisfies one independent linear constraint on every row over the
field of that marker. Exchanging the two finite parameter fields gives the exact
codimension cost. No irreducible component, smoothness or algebraic closedness
hypothesis is used here.
-/

noncomputable section
namespace Erdos1083.RealResection
open Module Finset Algebra RealRank Set

variable {K L I J : Type*} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]

/-- One homogeneous equation per row. This is exactly membership in the kernel of
the section map represented by `A`. -/
def Hit (A : I × J → L) (x : J → L) : Prop := ∀ i, ∑ j, A (i,j) * x j = 0

/-- Given a nonzero `x`, a hit determines one whole pivot column of `A` over `K(x)`. -/
theorem row_rank {A : I × J → L} {x : J → L} (hx : x ≠ 0) (h : Hit A x) :
    trdeg (PointField K x) (PointField (PointField K x) A) ≤
      (Fintype.card I * (Fintype.card J - 1) : ℕ) := by
  classical
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  change x p ≠ 0 at hp
  let F := PointField K x
  let B (k : I × {j : J // j ≠ p}) := A (k.1,k.2.val)
  let U := PointField F B
  have hxU (j : J) : x j ∈ U := U.algebraMap_mem (⟨_, IntermediateField.subset_adjoin K _ ⟨j,rfl⟩⟩ : F)
  have hB (i : I) (j : J) (ne : j ≠ p) : A (i,j) ∈ U :=
    IntermediateField.subset_adjoin _ _ ⟨(i,⟨j,ne⟩),rfl⟩
  have eqU : PointField F A = U := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      by_cases hj : j=p
      · subst j
        let s := ∑ j ∈ univ.erase p, A (i,j) * x j
        have hsum : s + A (i,p) * x p = 0 := (sum_erase_add _ _ (mem_univ p)).trans (h i)
        have he : A (i,p) = -s/x p := (eq_div_iff hp).mpr (by linear_combination hsum)
        rw [he]
        apply U.div_mem _ (hxU p)
        exact U.neg_mem (U.sum_mem (fun j hj => U.mul_mem (hB i j (mem_erase.mp hj).1) (hxU j)))
      · exact hB i j hj
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨a,rfl⟩
      exact IntermediateField.subset_adjoin F _ ⟨(a.1,a.2.val),rfl⟩
  change trdeg F (PointField F A) ≤ _
  rw [eqU]
  obtain ⟨T,hT,_⟩ := exists_basis_coords (K := F) B
  have hcard := T.card_le_univ
  rw [Fintype.card_prod,Fintype.card_subtype_compl] at hcard
  have hsingle : Fintype.card {j : J // j = p} = 1 := Fintype.card_unique
  rw [hsingle] at hcard
  rw [show trdeg F U = T.card from hT]
  exact_mod_cast hcard

/-- A generic `c`-row section costs `c` transcendence degrees even when one considers
an arbitrary previously chosen exceptional locus. Valid over any extension field. -/
theorem resection_rank (A : I × J → L) (hi : AlgebraicIndependent K A) (x : J → L)
    (hx : x ≠ 0) (h : Hit A x) :
    trdeg (PointField K A) (PointField (PointField K A) x) + Fintype.card I ≤
      trdeg K (PointField K x) := by
  have rrow := row_rank (K := K) hx h
  have rind := rank_ge_of_indep (K := K) (x := A) id hi
  have rex := exchange_trdeg (K := K) A x
  obtain ⟨T,hT,_⟩ := exists_basis_coords (K := K) A
  obtain ⟨U,hU,_⟩ := exists_basis_coords (K := PointField K A) x
  obtain ⟨W,hW,_⟩ := exists_basis_coords (K := K) x
  obtain ⟨Y,hY,_⟩ := exists_basis_coords (K := PointField K x) A
  rw [hT,hU,hW,hY] at rex
  rw [hY] at rrow
  rw [hT,Fintype.card_prod] at rind
  rw [hU,hW]
  have h₁ : T.card+U.card=W.card+Y.card := by exact_mod_cast rex
  have h₂ : Y.card ≤ Fintype.card I * (Fintype.card J-1) := by exact_mod_cast rrow
  have h₃ : Fintype.card I * Fintype.card J ≤ T.card := by exact_mod_cast rind
  have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨(Function.ne_iff.mp hx).choose⟩
  have hm : Fintype.card I * (Fintype.card J-1) + Fintype.card I = Fintype.card I * Fintype.card J := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  exact_mod_cast (show U.card+Fintype.card I ≤ W.card by omega)

variable [Algebra K ℝ]
/-- The nonzero slice, in the ORIGINAL coordinates; includes any finite list of
normalized projective charts after restriction. -/
def slice (A : I × J → ℝ) (S : Set (J → ℝ)) := {x ∈ S | x ≠ 0 ∧ Hit A x}

/-- The dimension after resection is ≤`h−c` from any uniform pointwise rank envelope
on the old locus. No format/dictionary premise on the *new* slice is needed. -/
theorem dim_slice_le_of_rank [Countable K] (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : Set (J → ℝ)) {h : ℕ} (hr : ∀ x∈S, trdeg K (PointField K x) ≤ h) :
    dim (slice A S) ≤ h - Fintype.card I := by
  classical
  let F := PointField K A
  have : Countable F := countable_pointField A
  apply Finset.sup_le
  intro T hT
  obtain ⟨x,hx,lo⟩ := rank_point_of_open (K := F) _ (mem_active.mp hT)
  obtain ⟨hxS,hx₀,hAx⟩ := hx
  have hle := (add_le_add lo (le_rfl : (Fintype.card I : Cardinal) ≤ _)).trans ((resection_rank A hi x hx₀ hAx).trans (hr _ hxS))
  rw [Fintype.card_coe] at hle
  have hh : T.card + Fintype.card I ≤ h := by exact_mod_cast hle
  omega

/-- Codimension for generic real resection of a whole previously chosen support. To
obtain a section simultaneously satisfying finite extra nonzero determinant conditions
one may take the independent tuple over a countable field containing their coefficients. -/
theorem dim_slice_le [Countable K] (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : Set (J → ℝ)) (hS : ProjectionDicts K S) :
    dim (slice A S) ≤ dim S - Fintype.card I :=
  dim_slice_le_of_rank A hi S (fun _ hx => rank_le_dim hS hx)

/-- No truncation loophole: dimensions below codimension give an EMPTY real section
away from the origin, not merely a zero-dimensional one. -/
theorem slice_eq_empty (A : I × J → ℝ) (hi : AlgebraicIndependent K A)
    (S : Set (J → ℝ)) (hS : ProjectionDicts K S) (h : dim S < Fintype.card I) : slice A S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,h0,hAx⟩
  have hle := (resection_rank A hi x h0 hAx).trans (rank_le_dim hS hx)
  have hw : (Fintype.card I : Cardinal) ≤ (dim S : Cardinal) := (le_add_self).trans hle
  exact h.not_ge (by exact_mod_cast hw)

section Matrix
open Matrix
omit [Fintype I] in
/-- `SectionInc.exists_generic_*` returns a `Matrix` and a true linear kernel. The
hit predicate is definitionally the pointwise kernel equation in that exact chart. -/
lemma hit_iff_mem_ker (A : Matrix I J L) (v : J → L) :
    Hit (fun p : I × J => A p.1 p.2) v ↔ v ∈ A.mulVecLin.ker := by
  constructor
  · intro h
    apply LinearMap.mem_ker.mpr
    exact funext h
  · intro h i
    exact congr_fun (LinearMap.mem_ker.mp h) i

/-- On any normalized locus that omits zero one may use literally its intersection
with the freshly chosen scalar-section kernel in the original coordinates. -/
theorem dim_inter_kernel [Countable K] (A : Matrix I J ℝ)
    (hi : AlgebraicIndependent K (fun ij : I × J => A ij.1 ij.2)) (S : Set (J → ℝ))
    (hS : ProjectionDicts K S) (h0 : 0 ∉ S) :
    dim (S ∩ (A.mulVecLin.ker : Set (J → ℝ))) ≤ dim S - Fintype.card I := by
  have heq : S ∩ (A.mulVecLin.ker : Set (J → ℝ)) = slice (fun ij : I×J => A ij.1 ij.2) S := by
    ext x
    change _ ∧ _ ↔ _ ∧ _ ∧ _
    rw [hit_iff_mem_ker]
    exact ⟨fun ⟨hx,hy⟩ => ⟨hx,fun eq => h0 (eq ▸ hx),hy⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [heq]
  exact dim_slice_le _ hi _ hS
end Matrix

end Erdos1083.RealResection
