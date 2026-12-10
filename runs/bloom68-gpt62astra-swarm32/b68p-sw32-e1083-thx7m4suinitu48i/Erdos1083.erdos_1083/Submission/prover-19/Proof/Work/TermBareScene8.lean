import Submission.Proof.Work.TermNative8

/-! # Intrinsic dimensions for full-slot compressed endpoints

Normalize by *any* unit slot. Scaling by one extra independent parameter debits
one from the dimension of the whole real cone in these same coordinates. In the
blue case the genuine nonzero homogeneous transported quadratic debits one more.
No irreducibility, tangent-space regularity, or particular pivot is required.
-/
noncomputable section
namespace Erdos1083.TermBareScene8
open RealRank TermNative8 Algebra MvPolynomial
variable {ι K L : Type*} [Fintype ι] [Field K] [Field L] [Algebra K L]

section Scale
variable [Algebra K ℝ] [Countable K]

/-- For every unit-normalized real tuple there is a scalar whose multiplication
on the tuple increases the coordinate rank by at least one. -/
theorem exists_scale_raise (x : ι → ℝ) (hx : 1 ∈ Set.range x) :
    ∃ c : ℝ, c ≠ 0 ∧ trdeg K (PointField K x) + 1 ≤ trdeg K (PointField K (c • x)) := by
  let F := PointField K x
  have : Countable F := countable_pointField x
  obtain ⟨v,_,hv⟩ := exists_independent (K:=F) (ι:=Fin 1) (S:=Set.univ) (by simp)
  let c := v 0
  have hc : c ≠ 0 := hv.ne_zero 0
  let y := c • x
  let G := PointField K y
  obtain ⟨i,hi⟩ := hx
  have hy (j : ι) : y j ∈ G := IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
  have hcy : c ∈ G := by simpa [y,hi] using hy i
  have hxy : F ≤ G := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    simpa [y,hc] using G.div_mem (hy j) hcy
  let A := PointField F v
  have hAy : A.restrictScalars K ≤ G := by
    change (IntermediateField.adjoin F _).restrictScalars K ≤ G
    rw [IntermediateField.restrictScalars_adjoin_eq_sup]
    refine sup_le hxy (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro _ ⟨j,rfl⟩
    have : j = 0 := Subsingleton.elim ..
    exact this ▸ hcy
  have hAv : (1 : Cardinal) ≤ trdeg F A := by
    simpa only [Fintype.card_fin,Nat.cast_one] using rank_ge_of_indep (x:=v) id hv
  have : FaithfulSMul F A := (faithfulSMul_iff_algebraMap_injective F A).mpr (algebraMap F A).injective
  refine ⟨c,hc, (add_le_add_right hAv _).trans ?_⟩
  rw [trdeg_add_eq K F (A:=A)]
  exact trdeg_le_of_injective (IntermediateField.inclusion hAy) (IntermediateField.inclusion hAy).injective

/-- Rank bound on an arbitrary scaling-invariant locus gives a dimension bound on
its normalized projective chart union (not a bound on a finite sample). -/
theorem dim_normalize_le (S : Set (ι → ℝ)) {D : ℕ}
    (hscale : ∀ c : ℝ, c ≠ 0 → ∀ x ∈ S, c • x ∈ S)
    (hrank : ∀ y ∈ S, trdeg K (PointField K y) ≤ D) :
    dim (FullRed ι ∩ S) ≤ D-1 := by
  apply Finset.sup_le
  intro J hJ
  obtain ⟨x,⟨hx,hS⟩,hlo⟩ := rank_point_of_open (K:=K) _ (mem_active.mp hJ)
  obtain ⟨c,hc,hc'⟩ := exists_scale_raise (K:=K) x hx
  have hle := (add_le_add_left hlo 1).trans (hc'.trans (hrank _ (hscale c hc x hS)))
  rw [Fintype.card_coe] at hle
  have H : J.card + 1 ≤ D := by exact_mod_cast hle
  omega
end Scale

private theorem rank_le_slots (x : ι → L) : trdeg K (PointField K x) ≤ Fintype.card ι := by
  obtain ⟨I,hI,_⟩ := exists_basis_coords (K:=K) x
  rw [hI]
  exact_mod_cast I.card_le_univ

private theorem rank_le_slots_sub_one (x : ι → L) (h : ¬ AlgebraicIndependent K x) :
    trdeg K (PointField K x) ≤ ((Fintype.card ι - 1 : ℕ) : Cardinal) := by
  classical
  obtain ⟨I,hI,hi⟩ := exists_basis_coords (K:=K) x
  have H : I ≠ Finset.univ := by
    intro he
    let f (i : ι) : I := ⟨i,he ▸ Finset.mem_univ i⟩
    exact h (hi.comp f fun _ _ eq => congrArg Subtype.val eq)
  rw [hI]
  exact_mod_cast Nat.le_pred_of_lt (Finset.card_lt_card ((Finset.ssubset_univ_iff).mpr H))

/-- Red support in the actual full `#ι` homogeneous slots. -/
theorem dim_fullRed (ι : Type*) [Fintype ι] : dim (FullRed ι) ≤ Fintype.card ι - 1 := by
  simpa using dim_normalize_le (K:=ℚ) (Set.univ : Set (ι → ℝ)) (fun _ _ _ _ => Set.mem_univ _)
    (fun y _ => rank_le_slots (K:=ℚ) y)

/-- Blue support: the projectivized real null locus of *any nonzero* real quadratic form
in the same slots. Even for a highly singular quadratic, no one extra unit slot can
restore the lost dimension. -/
theorem dim_fullBlue {Q : QuadraticForm ℝ (ι → ℝ)} (hQ : Q ≠ 0) :
    dim (FullBlue Q) ≤ Fintype.card ι - 2 := by
  obtain ⟨K,hc,hgram,_,_⟩ := exists_countable_format ℚ Q
  let : Countable K := hc
  obtain ⟨p,hp,_⟩ := exists_quadPoly_of_gram (algebraMap K ℝ) Q (fun i j => ⟨⟨_,hgram i j⟩,rfl⟩)
  have hp' : p ≠ 0 := by rintro rfl; exact quadPoly_ne_zero hQ (hp.symm.trans (map_zero _))
  have hr (y : ι → ℝ) (hy : Q y = 0) : trdeg K (PointField K y) ≤ ((Fintype.card ι - 1 : ℕ) : Cardinal) := by
    apply rank_le_slots_sub_one
    intro hi
    apply hp' (hi.eq_zero_of_aeval_eq_zero p ?_)
    rw [MvPolynomial.aeval_def,eval₂_eq_eval_map,hp,eval_quadPoly,hy]
  exact dim_normalize_le (K:=K) {x | Q x = 0} (fun c _ x (hx : Q x = 0) => by
    change Q (c • x) = 0; simp [Q.map_smul,hx]) hr

end Erdos1083.TermBareScene8
