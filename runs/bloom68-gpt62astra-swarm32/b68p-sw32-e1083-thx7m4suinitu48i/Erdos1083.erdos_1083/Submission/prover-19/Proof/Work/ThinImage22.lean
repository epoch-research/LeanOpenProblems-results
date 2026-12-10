import Submission.Proof.Work.RealCoordRank

/-! .                                                              

                                                                          
                                                                             
                                                                          
                                                                           
-/

noncomputable section
namespace Erdos1083.ThinImage22
open RealRank Algebra MvPolynomial Set

private theorem trdeg_lt_slots {K ι : Type*} [Field K] [Algebra K ℝ] [Fintype ι]
    (w : ι → ℝ) (h : ¬ AlgebraicIndependent K w) :
    trdeg K (PointField K w) ≤ ((Fintype.card ι - 1 : ℕ) : Cardinal) := by
  classical
  obtain ⟨J,hJ,hi⟩ := exists_basis_coords (K := K) w
  have hne : J ≠ Finset.univ := by
    rintro rfl
    apply h
    let f (i : ι) : (Finset.univ : Finset ι) := ⟨i,Finset.mem_univ _⟩
    exact hi.comp f (fun _ _ e => congrArg Subtype.val e)
  rw [hJ]
  exact_mod_cast Nat.le_sub_one_of_lt ((Finset.card_lt_iff_ne_univ J).mpr hne)

private theorem eval_mem {K ι : Type*} [Field K] [Algebra K ℝ] (w : ι → ℝ) (p : MvPolynomial ι K) :
    aeval w p ∈ PointField K w := by
  let S := PointField K w
  let w' (i : ι) : S := ⟨w i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have H := comp_aeval_apply w' S.val p
  exact H ▸ (aeval w' p).property

/-- .                                                                        
                                                                              -/
theorem dim_image_fiber {K ι σ : Type*} [Fintype ι] [Fintype σ] [Field K] [Algebra K ℝ] [Countable K]
    {Z : Set (ι → ℝ)} {P : MvPolynomial ι K} (hP : P ≠ 0) (hZ : ∀ w ∈ Z, aeval w P = 0)
    (u : (ι → ℝ) → σ → ℝ) (hu : ∀ w ∈ Z, ∀ i, u w i ∈ PointField K w) :
    dim (u '' Z) ≤ Fintype.card ι - 1 := by
  apply Finset.sup_le
  intro J hJ
  obtain ⟨q,⟨w,hw,rfl⟩,hq⟩ := rank_point_of_open (K := K) (fun j : J => j.val) (mem_active.mp hJ)
  have hnd : ¬ AlgebraicIndependent K w := fun hi => hP (hi.eq_zero_of_aeval_eq_zero P (hZ w hw))
  have hsub : PointField K (u w) ≤ PointField K w :=
    IntermediateField.adjoin_le_iff.mpr (fun _ ⟨i,hi⟩ => hi ▸ hu w hw i)
  let f := IntermediateField.inclusion hsub
  have H := hq.trans ((trdeg_le_of_injective f f.injective).trans (trdeg_lt_slots w hnd))
  simpa only [Fintype.card_coe, Nat.cast_le] using H

/-- .                                                                            
                                                                          -/
theorem dim_poly_image {ι σ : Type*} [Fintype ι] [Fintype σ] {P : MvPolynomial ι ℝ} (hP : P ≠ 0)
    (phi : σ → MvPolynomial ι ℝ) :
    dim ((fun w i => eval w (phi i)) '' {w | eval w P = 0}) ≤ Fintype.card ι - 1 := by
  classical
  let T : Finset (MvPolynomial ι ℝ) := insert P (Finset.univ.image phi)
  let A := T.biUnion (fun p => p.coeffs)
  let K := PointField ℚ (fun a : A => (a.val : ℝ))
  let : Countable K := countable_pointField (K := ℚ) (fun a : A => a.val)
  have lift (p : MvPolynomial ι ℝ) (hp : p ∈ T) : ∃ a : MvPolynomial ι K, map (algebraMap K ℝ) a = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    have hcA : c ∈ A := Finset.mem_biUnion.mpr ⟨p,hp,hc⟩
    exact ⟨⟨c,IntermediateField.subset_adjoin ℚ _ ⟨⟨c,hcA⟩,rfl⟩⟩,rfl⟩
  obtain ⟨q,hq⟩ := lift P (Finset.mem_insert_self ..)
  apply dim_image_fiber (K:=K) (P:=q)
  · intro h; apply hP; simp [← hq,h]
  · intro w hw; simpa only [Set.mem_ofPred_eq, ← hq, eval_map, ← aeval_def] using hw
  · intro w _ i
    obtain ⟨p,hp⟩ := lift (phi i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem phi (Finset.mem_univ _)))
    rw [← hp,eval_map, ← aeval_def]
    exact eval_mem w p












end Erdos1083.ThinImage22
