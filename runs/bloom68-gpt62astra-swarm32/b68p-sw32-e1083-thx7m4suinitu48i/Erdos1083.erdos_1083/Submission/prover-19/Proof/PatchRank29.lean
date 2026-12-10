import Submission.Proof.Endpoint29QE

/-! .                                                            

                                                                                           
                                                                                          
                                                                                            
-/

open MvPolynomial Set Filter Finset
open scoped Classical Topology
noncomputable section
namespace Erdos1083.Strat.Block

variable {n : ℕ} {K : Type*} [CommRing K] (b : Block (Fin n) K) (ν : K →+* ℝ)

/-- .                                                                                          
                                                                    -/
lemma PatchAt.patchSet {b : Block (Fin n) K} {ν : K →+* ℝ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : b.PatchAt ν S x) : b.PatchAt ν (b.patchSet ν S) x := by
  refine ⟨hx.1,?_⟩
  filter_upwards [hx.1.eventually_valid, eventually_eventually_nhdsWithin.mpr hx.2] with y hy hs
  exact ⟨hy,hs⟩

theorem patch_dim_eq {S : Set (Fin n → ℝ)} (hn : (b.patchSet ν S).Nonempty) :
    RealRank.dim (b.patchSet ν S) = n-b.k := by
  refine le_antisymm (projLE_iff_dim_le.mp ?_) ?_
  · intro k ⟨j,hj⟩
    by_contra! high
    let D := max 1 b.guardedComplexity
    obtain ⟨q,hq,-,hz⟩ := realProbeBound_spec (D := D) (b.mapCoeff ν) (fun a => X (j a))
      (fun i => ((b.mapCoeff ν).eqnDegree_le_guard i).trans
        ((guardedComplexity_mapCoeff_le b ν).trans (le_max_right ..)))
      (fun i => (totalDegree_X _).le.trans (le_max_left ..)) (by change n < k+b.k; omega)
    obtain ⟨u,hu,hu'⟩ := (AC.dense_eval_ne_zero q hq).inter_open_nonempty _ isOpen_interior hj
    obtain ⟨x,hx,rfl⟩ := interior_subset hu
    exact hu' (by simpa only [eval_X,Function.comp_def] using hz x hx.1)
  · obtain ⟨x,hx⟩ := hn
    exact (PatchAt.projGE (show b.PatchAt ν (b.patchSet ν S) x from hx.patchSet)).dim_le

/-- .                                                                                -/
theorem dim_le_of_subset_regLocus {S : Set (Fin n → ℝ)} (hS : S ⊆ (b.mapCoeff ν).regLocus) :
    RealRank.dim S ≤ n-b.k := by
  have hsub : S ⊆ b.patchSet ν Set.univ := fun x hx => ⟨hS hx,Filter.univ_mem⟩
  by_cases hn : S.Nonempty
  · exact Finset.sup_mono (f := Finset.card) (RealRank.active_mono hsub) |>.trans (b.patch_dim_eq ν (hn.mono hsub)).le
  · exact projLE_iff_dim_le.mp (fun _ h => (hn h.nonempty).elim)

private theorem dim_le_of_covered_blocks {B : Type*} [CommRing B] (μ : B →+* ℝ)
    (s : Set (Fin n → ℝ)) (C : Finset (Block (Fin n) B)) {k : ℕ}
    (hc : ∀ c ∈ C, n-c.k ≤ k) (hs : ∀ x ∈ s, ∃ c ∈ C, (c.mapCoeff μ).ValidAt (eval x)) :
    RealRank.dim s ≤ k := by
  apply projLE_iff_dim_le.mp
  intro r ⟨j,ho⟩
  by_contra! high
  have rel (c : C) : ∃ p : MvPolynomial (Fin r) ℝ, p ≠ 0 ∧ ∀ x, (c.val.mapCoeff μ).ValidAt (eval x) →
      eval (x ∘ j) p = 0 := by
    let b' := c.val.mapCoeff μ
    obtain ⟨q,hq,-,hz⟩ := realProbeBound_spec (D := max b'.guardedComplexity 1) b' (fun i => X (j i))
      (fun i => (b'.eqnDegree_le_guard i).trans (le_max_left ..)) (fun i => (totalDegree_X _).le.trans (le_max_right ..))
      (by change n < r + c.val.k; have := hc _ c.property; omega)
    exact ⟨q,hq,by simpa only [eval_X,Function.comp_def] using hz⟩
  choose q hq hzero using rel
  obtain ⟨u,hu,hn⟩ := (AC.dense_eval_ne_zero (∏ c : C,q c) (prod_ne_zero_iff.mpr fun c _ => hq c)).inter_open_nonempty _ isOpen_interior ho
  obtain ⟨x,hx,rfl⟩ := interior_subset hu
  obtain ⟨c,hc,hv⟩ := hs x hx
  apply hn
  rw [map_prod,prod_eq_zero_iff]
  exact ⟨⟨c,hc⟩,mem_univ _,hzero _ _ hv⟩

/-- .                                                                                  
                                                                                            
                                                                                             -/
theorem dim_lt_of_everywhere_proper [Nontrivial K] {S : Set (Fin n → ℝ)}
    (Q : Finset (MvPolynomial (Fin n) K)) (hv : S ⊆ (b.mapCoeff ν).regLocus)
    (hne : (S ∩ queryZeros Q ν).Nonempty) (hproper : ∀ x ∈ S, ¬ b.ZeroGerm Q ν x) :
    RealRank.dim (S ∩ queryZeros Q ν) < n-b.k := by
  let D := max b.guardedComplexity (Q.sup totalDegree)
  obtain ⟨Z,L,hd⟩ := b.cutDescription_finset Q ν (le_max_left .. : b.guardedComplexity ≤ D)
    (fun p hp => (le_sup (f := totalDegree) hp).trans (le_max_right ..))
  have build (x) (hx : x ∈ S ∩ queryZeros Q ν) : ∃ c ∈ L.toFinset, (c.mapCoeff ν).ValidAt (eval x) := by
    obtain ⟨c,hc,hv',-⟩ := hd.proper_patch (hx := (⟨hv hx.1,Filter.univ_mem⟩ : b.PatchAt ν Set.univ x)) hx.2 (hproper x hx.1)
    exact ⟨c,List.mem_toFinset.mpr hc,hv'⟩
  have rank {c} (hc : c ∈ L.toFinset) : b.k < c.k ∧ c.k ≤ n := by
    simpa only [Fintype.card_fin] using hd.rank _ (List.mem_toFinset.mp hc)
  have h := dim_le_of_covered_blocks ν (S ∩ queryZeros Q ν) L.toFinset (k := n-b.k-1)
    (fun _ hc => by have := rank hc; omega) build
  obtain ⟨x,hx⟩ := hne
  obtain ⟨c,hc,-⟩ := build x hx
  have := rank hc
  omega

end Erdos1083.Strat.Block
end
