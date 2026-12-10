import Submission.Proof.RealSupport29

/-! .                                                          

                                                                                            
                                                                                             
                                                                                              
                                                                                         
-/

open Set Filter MvPolynomial Finset
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable {n h D : ℕ} {K : Type*} [CommRing K] {ι : Type*}

/-- .                                                        -/
def queryZeros {σ : Type*} (Q : Finset (MvPolynomial σ K)) (ν : K →+* ℝ) : Set (σ → ℝ) :=
  {x | ∀ p ∈ Q, eval₂ ν x p = 0}

@[simp] lemma zeroGerm_iff_patchMem {σ : Type*} (b : Block σ K) (Q : Finset (MvPolynomial σ K))
    (ν : K →+* ℝ) (x : σ → ℝ) : b.ZeroGerm Q ν x ↔ queryZeros Q ν ∈ 𝓝[(b.mapCoeff ν).eqLocus] x := by
  simp only [ZeroGerm,eval_map]; rfl

/-- .                                                                      -/
lemma CutDescription.proper_patch {b : Block (Fin n) K} {S : Set (Fin n → ℝ)} {ν : K →+* ℝ}
    {Q Z : Finset (MvPolynomial (Fin n) K)} {L : List (Block (Fin n) K)} {C : ℕ}
    (desc : b.CutDescription {sqTest Q} ν C Z L) {x : Fin n → ℝ} (hx : b.PatchAt ν S x)
    (hq : x ∈ queryZeros Q ν) (hpr : ¬ b.ZeroGerm Q ν x) :
    ∃ c ∈ L, c.PatchAt ν (S ∩ queryZeros Q ν) x := by
  have v : VanishAt {sqTest Q} ν x := by
    simpa [VanishAt,eval_map,queryZeros,sqTest_zero_iff] using hq
  obtain ⟨c,hc,hv,hh⟩ := desc.proper x hx.1 v (fun h => hpr ((b.zeroGerm_sqTest_iff ..).mp h))
  exact ⟨c,hc,hv,inter_mem ((nhdsWithin_mono x (desc.child_eqLocus_subset hc)) hx.2)
    ((c.zeroGerm_iff_patchMem ..).mp ((c.zeroGerm_sqTest_iff ..).mp hh))⟩

/-- .                                                                                    
                                                           -/
lemma WallDescent.cover_patch {J : Type*} {b : Block (Fin n) K} {S : Set (Fin n → ℝ)} {ν : K →+* ℝ}
    {j : J ↪ Fin n} {P : MvPolynomial J K} {L : List (Block (Fin n) K)} {C : ℕ}
    (w : b.WallDescent ν j P C L) {x : Fin n → ℝ} (hx : b.PatchAt ν S x)
    (hwall : eval₂ ν (x ∘ j) P = 0) :
    ∃ c ∈ L, c.PatchAt ν (S ∩ {z | eval₂ ν (z ∘ j) P = 0}) x := by
  obtain ⟨c,hc,hv,hh⟩ := w.cover x hx.1 hwall
  exact ⟨c,hc,hv,inter_mem ((nhdsWithin_mono x (w.child_eqLocus_subset hc)) hx.2) hh⟩

/-- .                                                                                     
                                                        -/
def properProbeBound (n h D : ℕ) :=
  let F := formatBound (Fin n) 1 (2*D)
  F * realProbeBound n (h+1) (max D F)

/-- .                                                                                          
                                                                                               
                                                                                              
                                                                                             
                                                     -/
theorem proper_projectionRelations (b : Block (Fin n) K) (ν : K →+* ℝ)
    (hb : b.guardedComplexity ≤ D) (S : Set (Fin n → ℝ)) (Q : Finset (MvPolynomial (Fin n) K))
    (hQ : ∀ p ∈ Q, p.totalDegree ≤ D) (g : ι → MvPolynomial (Fin n) ℝ) (hg : ∀ i, (g i).totalDegree ≤ D)
    (hd : n-b.k ≤ h+1 ∨ ProjLE (S ∩ queryZeros Q ν) h) (E : Finset (ι → ℝ))
    (hE : ∀ y ∈ E, ∃ x, b.PatchAt ν S x ∧ x ∈ queryZeros Q ν ∧ ¬b.ZeroGerm Q ν x ∧
      y = fun i => eval x (g i)) :
    DependGrid.ProjectionRelations E (h+1) (properProbeBound n h D) := by
  let F := formatBound (Fin n) 1 (2*D)
  obtain ⟨Z,L,desc⟩ := b.cutDescription_finset Q ν hb hQ
  let U := L.toFinset.filter (fun c => n-c.k ≤ h)
  have hc {c : Block (Fin n) K} (hz : c ∈ U) : c ∈ L ∧ n-c.k ≤ h := by
    simpa only [U,mem_filter,List.mem_toFinset] using hz
  intro j
  have rel (c : U) : ∃ p : MvPolynomial (Fin (h+1)) ℝ, p ≠ 0 ∧
      p.totalDegree ≤ realProbeBound n (h+1) (max D F) ∧ ∀ x, (c.1.mapCoeff ν).ValidAt (eval x) →
        eval (fun i => eval x (g (j i))) p = 0 := by
    obtain ⟨hz,hn⟩ := hc c.property
    have H := ((c.1.guardedComplexity_mapCoeff_le ν).trans (desc.child_complexity _ hz)).trans (le_max_right D F)
    exact realProbeBound_spec _ _ (fun i => (eqnDegree_le_guard _ i).trans H)
      (fun i => (hg _).trans (le_max_left ..)) (by change n < h+1+c.val.k; omega)
  choose p hp hdeg hz using rel
  refine ⟨∏ c : U,p c,prod_ne_zero_iff.mpr (fun c _ => hp c),?_,?_⟩
  · calc
      _ ≤ ∑ c : U, (p c).totalDegree := totalDegree_finsetProd ..
      _ ≤ ∑ _ : U, realProbeBound n (h+1) (max D F) := sum_le_sum fun c _ => hdeg c
      _ = U.card * realProbeBound n (h+1) (max D F) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (((card_filter_le ..).trans (List.toFinset_card_le _)).trans desc.length_le)
  · intro y hy
    obtain ⟨x,hx,qx,hpr,rfl⟩ := hE y hy
    obtain ⟨c,hc,hv⟩ := desc.proper_patch hx qx hpr
    have hn : n-c.k ≤ h := by
      rcases hd with hs | hs
      · have := (desc.rank c hc).1; omega
      · exact hs _ hv.projGE
    rw [map_prod,prod_eq_zero_iff]
    exact ⟨⟨c,mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hn⟩⟩,mem_univ _,hz _ _ hv.1⟩

/-- .                                                                           -/
theorem proper_coordinateRelations (b : Block (Fin n) K) (ν : K →+* ℝ)
    (hb : b.guardedComplexity ≤ D) (S : Set (Fin n → ℝ)) (Q : Finset (MvPolynomial (Fin n) K))
    (hQ : ∀ p ∈ Q, p.totalDegree ≤ D) (e : ι → Fin n)
    (hd : n-b.k ≤ h+1 ∨ ProjLE (S ∩ queryZeros Q ν) h) (E : Finset (ι → ℝ))
    (hE : ∀ y ∈ E, ∃ x, b.PatchAt ν S x ∧ x ∈ queryZeros Q ν ∧ ¬b.ZeroGerm Q ν x ∧ y = x ∘ e) :
    DependGrid.ProjectionRelations E (h+1) (properProbeBound n h (max 1 D)) := by
  refine b.proper_projectionRelations ν (hb.trans (le_max_right ..)) S Q
    (fun p hp => (hQ p hp).trans (le_max_right ..)) (fun i => X (e i))
      (fun _ => (le_of_eq (totalDegree_X _)).trans (le_max_left ..)) hd E ?_
  simpa only [eval_X,Function.comp_def] using hE

end Erdos1083.Strat.Block
end
