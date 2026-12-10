import Submission.Proof.RealTrace29
import Submission.Proof.Strat29Client

/-! .                                              

                                                                                          
                                                                                          
                                                                                             
                                                                                         
-/

open Set Filter Finset MvPolynomial
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Endpoint29
open Block

variable {α β K : Type*} {n D h : ℕ} [CommRing K]

def proper (b : Block (Fin n) K) (ν : K →+* ℝ) (p : α → Fin n → ℝ)
    (t : β → Finset (MvPolynomial (Fin n) K)) (E : Finset (α × β)) :=
  E.filter fun z => ¬b.ZeroGerm (t z.2) ν (p z.1)

def full (b : Block (Fin n) K) (ν : K →+* ℝ) (p : α → Fin n → ℝ)
    (t : β → Finset (MvPolynomial (Fin n) K)) (E : Finset (α × β)) :=
  E.filter fun z => b.ZeroGerm (t z.2) ν (p z.1)

/-- .                                                                                         
                                                                                         
                                   -/
theorem bill_full [IsNoetherianRing K] (b : Block (Fin n) K) (ν : K →+* ℝ) (p : α → Fin n → ℝ)
    (t : β → Finset (MvPolynomial (Fin n) K)) (X : Finset α) (Y : Finset β)
    (E : Finset (α × β)) (he : E ⊆ X ×ˢ Y) (hr : ∀ u ∈ X, (b.mapCoeff ν).ValidAt (eval (p u)))
    (N : ℕ) (bill : ∀ A ⊆ X, ∀ B ⊆ Y, (∀ u ∈ A, ∀ v ∈ B, p u ∈ queryZeros (t v) ν) →
      (E ∩ (A ×ˢ B)).card ≤ N) :
    (full b ν p t E).card ≤ maskPrice n b.guardedComplexity * N := by
  let m (u : α) := b.fullMask ν Y t (p u)
  let T := X.image m
  have ht : T.card ≤ maskPrice n b.guardedComplexity := by
    have hv (x : Fin n → ℝ) (hx : x ∈ X.image p) : (b.mapCoeff ν).ValidAt (eval x) := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx; exact hr u hu
    simpa only [T,m,Finset.image_image,Function.comp_def] using Verified29.card_fullMasks b ν (X.image p) hv Y t
  let A (B : Finset β) := X.filter (m · = B)
  let F (B : Finset β) := E ∩ (A B ×ˢ B)
  have htrue (B) (hB : B ∈ T) : B ⊆ Y := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hB
    exact filter_subset ..
  have hF (B) (hB : B ∈ T) : (F B).card ≤ N := by
    refine bill (A B) (filter_subset ..) B (htrue _ hB) ?_
    intro u hu v hi
    have h := rectangle_of_fullMask (b := b) (ν := ν) (H := t) (x := p u) (I := Y)
      (hr u (mem_filter.mp hu).1) (mem_filter.mp hu).2 hi
    simpa only [VanishAt,eval_map,queryZeros,Set.mem_ofPred_eq] using h
  apply (card_le_card (t := T.biUnion F) ?_).trans
  · calc
      _ ≤ ∑ B ∈ T, (F B).card := card_biUnion_le
      _ ≤ T.card * N := T.sum_le_card_nsmul _ _ hF
      _ ≤ _ := Nat.mul_le_mul_right N ht
  · intro z hz
    obtain ⟨hm,hf⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (he hm)
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem m hx,
      mem_inter.mpr ⟨hm,mem_product.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hy,hf⟩⟩⟩⟩

/-- .                                                                                      
                                                                                            
                                                                                             
                  -/
theorem fiber_wallDep {m : ℕ} (b : Block (Fin n) K) (ν : K →+* ℝ)
    (p : α → Fin n → ℝ) (t : β → Finset (MvPolynomial (Fin n) K)) (S : Set (Fin n → ℝ))
    (e : Fin m → Fin n) (E₀ E : Finset (α × β)) (hsel : E ⊆ proper b ν p t E₀)
    (hreg : ∀ z ∈ E, b.PatchAt ν S (p z.1)) (htrue : ∀ z ∈ E, p z.1 ∈ queryZeros (t z.2) ν)
    (hc : b.guardedComplexity ≤ D) (v : β) (ht : ∀ q ∈ t v, q.totalDegree ≤ D)
    (hd : n-b.k ≤ h+1 ∨ ProjLE (S ∩ queryZeros (t v) ν) h) :
    DependGrid.ProjectionRelations ((E.filter (fun z => z.2=v)).image
      ((fun u => p u ∘ e) ∘ Prod.fst)) (h+1) (properProbeBound n h (max 1 D)) := by
  refine b.proper_coordinateRelations ν hc S (t v) ht e hd _ ?_
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨hm,rfl⟩ := mem_filter.mp hz
  exact ⟨p z.1,hreg _ hm,htrue _ hm,(mem_filter.mp (hsel hm)).2,rfl⟩

/-- .                                                                                       
                                                                                                  
                                                                                             
                                                 -/
theorem wall_slots {τ : Type*} [Fintype τ] {K : Type*} [Field K]
    (b : Block (Fin n) K) (ν : K →+* ℝ) (j : τ ↪ Fin n) (hj : Set.range j = (Set.range b.col)ᶜ)
    (S : Set (Fin n → ℝ)) (P : MvPolynomial τ K) (hn : P ≠ 0)
    (hc : b.guardedComplexity ≤ D) (hd : P.totalDegree ≤ D) :
    ∃ L : List (Block (Fin n) K), L.length ≤ formatBound (Fin n) 1 D ∧
      (∀ c ∈ L, n - c.k < n - b.k ∧ c.guardedComplexity ≤ formatBound (Fin n) 1 D) ∧
      ∀ x, b.PatchAt ν S x → eval₂ ν (x ∘ j) P = 0 →
        ∃ c ∈ L, c.PatchAt ν (S ∩ {z | eval₂ ν (z ∘ j) P=0}) x := by
  obtain ⟨L,w⟩ := b.wallDescent_of_ne_zero ν j hj (fun i => (b.eqnDegree_le_guard i).trans hc) P hn hd
  exact ⟨L,w.length_le,fun c hm => ⟨by simpa only [Fintype.card_fin] using w.freeDim_lt hm, w.child_complexity c hm⟩,
    fun _ hv hh => w.cover_patch hv hh⟩

end Erdos1083.Strat.Endpoint29
end
