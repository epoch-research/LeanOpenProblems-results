import Submission.Proof.StratGermUniform
import Submission.Proof.TubeMasks

/-! .                                                            

                                                                                           
                                                                                         
                                                                 -/

open Set MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Erdos1083.Strat.Block

variable {ι : Type*} {K : Type*} [CommRing K] {n : ℕ}

def fullMask (b : Block (Fin n) K) (ν : K →+* ℝ) (I : Finset ι)
    (H : ι → Finset (MvPolynomial (Fin n) K)) (x : Fin n → ℝ) : Finset ι :=
  I.filter (fun i => b.ZeroGerm (H i) ν x)

theorem card_fullMasks [IsNoetherianRing K] (B : TubeAmbient n) (b : Block (Fin n) K) (ν : K →+* ℝ)
    (X : Finset (Fin n → ℝ)) (hr : ∀ x ∈ X, (b.mapCoeff ν).ValidAt (eval x))
    (I : Finset ι) (H : ι → Finset (MvPolynomial (Fin n) K)) :
    (X.image (b.fullMask ν I H)).card ≤ maskPrice n b.guardedComplexity := by
  let c := b.mapCoeff ν
  have hc : c.guardedComplexity ≤ b.guardedComplexity := guardedComplexity_mapCoeff_le b ν
  exact card_clopen_masks B c.eqn c.minor
    (fun i => (Finset.le_sup (s := univ) (f := fun j => (c.eqn j).totalDegree) (mem_univ i)).trans
      ((le_max_right ..).trans ((le_max_left ..).trans hc))) ((le_max_right ..).trans hc) X hr I
        (fun i => {x | b.ZeroGerm (H i) ν x}) (fun i _ => b.isClopen_zeroGerm ..)

/-- .                                                                                          
                                                                                       -/
theorem rectangle_of_fullMask {b : Block (Fin n) K} {ν : K →+* ℝ} {I t : Finset ι}
    {H : ι → Finset (MvPolynomial (Fin n) K)} {x : Fin n → ℝ}
    (hx : (b.mapCoeff ν).ValidAt (eval x)) (hm : b.fullMask ν I H x = t) {i} (hi : i ∈ t) :
    VanishAt (H i) ν x := by
  rw [←hm] at hi
  exact (mem_filter.mp hi).2.self_of_nhdsWithin hx.1

/-- .                                                                                       
                                                                                         -/
theorem bill_full_masks [IsNoetherianRing K] (B : TubeAmbient n) (b : Block (Fin n) K) (ν : K →+* ℝ)
    (X : Finset (Fin n → ℝ)) (hr : ∀ x ∈ X, (b.mapCoeff ν).ValidAt (eval x))
    (I : Finset ι) (H : ι → Finset (MvPolynomial (Fin n) K))
    (E : Finset ((Fin n → ℝ) × ι)) (hE : E ⊆ X ×ˢ I) (L : ℕ)
    (bill : ∀ A ⊆ X, ∀ C ⊆ I, (∀ x ∈ A, ∀ i ∈ C, VanishAt (H i) ν x) →
      (E ∩ (A ×ˢ C)).card ≤ L) :
    (E.filter fun z => b.ZeroGerm (H z.2) ν z.1).card ≤ maskPrice n b.guardedComplexity * L := by
  let m := b.fullMask ν I H
  let T := X.image m
  let A (t : Finset ι) := X.filter (fun x => m x = t)
  let F (t : Finset ι) := E ∩ (A t ×ˢ t)
  have hT (t) (ht : t ∈ T) : t ⊆ I := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact filter_subset ..
  have hB t (ht : t ∈ T) : (F t).card ≤ L :=
    bill _ (filter_subset ..) _ (hT _ ht) (fun x hx _ hi => rectangle_of_fullMask
      (hr x (mem_filter.mp hx).1) (mem_filter.mp hx).2 hi)
  apply (card_le_card (t := T.biUnion F) ?_).trans
  · calc
      _ ≤ ∑ t ∈ T, (F t).card := card_biUnion_le
      _ ≤ ∑ _ ∈ T, L := sum_le_sum hB
      _ = T.card * L := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_fullMasks B b ν X hr I H)
  · intro z h
    obtain ⟨hz,hz'⟩ := mem_filter.mp h
    obtain ⟨hx,hi⟩ := mem_product.mp (hE hz)
    refine mem_biUnion.mpr ⟨m z.1,mem_image_of_mem _ hx,mem_inter.mpr ⟨hz,mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hi,hz'⟩⟩⟩⟩

end Erdos1083.Strat.Block
end
