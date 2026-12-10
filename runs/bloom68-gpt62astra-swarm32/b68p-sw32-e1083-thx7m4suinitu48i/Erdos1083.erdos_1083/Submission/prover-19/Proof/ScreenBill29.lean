import Submission.Proof.RegularScreen29

/-! .                                                                  

                                                                                            
                                                                                              
                                                           -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Erdos1083.RegularScreen29
open Strat Strat.Block Safe26 Polar24.SplitScreen

variable {n m D F : ℕ} {A B I : Type*}

/-- .                                                                                   
                                                                                        -/
theorem Shore.bill_full (X : Shore A B n D) (E : Finset I) (src : I → A) (dst : I → B)
    (reg : ∀ z ∈ E, X.p (src z) ∈ X.U) (N : ℕ)
    (rectangle : ∀ T ⊆ E, (∀ z ∈ T, ∀ w ∈ T, X.p (src z) ∈ queryZeros (X.Q (dst w)) (RingHom.id ℝ)) → T.card ≤ N) :
    (E.filter fun z => X.full (src z) (dst z)).card ≤ maskPrice n D * N := by
  let x (z : I) := X.p (src z)
  let Y := E.image dst
  let M := X.b.fullMask (RingHom.id ℝ) Y X.Q
  let S := (E.image x).image M
  have hreg (u) (hu : u ∈ E.image x) : (X.b.mapCoeff (RingHom.id ℝ)).ValidAt (eval u) := by
    obtain ⟨z,hm,rfl⟩ := mem_image.mp hu; exact (X.regular _ (reg z hm)).1
  have hS : S.card ≤ maskPrice n D := (Verified29.card_fullMasks X.b (RingHom.id ℝ) (E.image x) hreg Y X.Q).trans (by
    unfold maskPrice; gcongr; exact X.guard)
  let T (c : Finset B) := E.filter fun z => M (x z) = c ∧ dst z ∈ c
  have hk (c : Finset B) : (T c).card ≤ N := by
    refine rectangle _ (filter_subset ..) ?_
    intro z hz w hw
    obtain ⟨hm,he,_⟩ := mem_filter.mp hz
    have h := rectangle_of_fullMask (b := X.b) (ν := RingHom.id ℝ) (I := Y) (H := X.Q)
      (x := x z) (hreg _ (mem_image_of_mem x hm)) he (mem_filter.mp hw).2.2
    simpa only [VanishAt,queryZeros,Set.mem_ofPred_eq,eval_map] using h
  have hsub : (E.filter fun z => X.full (src z) (dst z)) ⊆ S.biUnion T := by
    intro z hz
    obtain ⟨he,hf⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨M (x z),mem_image_of_mem M (mem_image_of_mem x he),
      mem_filter.mpr ⟨he,rfl,mem_filter.mpr ⟨mem_image_of_mem dst he,hf⟩⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    ((S.sum_le_card_nsmul _ _ fun c _ => hk c).trans (Nat.mul_le_mul_right _ hS)))

/-- .                                                                                     
                                                                                      
                                           -/
theorem bill_paid (X : Shore A B n D) (Y : Shore B A m F) (E : Finset (A × B))
    (hs : ∀ z ∈ E, X.p z.1 ∈ X.U ∧ Y.p z.2 ∈ Y.U) (N : ℕ)
    (bx : ∀ T ⊆ E, (∀ z ∈ T, ∀ w ∈ T, X.p z.1 ∈ queryZeros (X.Q w.2) (RingHom.id ℝ)) → T.card ≤ N)
    (by' : ∀ T ⊆ E, (∀ z ∈ T, ∀ w ∈ T, Y.p z.2 ∈ queryZeros (Y.Q w.1) (RingHom.id ℝ)) → T.card ≤ N) :
    (E \ residual X Y E).card ≤ (maskPrice n D + maskPrice m F) * N := by
  let S := E.filter fun z => X.full z.1 z.2
  let T := E.filter fun z => Y.full z.2 z.1
  have hx := X.bill_full E Prod.fst Prod.snd (fun z hz => (hs z hz).1) N bx
  have hy := Y.bill_full E Prod.snd Prod.fst (fun z hz => (hs z hz).2) N by'
  have hg : E \ residual X Y E ⊆ S ∪ T := by
    intro z hz
    obtain ⟨he,hn⟩ := mem_sdiff.mp hz
    rcases em (X.full z.1 z.2) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,by
        by_contra h'
        exact hn (mem_filter.mpr ⟨he,h,h'⟩)⟩)
  rw [add_mul]
  exact (card_le_card hg).trans ((card_union_le S T).trans (Nat.add_le_add hx hy))

end Erdos1083.RegularScreen29
end
