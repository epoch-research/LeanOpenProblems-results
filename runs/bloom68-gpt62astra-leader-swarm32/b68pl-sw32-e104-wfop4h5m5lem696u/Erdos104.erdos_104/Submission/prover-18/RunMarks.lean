import Submission.RunBalance

/-! Interface to *original* labels for cumulative tangent runs. Supports and pair caps
only need to live in the ambient types for this pair of endpoints; the ambient types in
the extremization may be varying. -/
namespace Erdos104.RunExits
open Finset
noncomputable section
variable {E A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

def actual (M : Finset E) (a : E → A) (b : E → B) (c : E → C) : Profile :=
  ⟨(M.image a).card,(M.image b).card,(M.image c).card,M.card⟩

theorem actual_inside {M F : Finset E} (hf : F⊆M) (a : E → A) (b : E → B) (c : E → C) :
    (actual M a b c).Inside (actual F a b c) :=
  ⟨card_le_card (image_subset_image hf),card_le_card (image_subset_image hf),card_le_card (image_subset_image hf),card_le_card hf⟩

theorem pair_mass {M : Finset E} {a : E → A} {b : E → B} {d : ℕ} (h : PairCap M a b d) :
    M.card ≤ d*(M.image a).card*(M.image b).card := by
  classical
  let f := fun e => (a e,b e)
  have H (p:A×B) : (M.filter (fun e=>f e=p)).card≤d := by
    refine (card_le_card ?_).trans (h p.1 p.2); intro e he
    obtain ⟨he,he'⟩ := mem_filter.mp he; exact mem_filter.mpr ⟨he,congrArg Prod.fst he',congrArg Prod.snd he'⟩
  calc M.card = _ := card_eq_sum_card_fiberwise (f:=f) (t:=M.image a ×ˢ M.image b)
                      (fun e he => mem_product.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩)
       _ ≤ ∑ _p∈M.image a ×ˢ M.image b, d := sum_le_sum (fun p _ => H p)
       _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem actual_caps {M : Finset E} {a : E → A} {b : E → B} {c : E → C} {d : ℕ}
    (hab : PairCap M a b d) (hbc : PairCap M b c d) (hca : PairCap M c a d) : (actual M a b c).Caps d :=
  ⟨pair_mass hab,pair_mass hbc,pair_mass hca⟩

/-- Call pointwise in `Diagram.Cumulative` after returning to the original root's marks.
This does not assume every retained role-pair determines the entire child. -/
theorem actual_loss [DecidableEq E] {M F : Finset E} {a : E → A} {b : E → B} {c : E → C} {d : ℕ}
    (hf : F⊆M) (hab : PairCap M a b d) (hbc : PairCap M b c d) (hca : PairCap M c a d) {w : ℝ}
    (hex : ((exceptional M F a b c).card:ℝ)≤w) :
    ((actual M a b c).m:ℝ)-(actual F a b c).m ≤ d*(actual M a b c).pairLoss (actual F a b c)+w := by
  have H := total_loss M F a b c d hf hab hbc hca
  simp only at H
  have hr := Nat.cast_le (α:=ℝ).mpr H
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (card_le_card hf),Nat.cast_sub (card_le_card (image_subset_image hf))] at hr
  dsimp [actual,Profile.pairLoss]; linarith only [hr,hex]

end
end Erdos104.RunExits
