import Mathlib

/-! Count the cumulative losses against the two *ends* of a run of tangent splits.
The error term is not multiplied by the number of levels. -/
namespace Erdos104.RunExits
open Finset
noncomputable section
variable {E A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

def PairCap (M : Finset E) (a : E → A) (b : E → B) (k : ℕ) : Prop :=
  ∀ i j, (M.filter (fun e => a e=i ∧ b e=j)).card ≤ k

/-- Exact exit class charged geometrically: erased marks of which at least two labels
have survived all the way to the run endpoint. -/
def exceptional [DecidableEq E] (M F : Finset E) (a : E → A) (b : E → B) (c : E → C) : Finset E :=
  (M \ F).filter (fun e => (a e ∈ F.image a ∧ b e ∈ F.image b) ∨
    (b e ∈ F.image b ∧ c e ∈ F.image c) ∨ (c e ∈ F.image c ∧ a e ∈ F.image a))

private def both (M F : Finset E) (a : E → A) (b : E → B) :=
  M.filter (fun e => a e ∉ F.image a ∧ b e ∉ F.image b)

theorem both_bound {M F : Finset E} {a : E → A} {b : E → B} {k : ℕ}
    (hf : F ⊆ M) (h : PairCap M a b k) :
    (both M F a b).card ≤ k*((M.image a).card-(F.image a).card)*((M.image b).card-(F.image b).card) := by
  classical
  let u := M.image a \ F.image a
  let v := M.image b \ F.image b
  let L := both M F a b
  let f (e : E) := (a e,b e)
  have hs (e) (he : e ∈ L) : f e ∈ u ×ˢ v := by
    obtain ⟨hem,ha,hb⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem a hem,ha⟩,mem_sdiff.mpr ⟨mem_image_of_mem b hem,hb⟩⟩
  have H (ij : A × B) : (L.filter fun e => f e = ij).card ≤ k := by
    refine (card_le_card ?_).trans (h ij.1 ij.2); intro e he
    obtain ⟨hl,hf⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp hl).1,congrArg Prod.fst hf,congrArg Prod.snd hf⟩
  calc L.card = _ := card_eq_sum_card_fiberwise hs
       _ ≤ ∑ _ij ∈ u ×ˢ v, k := sum_le_sum (fun ij _ => H ij)
       _ = _ := by simp [u,v,card_sdiff_of_subset (image_subset_image hf),Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

theorem total_loss [DecidableEq E] (M F : Finset E) (a : E → A) (b : E → B) (c : E → C) (k : ℕ)
    (hf : F ⊆ M) (hab : PairCap M a b k) (hbc : PairCap M b c k) (hca : PairCap M c a k) :
    let da := (M.image a).card-(F.image a).card
    let db := (M.image b).card-(F.image b).card
    let dc := (M.image c).card-(F.image c).card
    M.card-F.card ≤ (exceptional M F a b c).card + k*(da*db+db*dc+dc*da) := by
  classical
  dsimp
  have hs : M \ F ⊆ exceptional M F a b c ∪ both M F a b ∪ both M F b c ∪ both M F c a := by
    intro e he
    have hem := (mem_sdiff.mp he).1
    simp only [mem_union,both,exceptional,mem_filter,hem,he,true_and]; tauto
  have h1 := both_bound hf hab; have h2 := both_bound hf hbc; have h3 := both_bound hf hca
  have h4 := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
  rw [card_sdiff_of_subset hf] at h4
  rw [Nat.mul_add,Nat.mul_add]; simp only [← Nat.mul_assoc]; omega

end
end Erdos104.RunExits
