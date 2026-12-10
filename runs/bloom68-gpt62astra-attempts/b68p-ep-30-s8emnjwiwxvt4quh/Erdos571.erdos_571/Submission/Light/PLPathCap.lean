import Submission.Light.PLProjection

/-! # Bounded packing and shorter caps imply a path fibre cap -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {X V : Type*}

def window (p : X→ℕ→V) (a j : ℕ) (x : X) (i : Fin (j+1)) := p x (a+i)

/-- `H` is the union of the interiors in a maximal set-aside packing of
this fibre. `short` is available after removing all previously failed subpaths.
No product-of-caps factor occurs in the allowed *mass* of exceptions. -/
theorem split_path_cap (S : Finset X) (p : X→ℕ→V) (j : ℕ) (H : Finset V) (C : ℕ)
    (faithful : ∀ x∈S, ∀ y∈S, (∀ i≤j, p x i=p y i) → x=y)
    (hit : ∀ x∈S, ∃ i∈Ico 1 j, p x i∈H)
    (short : ∀ i∈Ico 1 j, ∀ v∈H, let F := slice S (fun x => p x i) v
      (F.image (window p 0 i)).card ≤ C ∧ (F.image (window p i (j-i))).card ≤ C) :
    S.card ≤ j*H.card*C^2 := by
  let I := Ico 1 j ×ˢ H
  let F (s : ℕ×V) := slice S (fun x => p x s.1) s.2
  have hf (s : ℕ×V) (hs : s∈I) : (F s).card ≤ C^2 := by
    obtain ⟨hi,hv⟩ := mem_product.mp hs
    let l := window p 0 s.1
    let r := window p s.1 (j-s.1)
    obtain ⟨hL,hR⟩ := short s.1 hi s.2 hv
    rw [pow_two]; apply le_trans _ (Nat.mul_le_mul hL hR); rw [← card_product]
    apply card_le_card_of_injOn (fun x => (l x,r x))
    · intro x hx; exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    · intro x hx y hy eq; apply faithful _ (mem_slice.mp hx).1 _ (mem_slice.mp hy).1
      intro i hij; by_cases h : i ≤ s.1
      · simpa [l,window] using congrFun (congrArg Prod.fst eq) (⟨i,by omega⟩ : Fin (s.1+1))
      · have hh := congrFun (congrArg Prod.snd eq) (⟨i-s.1,by omega⟩ : Fin (j-s.1+1))
        simpa only [r,window,Nat.add_sub_of_le (by omega : s.1 ≤ i)] using hh
  have hs : S ⊆ I.biUnion F := by
    intro x hx; obtain ⟨i,hi,hh⟩ := hit _ hx
    exact mem_biUnion.mpr ⟨(i,p x i),mem_product.mpr ⟨hi,hh⟩,mem_slice.mpr ⟨hx,rfl⟩⟩
  calc S.card ≤ _ := card_le_card hs
       _ ≤ ∑ s∈I, (F s).card := card_biUnion_le
       _ ≤ I.card*C^2 := sum_le_card_nsmul _ _ _ hf
       _ ≤ _ := by apply Nat.mul_le_mul_right; dsimp [I]; rw [card_product,Nat.card_Ico]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)

end
end PP.PL
