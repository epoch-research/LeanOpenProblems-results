import Submission.Proof.Work.NegRoute13

/-! # Short lists and occurrence bounds transferred back to the original blue names -/

namespace Erdos1083.NegRoute13
open Finset
noncomputable section
variable {α β P W : Type*}

open Classical in

def decode (Y : Finset β) (p : β → P) (l : Finset (Y.image p)) : Finset β :=
  Y.filter fun y ↦ p y ∈ l.map (Function.Embedding.subtype _)

open Classical in
theorem decode_card (Y : Finset β) (p : β → P) (hinj : Set.InjOn p Y) (l : Finset (Y.image p)) :
    (decode Y p l).card ≤ l.card := by
  classical
  calc
    _ = ((decode Y p l).image p).card := (card_image_of_injOn (by
      intro i hi j hj h
      exact hinj (mem_filter.mp hi).1 (mem_filter.mp hj).1 h)).symm
    _ ≤ (l.map (Function.Embedding.subtype _)).card := card_le_card (by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hu).2)
    _ = _ := card_map _

open Classical in

def hitSite (T : Finset P) (f : P → W → ℝ) (r : W) := ∃ t ∈ T, f t r = 0

def nonposSite (T : Finset P) (f : P → W → ℝ) (g : W → ℝ) (r : W) : Prop :=
  ∀ w, (∀ t ∈ T, 0 ≤ f t w * f t r) → g w ≤ 0

open Classical in
def classSite (T V : Finset P) (F : Finset (Finset V)) (f : P → W → ℝ) (g : W → ℝ) (r : W) : Prop :=
  hitSite T f r ∨ nonposSite T f g r ∨ ∃ l ∈ F, ∀ y : V, f y.val r = 0 → y ∈ l

open Classical in


theorem decode_select (X : Finset α) (Y : Finset β) (S : Finset (α × β))
    (hE : S ⊆ X ×ˢ Y) (q : α → W) (p : β → P) (test : P → W → ℝ) (g : W → ℝ)
    (N : α → β → Prop) (hflag : ∀ x ∈ X, ∀ y ∈ Y, N x y → test (p y) (q x) = 0)
    (L S₀ : ℕ) (T : Finset P) (F : Finset (Finset (Y.image p)))
    (hcount : L*(univ.filter fun i : S ↦ ¬ classSite T (Y.image p) F test g (q i.val.1)).card ≤
      Fintype.card S + S₀) :
    Nonempty (Pack X Y S (fun t : T ↦ test t) g q N (fun i : F ↦ decode Y p i.val) L S₀) := by
  classical
  let cls := classified (fun t : T ↦ test t) g q N Y (fun i : F ↦ decode Y p i.val)
  have imply (x : α) (hx : x ∈ X) (h : classSite T (Y.image p) F test g (q x)) : cls x := by
    rcases h with ⟨t,ht,he⟩|hn|⟨l,hl,hw⟩
    · exact Or.inl ⟨⟨t,ht⟩,he⟩
    · exact Or.inr (Or.inl fun w htest ↦ hn w (fun t ht ↦ htest ⟨t,ht⟩))
    · refine Or.inr (Or.inr ⟨⟨l,hl⟩,fun y hy hN ↦ mem_filter.mpr ⟨hy,?_⟩⟩)
      let v : Y.image p := ⟨p y,mem_image.mpr ⟨y,hy,rfl⟩⟩
      exact mem_map.mpr ⟨v,hw v (hflag x hx y hy hN),rfl⟩
  apply select _ _ _ hE
  change L * (S.filter fun z ↦ ¬cls z.1).card ≤ _
  rw [← Fintype.card_coe] at *
  rw [Fintype.card_coe S] at hcount
  apply le_trans _ hcount
  apply Nat.mul_le_mul_left
  apply Fintype.card_le_of_injective (fun z ↦ ⟨⟨z.val,(mem_filter.mp z.property).1⟩,
      mem_filter.mpr ⟨mem_univ _,fun hc ↦ (mem_filter.mp z.property).2 (imply _
        (mem_product.mp (hE (mem_filter.mp z.property).1)).1 hc)⟩⟩)
  intro i j h
  exact Subtype.ext (congrArg (fun x ↦ x.val.val) h)

end
end Erdos1083.NegRoute13
