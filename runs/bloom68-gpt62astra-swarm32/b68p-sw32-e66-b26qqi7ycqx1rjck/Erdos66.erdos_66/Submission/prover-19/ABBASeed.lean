import Submission.Translates

/-! # Simultaneously compatible labels from sparse bad-seed sets -/

namespace Erdos66.ABBA
open Finset

/-- Asymmetric dominating-label system. -/
abbrev Seed (t : ℕ) := ({S : Finset (Fin (t * t + 1)) // S.card ≤ t}) × Fin (t * t + 1)

private def beats {t : ℕ} (a b : Seed t) : Prop := b.2 ∈ a.1.val ∧ a.2 ∉ b.1.val

private theorem dominates {t : ℕ} (D : Finset (Seed t)) (hd : D.card ≤ t) :
    ∃ d : Seed t, ∀ e ∈ D, beats d e := by
  classical
  let S := D.image Prod.snd
  let U := D.biUnion (fun e => e.1.val)
  have hs : S.card ≤ t := card_image_le.trans hd
  have hu : U.card < (univ : Finset (Fin (t * t + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le ((card_biUnion_le_card_mul _ _ _ fun e _ => e.1.property).trans (Nat.mul_le_mul_right t hd))
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hu
  exact ⟨(⟨S, hs⟩, x), fun e he => ⟨mem_image_of_mem _ he,
    fun hm => hx (mem_biUnion.mpr ⟨e, he, hm⟩)⟩⟩

/-- For any two pairs which are internally identically labelled, one pair's label
is good for all four. -/
theorem choose_seed_labels {t : ℕ} {X : Type*} (D : X → Finset (Seed t))
    (hd : ∀ x, (D x).card ≤ t) :
    ∃ i : X → Seed t, ∀ a b c d : X, i a = i b → i c = i d →
      (i a ∉ D a ∧ i a ∉ D b ∧ i a ∉ D c ∧ i a ∉ D d) ∨
      (i c ∉ D c ∧ i c ∉ D d ∧ i c ∉ D a ∧ i c ∉ D b) := by
  classical
  choose i hi using fun x => dominates (D x) (hd x)
  have good (a : X) : i a ∉ D a := fun h => (hi a (i a) h).2 (hi a (i a) h).1
  refine ⟨i, fun a b c d hab hcd => ?_⟩
  by_cases h : i a ∉ D c ∧ i a ∉ D d
  · exact Or.inl ⟨good a, hab ▸ good b, h⟩
  · have h' : beats (i c) (i a) := by
      push_neg at h
      by_cases h₁ : i a ∈ D c
      · exact hi c (i a) h₁
      · exact hcd ▸ hi d (i a) (h h₁)
    exact Or.inr ⟨good c, hcd ▸ good d, fun h₁ => h'.2 (hi a (i c) h₁).1,
      fun h₂ => h'.2 (hab ▸ (hi b (i c) h₂).1)⟩

end Erdos66.ABBA
