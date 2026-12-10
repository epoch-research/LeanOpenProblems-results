import Mathlib

/-! Finite counting utilities. These are cardinality arguments, not forcing assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
namespace WeakSector

@[instance_reducible] noncomputable def graphDecidable {V : Type*} (G : SimpleGraph V) : DecidableRel G.Adj :=
  fun a b => Classical.propDecidable (G.Adj a b)

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma card_sdiff_lower (s t : Finset α) : s.card - t.card ≤ (s \ t).card := by
  rw [card_sdiff]
  exact Nat.sub_le_sub_left (card_le_card inter_subset_left) _

lemma card_filter_le_of_fiber (s : Finset α) (f : α → β) (C : ℕ)
    (h : ∀ b, (s.filter fun a => f a = b).card ≤ C) :
    s.card ≤ (s.image f).card * C := by
  calc
    s.card = ∑ b ∈ s.image f, (s.filter fun a => f a = b).card := by
      exact card_eq_sum_card_image f s
    _ ≤ ∑ _b ∈ s.image f, C := sum_le_sum (fun b _ => h b)
    _ = _ := by simp

lemma exists_large_fiber (s : Finset α) (t : Finset β) (F : α → Finset β)
    (hF : ∀ a ∈ s, F a ⊆ t) (k : ℕ)
    (h : t.card * k < ∑ a ∈ s, (F a).card) :
    ∃ b ∈ t, k < (s.filter fun a => b ∈ F a).card := by
  have he : (∑ a ∈ s, (F a).card) =
      ∑ b ∈ t, (s.filter fun a => b ∈ F a).card := by
    have hh := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := s) (t := t) (fun a b => b ∈ F a)
    simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter] at hh
    rw [← hh]
    apply sum_congr rfl
    intro a ha
    rw [inter_eq_right.mpr (hF a ha)]
  by_contra! hn
  have hb := sum_le_sum (s := t) (fun b hb => hn b hb)
  simp only [sum_const, smul_eq_mul] at hb
  omega

/-- One global finite union bound; no disjointness of the sets is required. -/
lemma card_hit_le (S W : Finset α) (L : α → α → Finset α) (C : ℕ)
    (hcap : ∀ u, (S.filter fun v => ∃ a ∈ S, u ∈ L a v).card ≤ C) :
    (S.filter fun v => ∃ u ∈ W, ∃ a ∈ S, u ∈ L a v).card ≤ W.card * C := by
  have he : (S.filter fun v => ∃ u ∈ W, ∃ a ∈ S, u ∈ L a v) =
      W.biUnion (fun u => S.filter fun v => ∃ a ∈ S, u ∈ L a v) := by
    ext v
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [he]
  exact card_biUnion_le.trans ((sum_le_sum (fun u _ => hcap u)).trans_eq (by simp))

end WeakSector
