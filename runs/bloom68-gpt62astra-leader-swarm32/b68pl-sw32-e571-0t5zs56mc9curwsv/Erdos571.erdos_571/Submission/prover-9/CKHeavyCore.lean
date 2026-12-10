import FormalConjecturesUtil

/-!
# High minimum degree across two sets

A bipartite relation of density greater than `m * (|X| + |Y|)` has nonempty subsets on which
both minimum degrees exceed `m`.  We use this to find a finite high-minimum-degree core
between the set of rich endpoints and the ball of the auxiliary anchor.
-/

namespace Erdos571.CK

open Finset Function
open scoped Classical

private noncomputable def relInc {α β : Type*} (r : α → β → Prop) (X : Finset α) (Y : Finset β) : ℕ :=
  ∑ x ∈ X, (Y.filter (r x)).card

private lemma relInc_swap {α β : Type*} (r : α → β → Prop) (X : Finset α) (Y : Finset β) :
    relInc r X Y = relInc (swap r) Y X := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

private lemma peel_lt {α β : Type*} (r : α → β → Prop) (X : Finset α) (Y : Finset β)
    (x : α) (hx : x ∈ X) (m : ℕ) (hd : (Y.filter (r x)).card ≤ m)
    (h : m * (X.card + Y.card) < relInc r X Y) :
    m * ((X.erase x).card + Y.card) < relInc r (X.erase x) Y := by
  have he := card_erase_add_one hx
  have hs := X.add_sum_erase (fun a => (Y.filter (r a)).card) hx
  rw [← he] at h
  unfold relInc at *
  rw [← hs] at h
  nlinarith

private lemma peelCore {α β : Type*} (r : α → β → Prop) (m : ℕ) (X : Finset α) (Y : Finset β)
    (h : m * (X.card + Y.card) < relInc r X Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ x ∈ X', m < (Y'.filter (r x)).card) ∧
      (∀ y ∈ Y', m < (X'.filter (fun x => r x y)).card) := by
  classical
  by_cases hX : ∀ x ∈ X, m < (Y.filter (r x)).card
  · by_cases hY : ∀ y ∈ Y, m < (X.filter (fun x => r x y)).card
    · refine ⟨X, Subset.rfl, Y, Subset.rfl, ?_, ?_, hX, hY⟩
      · by_contra! he
        simp [he, relInc] at h
      · by_contra! he
        simp [he, relInc] at h
    · push Not at hY
      obtain ⟨y,hy,hd⟩ := hY
      rw [relInc_swap, Nat.add_comm X.card] at h
      have h' := peel_lt (swap r) Y X y hy m hd h
      rw [relInc_swap, Nat.add_comm (Y.erase y).card] at h'
      obtain ⟨X',hX',Y',hY',rest⟩ := peelCore r m X (Y.erase y) h'
      exact ⟨X',hX',Y',Subset.trans hY' (erase_subset _ _),rest⟩
  · push Not at hX
    obtain ⟨x,hx,hd⟩ := hX
    obtain ⟨X',hX',Y',hY',rest⟩ := peelCore r m (X.erase x) Y (peel_lt r X Y x hx m hd h)
    exact ⟨X',Subset.trans hX' (erase_subset _ _),Y',hY',rest⟩
termination_by X.card + Y.card
decreasing_by
  all_goals first | have hz := card_erase_add_one hy; omega | have hz := card_erase_add_one hx; omega

private lemma card_le_filter_sdiff_add {α : Type*} (A F : Finset α) (p : α → Prop) :
    (A.filter p).card ≤ ((A \ F).filter p).card + F.card := by
  classical
  have he : (A.filter p) \ F = (A \ F).filter p := by ext; simp [and_assoc, and_comm]
  have h := card_sdiff_add_card_inter (A.filter p) F
  rw [he] at h
  have h' := card_le_card (inter_subset_right : (A.filter p ∩ F) ⊆ F)
  omega

/-- Given that every vertex of `Y` has sufficiently many neighbors in the comparable-size set `W`,
obtain nonempty subsets having all mutual degrees at least `D`, disjoint from `F`.
The parts do not need to be disjoint to apply the lemma. -/
theorem exists_minimum_core {V : Type*} (G : SimpleGraph V) (Y W F : Finset V) (D B : ℕ)
    (hY : Y.Nonempty) (hW : W.card ≤ B * Y.card)
    (hrich : ∀ y ∈ Y, (B+1) * (D+F.card) + 1 ≤ (W.filter (G.Adj y)).card) :
    ∃ Y' ⊆ Y, ∃ W' ⊆ W, Y'.Nonempty ∧ W'.Nonempty ∧ Disjoint Y' F ∧ Disjoint W' F ∧
      (∀ y ∈ Y', D ≤ (W'.filter (G.Adj y)).card) ∧
      (∀ w ∈ W', D ≤ (Y'.filter (G.Adj w)).card) := by
  classical
  let m := D + F.card
  have eh : m * (Y.card + W.card) < relInc G.Adj Y W := by
    have e1 := Finset.sum_le_sum hrich
    simp only [sum_const, smul_eq_mul] at e1
    have e2 := Nat.mul_le_mul_left m hW
    have e3 := card_pos.mpr hY
    dsimp [m, relInc] at *
    nlinarith
  obtain ⟨S,hS,T,hT,hSn,hTn,hST,hTS⟩ := peelCore G.Adj m Y W eh
  have TS (t) (ht : t∈T) : m < (S.filter (G.Adj t)).card := by
    simpa only [G.adj_comm] using hTS t ht
  have HS (s) (hs : s∈S) : D < ((T \ F).filter (G.Adj s)).card := by
    have := card_le_filter_sdiff_add T F (G.Adj s)
    have := hST s hs
    dsimp [m] at *
    omega
  have HT (t) (ht : t∈T) : D < ((S \ F).filter (G.Adj t)).card := by
    have := card_le_filter_sdiff_add S F (G.Adj t)
    have := TS t ht
    dsimp [m] at *
    omega
  obtain ⟨s,hs⟩ := hSn
  obtain ⟨t,ht⟩ := hTn
  refine ⟨S \ F, sdiff_subset.trans hS, T \ F, sdiff_subset.trans hT, ?_, ?_,
    sdiff_disjoint, sdiff_disjoint, fun y hy => (HS y (mem_sdiff.mp hy).1).le, fun w hw => (HT w (mem_sdiff.mp hw).1).le⟩
  · exact (card_pos.mp (Nat.zero_lt_of_lt (HT t ht))).mono (filter_subset _ _)
  · exact (card_pos.mp (Nat.zero_lt_of_lt (HS s hs))).mono (filter_subset _ _)

end Erdos571.CK
