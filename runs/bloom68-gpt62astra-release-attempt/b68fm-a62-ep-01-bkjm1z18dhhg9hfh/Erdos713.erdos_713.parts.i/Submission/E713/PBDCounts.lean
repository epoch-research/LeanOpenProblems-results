import Submission.E713.PrismUpperDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Ordered pair incidences and the two reversal estimates in (6) and (7).
`inc G S T` counts both an ordered source in `S` and an ordered target in `T`.
No estimate on the total high-to-high square mass is used. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PBD
variable {V : Type} [Fintype V] (G : SimpleGraph V)

abbrev above (s : ℕ) := (pairs V).filter fun p ↦ s ≤ code G p
abbrev below (a : ℕ) := (pairs V).filter fun p ↦ code G p < a
abbrev layer (s a : ℕ) := (above G s).filter fun p ↦ code G p < a
abbrev mass (S : Finset (V × V)) := ∑ p ∈ S, code G p
abbrev tail (s : ℕ) := mass G (above G s)
abbrev highMass := tail G 4

/-- Split a tail at a larger cutoff, for any weights. -/
lemma split_above {s a : ℕ} (h : s ≤ a) (f : V × V → ℕ) :
    ∑ p ∈ above G s, f p = ∑ p ∈ layer G s a, f p + ∑ p ∈ above G a, f p := by
  have he : (above G s).filter (fun p ↦ ¬code G p < a) = above G a := by
    ext p; simp only [above, mem_filter, not_lt]
    exact ⟨fun hp ↦ ⟨hp.1.1,hp.2⟩, fun hp ↦ ⟨⟨hp.1,h.trans hp.2⟩,hp.2⟩⟩
  rw [← he]; exact (sum_filter_add_sum_filter_not ..).symm

def linked (p q : V × V) : Prop :=
  q.1 ∈ G.commonNeighbors p.1 p.2 ∧ q.2 ∈ G.commonNeighbors p.1 p.2

omit [Fintype V] in
lemma linked_comm (p q : V × V) : linked G p q ↔ linked G q p := by
  simp only [linked, mem_commonNeighbors]
  rw [G.adj_comm p.1 q.1, G.adj_comm p.1 q.2, G.adj_comm p.2 q.1, G.adj_comm p.2 q.2]
  tauto

def inc (S T : Finset (V × V)) : ℕ := ∑ p ∈ S, (T.filter (linked G p)).card

omit [Fintype V] in
lemma inc_flip (S T : Finset (V × V)) : inc G S T = inc G T S := by
  simp only [inc, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun q _ ↦ sum_congr rfl fun p _ ↦ by rw [linked_comm G p q]

lemma nbr_eq (p : V × V) : (pairs V).filter (linked G p) =
    (G.commonNeighbors p.1 p.2).toFinset.offDiag := by
  ext q; simp only [mem_filter, linked, mem_offDiag, mem_univ, Set.mem_toFinset, true_and]; tauto

lemma full_degree (p : V × V) : ((pairs V).filter (linked G p)).card = code G p * (code G p - 1) := by
  rw [nbr_eq, offDiag_card, ← Nat.mul_sub_one, Set.toFinset_card, code, Nat.card_eq_fintype_card]

lemma inc_split (S : Finset (V × V)) (a : ℕ) :
    inc G (pairs V) S = inc G (below G a) S + inc G (above G a) S := by
  simpa only [inc, below, above, not_lt] using (sum_filter_add_sum_filter_not (pairs V)
    (fun q ↦ code G q < a) (fun q ↦ (S.filter (linked G q)).card)).symm

lemma inc_le_low (S T : Finset (V × V)) {a : ℕ} (hT : T ⊆ pairs V)
    (ha : ∀ p ∈ T, code G p ≤ a) : inc G S T ≤ ∑ q ∈ S, low G q a := by
  apply sum_le_sum; intro q _; apply card_le_card
  intro p hp; obtain ⟨hp, hl⟩ := mem_filter.mp hp
  apply mem_filter.mpr; rw [← nbr_eq]; exact ⟨mem_filter.mpr ⟨hT hp,hl⟩, ha p hp⟩

lemma high_low (a : ℕ) : (∑ q ∈ above G 4, low G q a) ≤ highMass G + flux G a := by
  rw [flux, ← sum_filter, highMass, tail, mass, ← sum_add_distrib]
  exact sum_le_sum fun q _ ↦ by omega

private lemma below_three (T : Finset (V × V)) (hT : T ⊆ pairs V) :
    inc G (below G 4) T ≤ 6 * (Nat.card V)^2 := by
  calc
    _ ≤ ∑ _p ∈ below G 4, 6 := by
      apply sum_le_sum; intro p hp
      have h := card_le_card (filter_subset_filter (linked G p) hT)
      rw [full_degree] at h
      have hd := (mem_filter.mp hp).2
      exact h.trans ((Nat.mul_le_mul (by omega : code G p ≤ 3) (by omega : code G p - 1 ≤ 2)))
    _ = (below G 4).card * 6 := by simp
    _ ≤ (Nat.card V)^2 * 6 := by
      apply Nat.mul_le_mul_right
      have h := (card_le_card (filter_subset (fun p ↦ code G p < 4) (pairs V))).trans (card_le_univ _)
      simpa only [Fintype.card_prod, Nat.card_eq_fintype_card, sq, below] using h
    _ = _ := Nat.mul_comm ..

private lemma mul_pred_add (d : ℕ) : d * (d - 1) + d = d * d := by
  cases d with
  | zero => rfl
  | succ k => simp only [Nat.succ_sub_one]; ring

/-- Reversal on a band: low reverse indices cost at most six each. Adding
one first mass before reversal pays for the `-1` in the ordered degree. -/
theorem band_estimate {s : ℕ} (hs : 4 ≤ s) :
    s * mass G (layer G s (2*s)) ≤ 6*(Nat.card V)^2 + 2*highMass G + flux G (2*s) := by
  let S := layer G s (2*s)
  have hSH : S ⊆ above G 4 := fun _ hp ↦ by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨h₁,hs.trans h₂⟩
  have hS : S ⊆ pairs V := hSH.trans (filter_subset ..)
  have hfirst : s * mass G S ≤ inc G S (pairs V) + mass G S := by
    simp only [mass, inc, full_degree, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro p hp; rw [mul_pred_add]
    exact Nat.mul_le_mul_right _ (mem_filter.mp (mem_filter.mp hp).1).2
  have hsquare : inc G S (pairs V) ≤ 6*(Nat.card V)^2 + (highMass G + flux G (2*s)) := by
    rw [inc_flip, inc_split G S 4]
    exact add_le_add (below_three G S hS) ((inc_le_low G _ S hS
      (fun _ hp ↦ (mem_filter.mp hp).2.le)).trans (high_low G _))
  have hmass : mass G S ≤ highMass G := sum_le_sum_of_subset hSH
  change s * mass G S ≤ _; omega

/-- In the middle, keep neighbors below `a` at their source and reverse the
remaining incidences. The charged sources are `[4,a)` and `[a,∞)`, disjoint. -/
theorem middle_estimate {a : ℕ} (ha : 4 ≤ a) :
    3 * mass G (layer G 4 a) ≤ highMass G + flux G a := by
  let I := layer G 4 a
  have hfirst : 3 * mass G I ≤ inc G I (pairs V) := by
    simp only [mass, inc, full_degree, mul_sum]
    apply sum_le_sum; intro p hp
    have hd := (mem_filter.mp (mem_filter.mp hp).1).2
    rw [mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega)
  apply hfirst.trans; apply le_trans _ (high_low G a)
  rw [inc_flip, inc_split G I a, inc_flip G (below G a) I, split_above G ha]
  exact add_le_add (inc_le_low G _ _ (filter_subset ..) (fun _ hp ↦ (mem_filter.mp hp).2.le))
    (inc_le_low G _ I ((filter_subset ..).trans (filter_subset ..)) (fun _ hp ↦ (mem_filter.mp hp).2.le))

end Erdos713Partial.Prism.PBD
