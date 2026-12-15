import Submission.D.Paint

/-!
## Selecting a common level by ranks

Order first vertices by their last large level. For each middle vertex, discard
the two fringes of this ordering among its neighbors. A first vertex incident
to many remaining edges then supplies a common rank with many neighbors on
both sides at each of many middle vertices. Ties count on both sides.
-/

noncomputable section
namespace Erdos104.D.Locate
open Finset

variable {α : Type*} [LinearOrder α] {E : System} {r : ℝ}

def side (E : System) (j : ℕ → α) (i : α) := E.filter fun e => j (fst e) ≤ i

def countSide (E : System) (j : ℕ → α) (i : α) (b : ℕ) : ℝ :=
  #((side E j i).filter fun e => mid e = b)

def fringe (E : System) (j : ℕ → α) (x : ℝ) :=
  E.filter fun e => countSide E j (j (fst e)) (mid e) < x

/-- At each middle vertex the furthest fringe edge witnesses that the whole
fringe has size less than `x` there. -/
lemma fringe_bound (E : System) (j : ℕ → α) {x : ℝ} (hx : 0 ≤ x) :
    ((fringe E j x).card : ℝ) ≤ N E * x := by
  let F := fringe E j x
  have hb (b : ℕ) : ((F.filter fun e => mid e = b).card : ℝ) ≤ x := by
    let U := F.filter fun e => mid e = b
    rcases U.eq_empty_or_nonempty with hU | hU
    · change (U.card : ℝ) ≤ x
      rw [hU, card_empty, Nat.cast_zero]
      exact hx
    obtain ⟨e, he, hmax⟩ := U.exists_max_image (fun f => j (fst f)) hU
    obtain ⟨he, heq⟩ := mem_filter.mp he
    have hlt := (mem_filter.mp he).2
    rw [heq] at hlt
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hlt.le
    intro f hf
    obtain ⟨hf', hfb⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hf').1, hmax f hf⟩, hfb⟩
  have hF : F ⊆ E := filter_subset _ _
  have hm : (F.image mid).card ≤ N E := (Clean.proj_le hF mid).trans
    (le_max_of_le_right (le_max_left _ _))
  rw [card_eq_sum_card_image mid F, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ F.image mid, x := sum_le_sum fun b _ => hb b
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hx

def revRank (j : ℕ → ℕ) (a : ℕ) : OrderDual ℕ := OrderDual.toDual (j a)

lemma central (hs : Slim E) (hr : 0 < r) (hl : Large (5*r) E) (hn : 0 < N E)
    (j : ℕ → ℕ) :
    ∃ a, ∃ B : Finset ℕ, 2 * (r * N E) < B.card ∧ ∀ b ∈ B,
      r * N E ≤ countSide E j (j a) b ∧
      r * N E ≤ countSide E (revRank j) (revRank j a) b := by
  let x := r * N E
  let L := fringe E j x
  let H := fringe E (revRank j) x
  let G := E \ (L ∪ H)
  have hx : 0 ≤ x := by unfold x; positivity
  have hG : (N E : ℝ) * (2*x) < G.card := by
    have hL : (L.card : ℝ) ≤ N E * x := fringe_bound _ _ hx
    have hH : (H.card : ℝ) ≤ N E * x := fringe_bound _ _ hx
    have hsub : L ∪ H ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
    have hc : (G.card : ℝ) + (L ∪ H).card = E.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    have hu : ((L ∪ H).card : ℝ) ≤ (L.card : ℝ) + H.card := by
      exact_mod_cast card_union_le L H
    have hpos : 0 < r * (N E : ℝ)^2 := by positivity
    unfold Large at hl
    dsimp only [x] at hL hH ⊢
    linarith only [hl, hL, hH, hc, hu, hpos]
  have hge : G ⊆ E := sdiff_subset
  have hsum : (∑ _ ∈ G.image fst, 2*x) <
      ∑ a ∈ G.image fst, ((G.filter fun e => fst e = a).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← card_eq_sum_card_image]
    have ha : (G.image fst).card ≤ N E := (Clean.proj_le hge fst).trans (le_max_left _ _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)) hG
  obtain ⟨a, _, ha⟩ := exists_lt_of_sum_lt hsum
  let U := G.filter fun e => fst e = a
  have hi : Set.InjOn mid ↑U := by
    intro e he f hf heq
    obtain ⟨he, he'⟩ := mem_filter.mp he
    obtain ⟨hf, hf'⟩ := mem_filter.mp hf
    exact hs.1 (hge he) (hge hf) (Prod.ext (he'.trans hf'.symm) heq)
  refine ⟨a, U.image mid, ?_, ?_⟩
  · rw [card_image_iff.mpr hi]
    exact ha
  · intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.mp hb
    obtain ⟨he, heq⟩ := mem_filter.mp he
    obtain ⟨he, hout⟩ := mem_sdiff.mp he
    rw [← heq]
    exact ⟨le_of_not_gt (fun h => hout (mem_union.mpr (.inl (mem_filter.mpr ⟨he, h⟩)))),
      le_of_not_gt (fun h => hout (mem_union.mpr (.inr (mem_filter.mpr ⟨he, h⟩))))⟩

lemma side_edges {B : Finset ℕ} {j : ℕ → α} {i : α} (hr : 0 < r)
    (hb : r * N E ≤ B.card) (h : ∀ b ∈ B, r * N E ≤ countSide E j i b) :
    ∃ S ⊆ E, r^2 * (N E : ℝ)^2 ≤ S.card ∧ ∀ e ∈ S, j (fst e) ≤ i ∧ mid e ∈ B := by
  let S := (side E j i).filter fun e => mid e ∈ B
  refine ⟨S, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  · calc
      _ = (r * N E) * (r * N E) := by ring
      _ ≤ (B.card : ℝ) * (r * N E) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = ∑ _ ∈ B, r * N E := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ B, countSide E j i b := sum_le_sum h
      _ = _ := by unfold countSide S; rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  · intro e he
    obtain ⟨he, hb⟩ := mem_filter.mp he
    exact ⟨(mem_filter.mp he).2, hb⟩

/-- Classify middle vertices at the selected rank by an arbitrary predicate.
The more numerous half gives many edges on the corresponding side. -/
lemma rank_split (hs : Slim E) (hr : 0 < r) (hl : Large (5*r) E) (hn : 0 < N E)
    (j : ℕ → ℕ) (P : ℕ → ℕ → Prop) :
    ∃ a, ∃ S ⊆ E, r^2 * (N E : ℝ)^2 ≤ S.card ∧
      ((∀ e ∈ S, j a ≤ j (fst e) ∧ P (j a) (mid e)) ∨
       (∀ e ∈ S, j (fst e) ≤ j a ∧ ¬P (j a) (mid e))) := by
  classical
  obtain ⟨a, B, hb, hB⟩ := central hs hr hl hn j
  by_cases h₁ : r * N E ≤ ((B.filter (P (j a))).card : ℝ)
  · obtain ⟨S, hS, hm, h⟩ := side_edges (j := revRank j) (i := revRank j a) hr h₁
      (fun b hb => (hB b (mem_filter.mp hb).1).2)
    exact ⟨a, S, hS, hm, .inl fun e he => ⟨(h e he).1, (mem_filter.mp (h e he).2).2⟩⟩
  · have h₂ : r * N E ≤ ((B.filter fun b => ¬P (j a) b).card : ℝ) := by
      have hc : ((B.filter (P (j a))).card : ℝ) + (B.filter fun b => ¬P (j a) b).card =
          B.card := by exact_mod_cast card_filter_add_card_filter_not (s := B) (P (j a))
      linarith only [hb, h₁, hc]
    obtain ⟨S, hS, hm, h⟩ := side_edges (j := j) (i := j a) hr h₂
      (fun b hb => (hB b (mem_filter.mp hb).1).1)
    exact ⟨a, S, hS, hm, .inr fun e he => ⟨(h e he).1, (mem_filter.mp (h e he).2).2⟩⟩

end Erdos104.D.Locate
