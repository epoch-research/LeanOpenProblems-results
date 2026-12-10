import Submission.UpperRuns
import Submission.LowerGeometry

/-!
# Secant weights in the plane

Strict interpolation of secant slopes certifies homogeneous determinant signs on every
increasing triple. The asymmetric cups–caps theorem returns an exact-size finset, in
the same `Cup` / `Cap` language as the lower construction.
-/

open EuclideanGeometry Erdos107.Lower

namespace Erdos107.Upper

variable {α : Type*}

/-- Secant slope for any two real-valued coordinates on the labels. We only compare
slopes of pairs with distinct `x` coordinates. -/
noncomputable def secant (x y : α → ℝ) (i j : α) : ℝ := (y j - y i) / (x j - x i)

lemma secant_interpolates (x y : α → ℝ) : Interpolates x (secant x y) := by
  intro a b c hab hbc h
  have d₁ := sub_pos.mpr hab
  have d₂ := sub_pos.mpr hbc
  have d₃ := sub_pos.mpr (hab.trans hbc)
  unfold secant at h ⊢
  rw [div_lt_div_iff₀ d₁ d₂] at h
  rw [div_lt_div_iff₀ d₁ d₃, div_lt_div_iff₀ d₃ d₂]
  constructor <;> linarith only [h]

lemma secant_neg_neg (x y : α → ℝ) : secant (-x) (-y) = Function.swap (secant x y) := by
  funext a b
  simp [secant, Function.swap, sub_eq_add_neg, add_comm]

lemma secant_neg_height (x y : α → ℝ) (a b : α) : secant x (-y) a b = -secant x y a b := by
  simp [secant, ← neg_div, sub_eq_add_neg, add_comm]

/-- Increasing consecutive secants on every ordered triple. -/
abbrev Rising (x y : α → ℝ) (s : Finset α) :=
  Triples x s (fun i j k => secant x y i j < secant x y j k)

abbrev X (p : ℝ²) : ℝ := p 0
abbrev Y (p : ℝ²) : ℝ := p 1

lemma turn_pos_iff {a b c : ℝ²} (hab : X a < X b) (hbc : X b < X c) :
    0 < turn a b c ↔ secant X Y a b < secant X Y b c := by
  rw [secant, secant, div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  unfold turn X Y
  constructor <;> intro h <;> linarith only [h]

lemma turn_neg_iff {a b c : ℝ²} (hab : X a < X b) (hbc : X b < X c) :
    turn a b c < 0 ↔ secant X Y b c < secant X Y a b := by
  rw [secant, secant, div_lt_div_iff₀ (sub_pos.mpr hbc) (sub_pos.mpr hab)]
  unfold turn X Y
  constructor <;> intro h <;> linarith only [h]

lemma cup_iff_rising {s : Finset ℝ²} : Cup s ↔ Rising X Y s :=
  ⟨fun h _ ha _ hb _ hc ab bc => (turn_pos_iff ab bc).mp (h ha hb hc ab bc),
   fun h _ ha _ hb _ hc ab bc => (turn_pos_iff ab bc).mpr (h ha hb hc ab bc)⟩

lemma cap_iff_rising {s : Finset ℝ²} : Cap s ↔ Rising X (-Y) s := by
  constructor <;> intro h a ha b hb c hc ab bc
  · simpa only [secant_neg_height, neg_lt_neg_iff] using! (turn_neg_iff ab bc).mp (h ha hb hc ab bc)
  · apply (turn_neg_iff ab bc).mpr
    simpa only [secant_neg_height, neg_lt_neg_iff] using h ha hb hc ab bc

/-- Asymmetric cups–caps bound. Both alternatives use the signs of **every** increasing
triple, so any subset of a returned chain is again a chain. -/
theorem cups_caps (a b : ℕ) {s : Finset ℝ²} (hr : Regular s)
    (hs : (a+b).choose a < s.card) :
    (∃ t ⊆ s, t.card = a+2 ∧ Cap t) ∨ (∃ t ⊆ s, t.card = b+2 ∧ Cup t) := by
  have hne : Triples X s (fun i j k => secant X Y i j ≠ secant X Y j k) := by
    intro i hi j hj k hk ij jk
    rcases lt_or_gt_of_ne (hr.nonflat hi hj hk ij jk) with h | h
    · exact ((turn_neg_iff ij jk).mp h).ne'
    · exact ((turn_pos_iff ij jk).mp h).ne
  rcases binomial_runs X (secant X Y) a b s hr.xInj hne hs with ⟨i,j,h⟩ | ⟨i,j,h⟩
  · obtain ⟨t, hts, ht, hchain⟩ := h.realize (secant_neg_neg X Y ▸ secant_interpolates (-X) (-Y))
    refine Or.inl ⟨t, hts, ht, ?_⟩
    intro u hu v hv z hz uv vz
    exact (turn_neg_iff uv vz).mpr (hchain hz hv hu (neg_lt_neg vz) (neg_lt_neg uv))
  · obtain ⟨t, hts, ht, hchain⟩ := h.realize (secant_interpolates X Y)
    exact Or.inr ⟨t, hts, ht, cup_iff_rising.mpr hchain⟩

end Erdos107.Upper
