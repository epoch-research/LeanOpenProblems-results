import Submission.WireRectCap
import Submission.WireRectSplit

/-! # Excising high-rank arms in a local rectangle

`arms_le_loArms_add_excisions` bounds the loss at the two cutoffs separately.
All degrees, ranks and edge counts are for the indicated finite rectangle;
there is no ambient size parameter or positive minimum degree assumption.
-/

namespace Erdos713.WireRect

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Unsquared form of the hereditary cap, also valid for empty subrectangles. -/
theorem IsCapped.card_e_le {P Q A B : Finset V} {C : ℝ} (hc : IsCapped G C P Q)
    (hC : 0 ≤ C) (hA : A ⊆ P) (hB : B ⊆ Q) :
    ((e G A B).card : ℝ) ≤ C * max (A.card : ℝ) B.card * Real.sqrt (min (A.card : ℝ) B.card) := by
  have hmin : 0 ≤ min (A.card : ℝ) B.card := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hmin]
  exact hc A hA B hB

variable [DecidableEq V]

private theorem highPartners_subset_shore (P Q : Finset V) (c : ℝ) (u : V) :
    highPartners G P Q c u ⊆ P := (filter_subset ..).trans (erase_subset ..)

/-- The rooted wedge sum over *any* partner set is the edge count of one rectangle. -/
theorem sum_rank_eq_card_root_rect (B Q : Finset V) (u : V) :
    ∑ x ∈ B, rank G Q u x = (e G B (nb G Q u)).card := by
  rw [card_e_sum_left]
  exact sum_congr rfl fun x _ ↦ (card_nb_root_nb G Q u x).symm

/-- Counting the rooted wedges from the other end bounds their total by `deg(u)*s`. -/
theorem sum_rank_le_degree_mul {P Q B : Finset V} (u : V) {s : ℝ} (hB : B ⊆ P)
    (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ s) :
    (∑ x ∈ B, (rank G Q u x : ℝ)) ≤ (nb G Q u).card * s := by
  rw [← Nat.cast_sum, sum_rank_eq_card_root_rect, card_e_sum_right, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ nb G Q u, s := by
      refine sum_le_sum fun y hy ↦ le_trans ?_ (hQ y (mem_filter.mp hy).1)
      exact_mod_cast card_le_card (filter_subset_filter (G.Adj y) hB)
    _ = _ := by simp

/-- Strict threshold times partner count is strictly below the wedge mass, provided
there is a partner. This is the strictness needed in the borderline square test. -/
private theorem card_mul_cap_lt_wedgeMass (P Q : Finset V) (c : ℝ) (u : V)
    (h : (highPartners G P Q c u).Nonempty) :
    ((highPartners G P Q c u).card : ℝ) * c < wedgeMass G P Q c u := by
  rw [wedgeMass, Nat.cast_sum]
  calc
    _ = ∑ _ ∈ highPartners G P Q c u, c := by simp
    _ < _ := sum_lt_sum_of_nonempty h fun _ hx ↦ (mem_filter.mp hx).2

/-- With `W = N(v) ∩ P`, there are strictly fewer Q-high partners than `#W`,
unless both sets are empty. Because a high partner has rank *strictly* above
`p`, even `C²*s = p²` suffices. Only the degree bound at `v` is needed here. -/
theorem q_highPartners_sparse {P Q : Finset V} {C s p : ℝ} (hc : IsCapped G C P Q)
    (hp : 0 ≤ p) (hgap : C^2 * s ≤ p^2) (v : V) (hv : ((nb G P v).card : ℝ) ≤ s) :
    (nb G P v = ∅ ∧ highPartners G Q P p v = ∅) ∨
      (highPartners G Q P p v).card < (nb G P v).card := by
  let W := nb G P v
  let B := highPartners G Q P p v
  change (W = ∅ ∧ B = ∅) ∨ B.card < W.card
  by_cases hWB : W.card ≤ B.card
  · rcases B.eq_empty_or_nonempty with h0 | hB
    · exact Or.inl ⟨by simpa [h0] using hWB, h0⟩
    exfalso
    have hedges : (B.card : ℝ) * p < (e G W B).card := by
      rw [card_e_swap G W B, ← sum_rank_eq_card_root_rect G B P v]
      exact card_mul_cap_lt_wedgeMass G Q P p v hB
    have hWB' : (W.card : ℝ) ≤ B.card := by exact_mod_cast hWB
    have hcap := hc W (filter_subset ..) B (highPartners_subset_shore G Q P p v)
    rw [max_eq_right hWB', min_eq_left hWB'] at hcap
    have hlt : p^2 < C^2 * W.card := by
      apply lt_of_mul_lt_mul_right (a := (B.card : ℝ)^2) _ (sq_nonneg _)
      calc
        _ = ((B.card : ℝ) * p)^2 := by ring
        _ < ((e G W B).card : ℝ)^2 := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hedges
        _ ≤ C^2 * (B.card : ℝ)^2 * W.card := hcap
        _ = _ := by ring
    exact hgap.not_gt (hlt.trans_le (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
  · exact Or.inr (lt_of_not_ge hWB)

/-- Each Q-high partner shares at most `deg(v)` neighbors with `v`. -/
theorem q_wedgeMass_le_sq {P Q : Finset V} {C s p : ℝ} (hc : IsCapped G C P Q)
    (hp : 0 ≤ p) (hgap : C^2 * s ≤ p^2) (v : V) (hv : ((nb G P v).card : ℝ) ≤ s) :
    wedgeMass G Q P p v ≤ (nb G P v).card^2 := by
  let W := nb G P v
  let B := highPartners G Q P p v
  have hcard : B.card ≤ W.card := by
    rcases q_highPartners_sparse G hc hp hgap v hv with ⟨hw,hb⟩ | hlt
    · simp only [W, B, hw, hb, le_refl]
    · exact hlt.le
  calc
    _ ≤ ∑ _ ∈ B, W.card := sum_le_sum fun _ _ ↦ card_le_card inter_subset_left
    _ = B.card * W.card := by simp
    _ ≤ W.card * W.card := Nat.mul_le_mul_right _ hcard
    _ = _ := (sq _).symm

/-- Markov bound for the distinct P-high partners of `u`. It still holds if
`s = z = 0`: a nonempty partner set would have strictly positive mass then. -/
theorem highPartners_card_le_degree_mul_div {P Q : Finset V} {s z : ℝ} (hs : 0 ≤ s)
    (hz : s ≤ z) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ s) (u : V) :
    ((highPartners G P Q z u).card : ℝ) ≤ (nb G Q u).card * s / z := by
  let B := highPartners G P Q z u
  change (B.card : ℝ) ≤ _
  rcases B.eq_empty_or_nonempty with h0 | hB
  · rw [h0, card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hs) (hs.trans hz)
  have hm : (B.card : ℝ) * z < (nb G Q u).card * s := by
    refine (card_mul_cap_lt_wedgeMass G P Q z u hB).trans_le ?_
    rw [wedgeMass, Nat.cast_sum]
    exact sum_rank_le_degree_mul G u (highPartners_subset_shore G P Q z u) hQ
  rcases (hs.trans hz).eq_or_lt with he | hzpos
  · have hs0 : s = 0 := le_antisymm (hz.trans_eq he.symm) hs
    simp [← he, hs0] at hm
  · exact (le_div_iff₀ hzpos).mpr hm.le

/-- Per P-root rather than per partner: apply the cap *once* to the entire
rectangle of high partners against the rooted neighborhood. This does not
require `#P ≤ d`; `d` can be the actual degree of `u`. -/
theorem p_wedgeMass_le_cap_sqrt {P Q : Finset V} {C d s z : ℝ} (hc : IsCapped G C P Q)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hz : s ≤ z) (hQ : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ s)
    (u : V) (hu : ((nb G Q u).card : ℝ) ≤ d) :
    (wedgeMass G P Q z u : ℝ) ≤ C * d * Real.sqrt (d*s/z) := by
  let W := nb G Q u
  let B := highPartners G P Q z u
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hu
  have hB : (B.card : ℝ) ≤ d*s/z := (highPartners_card_le_degree_mul_div G hs hz hQ u).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hs) (hs.trans hz))
  have hratio : d*s/z ≤ d := by
    rcases (hs.trans hz).eq_or_lt with he | hzpos
    · simpa [← he] using hd
    · exact (div_le_iff₀ hzpos).mpr (mul_le_mul_of_nonneg_left hz hd)
  have hmax : max (B.card : ℝ) W.card ≤ d := max_le (hB.trans hratio) hu
  have hmin : min (B.card : ℝ) W.card ≤ d*s/z := (min_le_left ..).trans hB
  calc
    _ = ((e G B W).card : ℝ) := by exact_mod_cast sum_rank_eq_card_root_rect G B Q u
    _ ≤ C * max (B.card : ℝ) W.card * Real.sqrt (min (B.card : ℝ) W.card) :=
      hc.card_e_le G hC (highPartners_subset_shore G P Q z u) (filter_subset ..)
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hmax hC) (Real.sqrt_le_sqrt hmin)
      (Real.sqrt_nonneg _) (mul_nonneg hC hd)

/-- Q-side loss, first in the actual second moment of the Q-degrees, then in
`m*s²`, where `m` is the edge count. Each high wedge extends in at most `s` ways. -/
theorem q_overArms_budget {P Q : Finset V} {C s p : ℝ} (hc : IsCapped G C P Q)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hgap : C^2 * s ≤ p^2)
    (hQ : ∀ v ∈ Q, ((nb G P v).card : ℝ) ≤ s) :
    ((overArms G Q P p).card : ℝ) ≤ (∑ v ∈ Q, ((nb G P v).card : ℝ)^2) * s ∧
      (∑ v ∈ Q, ((nb G P v).card : ℝ)^2) * s ≤ (e G P Q).card * s^2 := by
  constructor
  · refine (overArms_charge G p hQ).trans ?_
    rw [mul_comm s]
    refine mul_le_mul_of_nonneg_right (sum_le_sum fun v hv ↦ ?_) hs
    exact_mod_cast q_wedgeMass_le_sq G hc hp hgap v (hQ v hv)
  · calc
      _ ≤ (∑ v ∈ Q, ((nb G P v).card : ℝ) * s) * s := by
        refine mul_le_mul_of_nonneg_right (sum_le_sum fun v hv ↦ ?_) hs
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hQ v hv) (Nat.cast_nonneg _)
      _ = _ := by rw [← sum_mul, ← Nat.cast_sum, ← card_e_sum_right, sq, mul_assoc]

/-- P-side loss: at most `d` roots, with at most `d` extensions per high wedge. -/
theorem p_overArms_le {P Q : Finset V} {C d s z : ℝ} (hc : IsCapped G C P Q)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hz : s ≤ z) (hsize : (P.card : ℝ) ≤ d)
    (hP : ∀ u ∈ P, ((nb G Q u).card : ℝ) ≤ d) (hQ : ∀ v ∈ Q, ((nb G P v).card : ℝ) ≤ s) :
    ((overArms G P Q z).card : ℝ) ≤ C * d^3 * Real.sqrt (d*s/z) := by
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hsize
  let K := C * d * Real.sqrt (d*s/z)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC hd) (Real.sqrt_nonneg _)
  calc
    _ ≤ d * ∑ u ∈ P, (wedgeMass G P Q z u : ℝ) := overArms_charge G z hP
    _ ≤ d * ∑ _ ∈ P, K := mul_le_mul_of_nonneg_left
      (sum_le_sum fun u hu ↦ p_wedgeMass_le_cap_sqrt G hc hC hs hz hQ u (hP u hu)) hd
    _ = d * (P.card * K) := by simp
    _ ≤ d * (d * K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize hK) hd
    _ = _ := by dsimp [K]; ring

/-- **Finite local excision.** With `m = #(e G P Q)`, at least
`#arms - m*s² - C*d³*sqrt(d*s/z)` arms survive both rank cutoffs. Take `s = 2*t`
for a `[t,2*t]` right-degree band. The premise on `p²` is non-strict since the
ranks discarded by `loArms` are strictly above their cutoffs. Empty shores,
isolated roots and `s = z = 0` need no separate hypotheses. -/
theorem arms_le_loArms_add_excisions {P Q : Finset V} {C d s z p : ℝ} (hc : IsCapped G C P Q)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hp : 0 ≤ p) (hz : s ≤ z) (hgap : C^2 * s ≤ p^2)
    (hsize : (P.card : ℝ) ≤ d) (hP : ∀ u ∈ P, ((nb G Q u).card : ℝ) ≤ d)
    (hQ : ∀ v ∈ Q, ((nb G P v).card : ℝ) ≤ s) :
    ((arms G P Q).card : ℝ) ≤ (loArms G P Q z p).card + (e G P Q).card * s^2 +
      C * d^3 * Real.sqrt (d*s/z) := by
  have hcount : ((arms G P Q \ loArms G P Q z p).card : ℝ) + (loArms G P Q z p).card =
      (arms G P Q).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset .. : loArms G P Q z p ⊆ arms G P Q)
  have hcov : ((arms G P Q \ loArms G P Q z p).card : ℝ) ≤
      (overArms G P Q z).card + ((overArms G Q P p).card : ℝ) := by
    exact_mod_cast bad_arms_le_sides G P Q z p
  obtain ⟨hq,hm⟩ := q_overArms_budget G hc hs hp hgap hQ
  linarith only [hcount, hcov, hq.trans hm, p_overArms_le G hc hC hs hz hsize hP hQ]

end Erdos713.WireRect
