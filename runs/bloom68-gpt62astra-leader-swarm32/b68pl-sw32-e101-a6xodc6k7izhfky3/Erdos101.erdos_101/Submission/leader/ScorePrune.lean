import Submission.PacketDefs

/-! # Score bounds and pruning for a two-packet system

On a fixed row, projection to any other slot is injective. Thus a row of
size `d` in a target part of size `n` contributes `d²/n ≤ d` to the energy.
-/

namespace Erdos101.Packet
open Finset CompGeo Prune1

variable {A E : Type*} [DecidableEq A]

private theorem degree_le_target {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E}
    (hs : Supported v T S) (hp : Simple v T) {i l : Fin 4} (hil : i ≠ l) (x : A) :
    degree v T i x ≤ (S l).card := by
  apply card_le_card_of_injOn (fun e => v e l) (s := T.filter fun e => v e i = x)
  · intro e he
    exact hs e (mem_filter.mp he).1 l
  · intro e he f hf hef
    obtain ⟨he, hx⟩ := mem_filter.mp he
    obtain ⟨hf, hy⟩ := mem_filter.mp hf
    exact hp i l hil he hf (Prod.ext (hx.trans hy.symm) hef)

private theorem sum_degree_eq {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E}
    (hs : Supported v T S) (i : Fin 4) : (∑ x ∈ S i, (degree v T i x : ℝ)) = T.card := by
  have hh : T.card = ∑ x ∈ S i, degree v T i x :=
    card_eq_sum_card_fiberwise (fun e he => hs e he i)
  exact_mod_cast hh.symm

private theorem energy_eq_rows (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E)
    (i l : Fin 4) : energy v S T i l = ∑ x ∈ S i, (degree v T i x : ℝ)^2 / (S l).card := by
  rw [energy, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hn : ((S l).card : ℝ) = 0
  · simp [rate, hn]
  · unfold rate
    field_simp [hn]

private theorem sq_div_le_self {d n : ℝ} (hd : 0 ≤ d) (hdn : d ≤ n) : d^2 / n ≤ d := by
  rcases (hd.trans hdn).eq_or_lt with hn | hn
  · simp [← hn, hd]
  · rw [div_le_iff₀ hn, pow_two]
    exact mul_le_mul_of_nonneg_left hdn hd

private theorem energy_le_mass {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E}
    (hs : Supported v T S) (hp : Simple v T) {i l : Fin 4} (hil : i ≠ l) :
    energy v S T i l ≤ T.card := by
  rw [energy_eq_rows, ← sum_degree_eq hs i]
  exact sum_le_sum fun x _ => sq_div_le_self (Nat.cast_nonneg _) (Nat.cast_le.mpr (degree_le_target hs hp hil x))

private theorem sum_eight_le (f : Bool → Bool → Bool → ℝ) {b : ℝ} (hf : ∀ k j h, f k j h ≤ b) :
    (∑ k, ∑ j, ∑ h, f k j h) ≤ 8 * b := calc
  _ ≤ ∑ _k : Bool, ∑ _j : Bool, ∑ _h : Bool, b :=
    sum_le_sum fun k _ => sum_le_sum fun j _ => sum_le_sum fun h _ => hf k j h
  _ = _ := by simp; ring

private theorem mass_le_capacity {v : E → Fin 4 → A} {S : Fin 4 → Finset A} {T : Finset E}
    (hs : Supported v T S) (hp : Simple v T) : (T.card : ℝ) ≤ capacity S := by
  have pair (i j : Fin 4) (h : i ≠ j) : (T.card : ℝ) ≤ (S i).card * (S j).card := by
    exact_mod_cast edge_le_pair v hs (hp i j h)
  rw [capacity, Real.le_sqrt (Nat.cast_nonneg _) (prod_nonneg fun _ _ => Nat.cast_nonneg _), Fin.prod_univ_four]
  simpa only [pow_two, mul_assoc] using mul_le_mul (pair 0 1 (by decide)) (pair 2 3 (by decide))
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Each mixed energy lies between zero and the edge mass. Pairing the two
complementary projections also bounds the mass by the four-part capacity. -/
theorem score_bounds (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E)
    (hs : Supported v T S) (hp : Simple v T) :
    (T.card : ℝ) ≤ score v S T ∧ score v S T ≤ 2 * T.card ∧ (T.card : ℝ) ≤ capacity S := by
  let f k j h := energy v S T (slot k j) (slot (!k) h)
  have hf (k j h) : 0 ≤ f k j h :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hlo : 0 ≤ ∑ k, ∑ j, ∑ h, f k j h :=
    sum_nonneg fun k _ => sum_nonneg fun j _ => sum_nonneg fun h _ => hf k j h
  have hhi := sum_eight_le f (fun k j h => energy_le_mass hs hp (out_ne k j h))
  change (T.card : ℝ) ≤ T.card + (∑ k, ∑ j, ∑ h, f k j h) / 8 ∧
    T.card + (∑ k, ∑ j, ∑ h, f k j h) / 8 ≤ 2 * T.card ∧ _
  exact ⟨by linarith only [hlo], by linarith only [hhi], mass_le_capacity hs hp⟩

/-- The row energy with fewer partners is at least what the child would
contribute with the original denominator. When the child degree vanishes
(in particular, if its target part is empty), no division comparison is needed. -/
private theorem row_prune {d d' n n' : ℝ} (hd' : 0 ≤ d') (hdd : d' ≤ d) (hdn : d ≤ n)
    (hdn' : d' ≤ n') (hnn : n' ≤ n) : d^2 / n - d'^2 / n' ≤ 2 * (d - d') := by
  rcases hd'.eq_or_lt with hz | hd'pos
  · rw [← hz]
    simpa using (sq_div_le_self (hd'.trans hdd) hdn).trans (show d ≤ 2*d by linarith)
  · have hn' : 0 < n' := hd'pos.trans_le hdn'
    have hden := div_le_div_of_nonneg_left (sq_nonneg d') hn' hnn
    have hfixed : d^2 / n - d'^2 / n ≤ 2 * (d - d') := by
      rw [← sub_div, div_le_iff₀ (hn'.trans_le hnn)]
      have hsum : d + d' ≤ 2 * n := by linarith only [hdd, hdn]
      nlinarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hdd)]
    linarith only [hden, hfixed]

private theorem energy_prune {v : E → Fin 4 → A} {S S' : Fin 4 → Finset A} {T T' : Finset E}
    (hs : Supported v T S) (hp : Simple v T) (hT : T' ⊆ T) (hS : ∀ i, S' i ⊆ S i)
    (hs' : Supported v T' S') {i l : Fin 4} (hil : i ≠ l) :
    energy v S T i l - energy v S' T' i l ≤ 2 * ((T.card : ℝ) - T'.card) := by
  let d (x : A) : ℝ := degree v T i x
  let d' (x : A) : ℝ := degree v T' i x
  let n : ℝ := (S l).card
  let n' : ℝ := (S' l).card
  have hp' : Simple v T' := fun p q h => (hp p q h).mono (coe_subset.mpr hT)
  have hsp : Supported v T' S := fun e he j => hS j (hs' e he j)
  have hE' : energy v S' T' i l = ∑ x ∈ S i, d' x ^ 2 / n' := by
    rw [energy_eq_rows]
    apply sum_subset (hS i)
    intro x _ hx
    have hz : degree v T' i x = 0 := card_eq_zero.mpr <| filter_eq_empty_iff.mpr
      fun {e} he h => hx (h ▸ hs' e he i)
    simp [hz]
  calc
    _ = ∑ x ∈ S i, (d x ^ 2 / n - d' x ^ 2 / n') := by
      rw [energy_eq_rows v S T i l, hE', sum_sub_distrib]
    _ ≤ ∑ x ∈ S i, 2 * (d x - d' x) := by
      refine sum_le_sum fun x _ => row_prune (Nat.cast_nonneg _) ?_ ?_ ?_ ?_
      · exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hT))
      · exact Nat.cast_le.mpr (degree_le_target hs hp hil x)
      · exact Nat.cast_le.mpr (degree_le_target hs' hp' hil x)
      · exact Nat.cast_le.mpr (card_le_card (hS l))
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib]
      simp only [d, d', sum_degree_eq hs i, sum_degree_eq hsp i]

/-- When vertices and edges are removed together, the score drops by at most
three times the lost edge mass. No lower bound on the sizes of the parts is needed. -/
theorem score_prune (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E)
    {S' : Fin 4 → Finset A} {T' : Finset E} (hs : Supported v T S) (hp : Simple v T)
    (hT : T' ⊆ T) (hS : ∀ i, S' i ⊆ S i) (hs' : Supported v T' S') :
    score v S T - score v S' T' ≤ 3 * ((T.card : ℝ) - T'.card) := by
  let f k j h := energy v S T (slot k j) (slot (!k) h)
  let g k j h := energy v S' T' (slot k j) (slot (!k) h)
  have hsum := sum_eight_le (fun k j h => f k j h - g k j h)
    (fun k j h => energy_prune hs hp hT hS hs' (out_ne k j h))
  simp only [sum_sub_distrib] at hsum
  change T.card + (∑ k, ∑ j, ∑ h, f k j h) / 8 -
    (T'.card + (∑ k, ∑ j, ∑ h, g k j h) / 8) ≤ _
  linarith only [hsum]

/-- Prune to a good core without decreasing the score per unit capacity or
losing more than half the edge mass. This uses only `δ ≤ u` and `t ≤ δ/12`;
an upper bound on `δ` is unnecessary. -/
theorem score_prune_core (v : E → Fin 4 → A) (S : Fin 4 → Finset A) (T : Finset E)
    {u δ t : ℝ} (hs : Supported v T S) (hp : Simple v T) (ht : 0 ≤ t) (htδ : t ≤ δ / 12)
    (hδu : δ ≤ u) (hscore : u * capacity S ≤ score v S T) :
    ∃ S' : Fin 4 → Finset A, ∃ T' ⊆ T, (∀ i, S' i ⊆ S i) ∧ Supported v T' S' ∧
      GoodCore v T' S' t ∧ u * capacity S' ≤ score v S' T' ∧ T.card ≤ 2 * T'.card := by
  obtain ⟨S', T', hT, hS, hs', hgood, hmass⟩ := Prune1.prune v T S t ht hs
  have hcap : capacity S' ≤ capacity S := Real.sqrt_le_sqrt <| prod_le_prod
    (fun _ _ => Nat.cast_nonneg _) (fun i _ => Nat.cast_le.mpr (card_le_card (hS i)))
  have hloss := score_prune v S T hs hp hT hS hs'
  refine ⟨S', T', hT, hS, hs', hgood, ?_, ?_⟩
  · have hbudget := mul_le_mul_of_nonneg_right (show 6 * t ≤ u by linarith only [ht, htδ, hδu])
      (sub_nonneg.mpr hcap)
    linarith only [hbudget, hmass, hloss, hscore]
  · have hbudget : 8 * t * capacity S ≤ u * capacity S :=
      mul_le_mul_of_nonneg_right (by linarith only [ht, htδ, hδu]) (Real.sqrt_nonneg _)
    have hnonneg : 0 ≤ t * capacity S' := mul_nonneg ht (Real.sqrt_nonneg _)
    have hhi := (score_bounds v S T hs hp).2.1
    have hcard : (T.card : ℝ) ≤ 2 * T'.card := by
      linarith only [hbudget, hmass, hnonneg, hhi, hscore]
    exact_mod_cast hcard

end Erdos101.Packet
