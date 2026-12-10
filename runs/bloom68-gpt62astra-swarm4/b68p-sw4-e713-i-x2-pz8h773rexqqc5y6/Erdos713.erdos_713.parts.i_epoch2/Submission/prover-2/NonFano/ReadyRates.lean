import Submission.NonFano.ReadyLists
import Submission.NonFano.GroupWireSep

/-! # Error rates for the two kinds of pair tests

Across groups we count bad pairs and use the product of the marginal caps.
Within a group we instead pay the *codegree mass* of bad pairs. The two
estimates also pay for diagonal values (the slots, not the values, are distinct).
-/

namespace NonFano.StarTest
open Finset ThickUI
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A failure among any two different leaf slots of one group. -/
def InternalBad {b : ℕ} (s : Star b V) : Prop :=
  ∃ p q, p ≠ q ∧ codeg G (s.leaf p) (s.leaf q) ≠ 9

theorem ready_dev_nonneg : 0 ≤ dev G 9 := by
  unfold dev; apply sum_nonneg; intro _ _; split_ifs <;> positivity

private theorem poor_card_le : ((univ.filter fun p : V × V => codeg G p.1 p.2 < 9).card : ℝ) ≤
    Fintype.card V + dev G 9 := by
  classical
  have hd : (∑ p : V × V, if p.1 = p.2 then (1 : ℝ) else 0) = Fintype.card V := by
    rw [Fintype.sum_prod_type]; simp
  rw [← hd, dev, ← sum_add_distrib, card_eq_sum_ones]; push_cast
  rw [sum_filter]; apply sum_le_sum; intro p _
  by_cases he : p.1 = p.2
  · simp only [he, if_true, ne_eq, not_true_eq_false, if_false, add_zero]
    split_ifs <;> norm_num
  · simp only [he, if_false, zero_add]
    split_ifs with h
    · have hc : (codeg G p.1 p.2 : ℝ) ≤ 8 := by exact_mod_cast (show codeg G p.1 p.2 ≤ 8 by omega)
      rw [abs_of_nonpos (by linarith : (codeg G p.1 p.2 : ℝ)-9 ≤ 0)]; linarith
    · exact abs_nonneg _

/-- At positive integer distance from nine, `c ≤ 10 |c-9|`. -/
private theorem bad_codeg_le (c : ℕ) (h : c ≠ 9) : (c : ℝ) ≤ 10 * |(c : ℝ)-9| := by
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (c : ℝ) ≤ 8 := by exact_mod_cast (show c ≤ 8 by omega)
    rw [abs_of_nonpos (by linarith : (c : ℝ)-9 ≤ 0)]; linarith
  · have h' : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (c : ℝ)-9)]; linarith

private theorem bad_mass_le : (∑ p : V × V with codeg G p.1 p.2 ≠ 9, (codeg G p.1 p.2 : ℝ)) ≤
    (Fintype.card V : ℝ) * G.maxDegree + 10 * dev G 9 := by
  classical
  have hd : (∑ p : V × V, if p.1 = p.2 then (G.maxDegree : ℝ) else 0) =
      (Fintype.card V : ℝ) * G.maxDegree := by simp [Fintype.sum_prod_type]
  rw [← hd, dev, mul_sum, ← sum_add_distrib, sum_filter]; apply sum_le_sum; intro p _
  by_cases he : p.1 = p.2
  · simp only [he, if_true, ne_eq, not_true_eq_false, if_false, mul_zero, add_zero]
    split_ifs
    · positivity
    · exact_mod_cast sep_codeg_le_maxDegree G p.2 p.2
  · simp only [he, if_false, zero_add]
    split_ifs with h
    · exact bad_codeg_le _ h
    · positivity

/-- Uniform union bound (no independence required). -/
theorem prob_le_card_mul {r b : ℕ} {ι : Type*} [Fintype ι] {P : Sample r b V → Prop}
    (Q : ι → Sample r b V → Prop) (h : ∀ a, P a → ∃ i, Q i a) {E : ℝ}
    (hQ : ∀ i, prob G (Q i) ≤ E) : prob G P ≤ Fintype.card ι * E := calc
  _ ≤ _ := prob_mono G h
  _ ≤ _ := prob_exists_le G Q
  _ ≤ ∑ _ : ι, E := sum_le_sum fun i _ => hQ i
  _ = _ := by simp

/-- Diagonal values are charged to `n`. All other poor cross pairs cost at
most their contribution to `dev 9`. -/
theorem prob_not_crossRich_le (hZ : 0 < Z G) :
    prob G (fun a => ¬CrossRich G a) ≤ 2116 * ((Fintype.card V + dev G 9) * atomCap G ^ 2) := by
  let Q (t : Fin 23 × Fin 23 × Fin 4) (a : Sample 23 4 V) :=
    t.1 ≠ t.2.1 ∧ codeg G (a t.1).red ((a t.2.1).blue t.2.2) < 9
  refine (prob_le_card_mul G Q (P := fun a => ¬CrossRich G a) ?_
    (E := (Fintype.card V + dev G 9) * atomCap G ^ 2) ?_).trans_eq (by norm_num)
  · intro a h; unfold CrossRich at h; push Not at h
    obtain ⟨i,j,hij,u,hu⟩ := h; exact ⟨(i,j,u),hij,hu⟩
  · intro ⟨i,j,u⟩; by_cases h : i = j
    · subst j; simp [Q, prob]; exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) (ready_dev_nonneg G)) (sq_nonneg _)
    · refine (prob_mono G (fun a (ha : Q (i,j,u) a) => ha.2)).trans ?_
      refine (prob_cross_slots_test_le G hZ (i,some none) (j,some (some u)) h
        (fun x y => codeg G x y < 9)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      refine (le_of_eq ?_).trans (poor_card_le G)
      congr 2; ext; simp

/-- The exact same-star pair law, not a product of marginals, is needed here. -/
theorem probStar_codeg_ne_nine_le {b : ℕ} {p q : Option (Fin b)} (hpq : p ≠ q) :
    probStar G (fun s => codeg G (s.leaf p) (s.leaf q) ≠ 9) ≤
      (Fintype.card V * (G.maxDegree : ℝ) + 10 * dev G 9) / Z G := by
  rw [probStar_two_leaf_event G hpq (fun x y => codeg G x y ≠ 9), ← sum_div]
  apply div_le_div_of_nonneg_right _ (Z_nonneg G)
  refine (le_of_eq (sum_congr ?_ (fun _ _ => rfl))).trans (bad_mass_le G)
  ext; simp

/-- A union bound over *all* distinct leaf slots, including blue/blue. -/
theorem probStar_internalBad_le (b : ℕ) :
    probStar G (InternalBad G (b := b)) ≤ ((b : ℝ)+1)^2 *
      ((Fintype.card V * (G.maxDegree : ℝ) + 10 * dev G 9) / Z G) := by
  let Q (t : Option (Fin b) × Option (Fin b)) (s : Star b V) :=
    t.1 ≠ t.2 ∧ codeg G (s.leaf t.1) (s.leaf t.2) ≠ 9
  let E := (Fintype.card V * (G.maxDegree : ℝ) + 10 * dev G 9) / Z G
  have hQ (t) : probStar G (Q t) ≤ E := by
    by_cases h : t.1 = t.2
    · have he : 0 ≤ E := div_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num) (ready_dev_nonneg G))) (Z_nonneg G)
      simpa [Q,h,probStar] using he
    · exact (probStar_mono G (fun s (hs : Q t s) => hs.2)).trans (probStar_codeg_ne_nine_le G h)
  calc
    _ ≤ probStar G (fun s => ∃ t, Q t s) := probStar_mono G fun s ⟨p,q,h⟩ => ⟨(p,q),h⟩
    _ ≤ _ := probStar_exists_le G Q
    _ ≤ ∑ _ : Option (Fin b) × Option (Fin b), E := sum_le_sum fun t _ => hQ t
    _ = _ := by simp [E, sq]

/-- Product law for readiness; ruling out the good intersection does not
assert any independence between readiness, separation and cross richness. -/
theorem ready_pow_le (h : NoReadySample G) : probStar G (Ready G) ^ 23 ≤
    prob G (fun a : Sample 23 4 V => ¬Separated G a) + prob G (fun a => ¬CrossRich G a) := by
  calc
    _ = prob G (fun a : Sample 23 4 V => ∀ i, Ready G (a i)) := by
      rw [prob_forall G (fun _ => Ready G)]; simp
    _ ≤ prob G (fun a => ¬Separated G a ∨ ¬CrossRich G a) := prob_mono G fun a ha => by
      by_contra! hn; exact h a hn.1 hn.2 ha
    _ ≤ _ := prob_or_le G _ _

end NonFano.StarTest
