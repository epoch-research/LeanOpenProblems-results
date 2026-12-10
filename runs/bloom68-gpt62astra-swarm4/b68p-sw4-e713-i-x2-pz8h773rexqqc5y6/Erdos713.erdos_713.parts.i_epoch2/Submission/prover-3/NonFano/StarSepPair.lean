import Submission.NonFano.StarSepCount

/-! # Two-slot failures of separation -/
namespace NonFano.StarTest
open Finset
open ThickUI (codeg)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {r b : ℕ}

/-- It suffices to rule a bad event out on positive atoms. -/
theorem prob_le_zero_of_impossible {P : Sample r b V → Prop}
    (h : ∀ a, 0 < sampleWt G a → P a → False) : prob G P ≤ 0 :=
  (prob_mono_support G (Q := fun _ => False) h).trans_eq (by simp [prob])

open scoped Classical in
/-- A relation on slots in *different* groups costs at most its ordered
cardinality times the square of the point bound. Covers centers as well. -/
theorem prob_cross_slots_test_le (hZ : 0 < Z G) (p q : Slot r b) (h : p.1 ≠ q.1)
    (P : V → V → Prop) : prob G (fun a => P (slot a p) (slot a q)) ≤
    ((univ.filter fun e : V × V => P e.1 e.2).card : ℝ) * atomCap G ^ 2 := by
  classical
  rw [show prob G (fun a => P (slot a p) (slot a q)) = _ from
    prob_two_map G hZ h (fun s => s.atSlot p.2) (fun s => s.atSlot q.2) P]
  calc
    _ ≤ ∑ _e : V × V with P _e.1 _e.2, atomCap G * atomCap G := by
      apply sum_le_sum; intro e _
      exact mul_le_mul (probStar_slot_le G p.2 e.1) (probStar_slot_le G q.2 e.2)
        (probStar_nonneg ..) (atomCap_nonneg G)
    _ = _ := by simp [sq]

theorem prob_cross_slots_eq_le (hZ : 0 < Z G) (p q : Slot r b) (h : p.1 ≠ q.1) :
    prob G (fun a => slot a p = slot a q) ≤ (Fintype.card V : ℝ) * atomCap G ^ 2 := by
  classical
  have hc : (univ.filter (fun e : V × V => e.1 = e.2)).card = Fintype.card V := by
    rw [card_filter, Fintype.sum_prod_type]; simp
  refine (prob_cross_slots_test_le G hZ p q h (· = ·)).trans_eq ?_
  congr 2
  convert hc using 2
  ext; simp

theorem prob_cross_slots_adj_le (hZ : 0 < Z G) (p q : Slot r b) (h : p.1 ≠ q.1) :
    prob G (fun a => G.Adj (slot a p) (slot a q)) ≤
      (Fintype.card V : ℝ) * G.maxDegree * atomCap G ^ 2 := by
  refine (prob_cross_slots_test_le G hZ p q h G.Adj).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); norm_cast
  convert sep_card_adj_le G using 2
  ext; simp

/-- The diagonal test on two *distinct leaf slots* of one group. -/
theorem prob_same_leaves_eq (hZ : 0 < Z G) (i : Fin r) {p q : Option (Fin b)} (h : p ≠ q) :
    prob G (fun a : Sample r b V => branch a (i,p) = branch a (i,q)) =
      (∑ x : V, (G.degree x : ℝ)) / Z G := by
  simp only [branch]
  rw [prob_one G hZ i (fun s => s.leaf p = s.leaf q), probStar_two_leaf_event G h (· = ·)]
  simp [sum_filter, Fintype.sum_prod_type, codeg, sum_div]

/-- Center–own-leaf equalities have zero mass. Other collisions in a group
use the diagonal leaf-pair law, not a product of one-slot bounds. -/
theorem prob_same_slots_eq_le (hZ : 0 < Z G) (i : Fin r) {p q : Option (Option (Fin b))}
    (h : p ≠ q) : prob G (fun a : Sample r b V => slot a (i,p) = slot a (i,q)) ≤
      (Fintype.card V : ℝ) * G.maxDegree / Z G := by
  cases p with
  | none => cases q with
    | none => exact (h rfl).elim
    | some q => exact (prob_le_zero_of_impossible G (fun a ha he =>
        (sampleWt_pos_incident G ha (i,q)).ne he)).trans (by positivity)
  | some p => cases q with
    | none => exact (prob_le_zero_of_impossible G (fun a ha he =>
        (sampleWt_pos_incident G ha (i,p)).ne he.symm)).trans (by positivity)
    | some q =>
      rw [show prob G (fun a : Sample r b V => slot a (i,some p) = slot a (i,some q)) = _ from
        prob_same_leaves_eq G hZ i (fun e => h (congrArg some e))]
      apply div_le_div_of_nonneg_right _ hZ.le
      calc
        _ ≤ ∑ _ : V, (G.maxDegree : ℝ) := sum_le_sum fun x _ => by exact_mod_cast G.degree_le_maxDegree x
        _ = _ := by simp

/-- An edge between leaves of the same group tests codegree mass on
adjacent ordered pairs; the off-diagonal tail controls this sparse set. -/
theorem prob_same_leaves_adj_le (hZ : 0 < Z G) (i : Fin r) {p q : Option (Fin b)}
    (h : p ≠ q) (B : ℕ) :
    prob G (fun a : Sample r b V => G.Adj (branch a (i,p)) (branch a (i,q))) ≤
      ((B : ℝ) * Fintype.card V * G.maxDegree + richMass G (B+1)) / Z G := by
  simp only [branch]
  rw [prob_one G hZ i (fun s => G.Adj (s.leaf p) (s.leaf q)), probStar_two_leaf_event G h G.Adj,
    ← sum_div]
  apply div_le_div_of_nonneg_right _ hZ.le
  refine (le_of_eq (sum_congr ?_ (fun _ _ => rfl))).trans (adj_codeg_le G B)
  ext; simp

end NonFano.StarTest
