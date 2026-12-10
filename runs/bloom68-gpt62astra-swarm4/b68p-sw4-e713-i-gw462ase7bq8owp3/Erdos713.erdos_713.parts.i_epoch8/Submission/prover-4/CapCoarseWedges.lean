import Submission.CapTemplate

/-! # A rich-wedge count for ordinary graphs

All counts use ordered pairs, with the diagonal included. A middle is excellent
if at neither end are more than a quarter of its neighbors poor partners.
No upper degree bound is used in charging the marked flags.
-/

namespace Cap713.Coarse
open Finset SimpleGraph Function
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

def Nhood (G : SimpleGraph V) (l : V) : Finset V := univ.filter (G.Adj l)

@[simp] theorem mem_Nhood (G : SimpleGraph V) (l x : V) : x ∈ Nhood G l ↔ G.Adj l x := by
  simp [Nhood]

theorem card_Nhood (G : SimpleGraph V) (l : V) : (Nhood G l).card = G.degree l := by
  have he : Nhood G l = G.neighborFinset l := by ext; simp
  rw [he, G.card_neighborFinset_eq_degree]

def pool (G : SimpleGraph V) (x y : V) := univ.filter fun l ↦ G.Adj l x ∧ G.Adj l y

def Poor (G : SimpleGraph V) (k : ℕ) (x y : V) := (pool G x y).card < k

def marked (G : SimpleGraph V) (k : ℕ) (l x : V) : Prop :=
  (Nhood G l).card < 4 * ((Nhood G l).filter (Poor G k x)).card

def middles (G : SimpleGraph V) (k : ℕ) (x y : V) :=
  univ.filter fun l ↦ G.Adj l x ∧ G.Adj l y ∧ ¬ marked G k l x ∧ ¬ marked G k l y

def Eligible (G : SimpleGraph V) (k : ℕ) (x y : V) := k ≤ (middles G k x y).card

theorem eligible_swap {G : SimpleGraph V} {k : ℕ} {x y : V} :
    Eligible G k x y → Eligible G k y x := by
  have eq : middles G k x y = middles G k y x := by ext; simp [middles, and_comm, and_left_comm, and_assoc]
  unfold Eligible; rw [eq]; exact id

/-- Fix precisely the interface between root selection and gadget filling. -/
structure Roots (G : SimpleGraph V) (k : ℕ) where
  pt : Pos ↪ V
  star : Fin 6 ↪ V
  apart : ∀ p j, pt p ≠ star j
  flags : ∀ j p, G.Adj (pt (starPos j p)) (star j)
  cross : ∀ p q : Pos, p.2.val % 2 ≠ q.2.val % 2 → Eligible G k (pt p) (pt q)

private def wedges (G : SimpleGraph V) (P : V → V → V → Prop) (l : V) :=
  ∑ x ∈ Nhood G l, ∑ y ∈ Nhood G l, if P l x y then 1 else 0

/-- Reindex the incidence sum by the two ends instead of its middle. -/
private theorem wedge_swap (G : SimpleGraph V) (P : V → V → V → Prop) :
    ∑ l, wedges G P l = ∑ x, ∑ y,
      (univ.filter (fun l ↦ G.Adj l x ∧ G.Adj l y ∧ P l x y)).card := by
  unfold wedges Nhood
  simp only [sum_filter, card_filter]
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro l _
  by_cases hx : G.Adj l x <;> by_cases hy : G.Adj l y <;> simp [hx, hy]

/-- Any endpoint condition costing at most `k` middles per pair costs at most `kn²`. -/
private theorem mass_bound (G : SimpleGraph V) (P : V → V → V → Prop) (k : ℕ)
    (cost : ∀ x y, (univ.filter (fun l ↦ G.Adj l x ∧ G.Adj l y ∧ P l x y)).card ≤ k) :
    ∑ l, wedges G P l ≤ Fintype.card V * (Fintype.card V * k) := by
  rw [wedge_swap]; calc
    _ ≤ ∑ _x : V, ∑ _y : V, k := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ cost x y
    _ = _ := by simp

private theorem poor_cost (G : SimpleGraph V) (k : ℕ) :
    (∑ l, wedges G (fun _ x y ↦ Poor G k x y) l) ≤ Fintype.card V * (Fintype.card V * k) := by
  apply mass_bound; intro x y
  by_cases h : Poor G k x y
  · simpa only [h, and_true, pool] using (show (pool G x y).card ≤ k from Nat.le_of_lt h)
  · simp [h]

private theorem clear_cost (G : SimpleGraph V) (k : ℕ) :
    (∑ l, wedges G (fun l x y ↦ ¬ Eligible G k x y ∧ ¬ marked G k l x ∧ ¬ marked G k l y) l)
      ≤ Fintype.card V * (Fintype.card V * k) := by
  apply mass_bound; intro x y
  by_cases h : Eligible G k x y
  · simp [h]
  · simpa only [h, not_false_eq_true, true_and, middles] using
      (show (middles G k x y).card ≤ k from le_of_lt (Nat.lt_of_not_ge h))

private theorem mark_charge (G : SimpleGraph V) (k : ℕ) (l : V) :
    wedges G (fun l x _ ↦ marked G k l x) l ≤ 4 * wedges G (fun _ x y ↦ Poor G k x y) l := by
  unfold wedges
  rw [mul_sum]
  apply sum_le_sum; intro x _
  by_cases h : marked G k l x
  · simpa only [h, if_true, sum_const, smul_eq_mul, mul_one, ← card_filter] using
      (show (Nhood G l).card ≤ 4 * ((Nhood G l).filter (Poor G k x)).card from Nat.le_of_lt h)
  · simp [h]

private theorem bad_charge (G : SimpleGraph V) (k : ℕ) (l : V) :
    wedges G (fun _ x y ↦ ¬ Eligible G k x y) l ≤
      wedges G (fun l x y ↦ ¬ Eligible G k x y ∧ ¬ marked G k l x ∧ ¬ marked G k l y) l +
        8 * wedges G (fun _ x y ↦ Poor G k x y) l := by
  let A := fun l x y ↦ ¬ Eligible G k x y ∧ ¬ marked G k l x ∧ ¬ marked G k l y
  let B := fun (l x _ : V) ↦ marked G k l x
  let D := fun (l _ y : V) ↦ marked G k l y
  have part : wedges G (fun _ x y ↦ ¬ Eligible G k x y) l ≤
      wedges G A l + wedges G B l + wedges G D l := by
    unfold wedges
    simp only [← sum_add_distrib]
    apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
    dsimp [A, B, D]
    split_ifs <;> first | omega | tauto
  have flip : wedges G D l = wedges G B l := by unfold wedges; rw [sum_comm]
  rw [flip] at part
  have hc : wedges G B l ≤ _ := mark_charge G k l
  change _ ≤ wedges G A l + _
  omega

/-- Some neighborhood has small *absolute* bad-pair count; minimum degree will
turn this into a relative bound. The host need not be bipartite or regular. -/
theorem good_neighborhood [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    ∃ l, ∑ x ∈ Nhood G l, ((Nhood G l).filter (fun y ↦ ¬ Eligible G k x y)).card ≤
      9 * k * Fintype.card V := by
  let P := fun (_ : V) x y ↦ ¬ Eligible G k x y
  have hs : (∑ l, wedges G P l) ≤ ∑ _l : V, 9 * k * Fintype.card V := by
    calc
      _ ≤ _ := sum_le_sum (fun l _ ↦ bad_charge G k l)
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
      _ ≤ Fintype.card V * (Fintype.card V * k) + 8 * (Fintype.card V * (Fintype.card V * k)) :=
        Nat.add_le_add (clear_cost G k) (Nat.mul_le_mul_left _ (poor_cost G k))
      _ = _ := by simp; ring
  by_contra! h
  apply hs.not_gt
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro l _
  apply (h l).trans_eq
  unfold wedges P; simp only [card_filter]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases he : Eligible G k x y <;> simp [he]

end
end Cap713.Coarse
