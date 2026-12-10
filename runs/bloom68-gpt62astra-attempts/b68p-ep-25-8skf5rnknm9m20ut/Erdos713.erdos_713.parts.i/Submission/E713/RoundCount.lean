import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-!
# Finite exceptional-set counts for permutation rounding

`hits P` and `loss P` count successes and failures, respectively. All error budgets in the
rounding argument are absolute natural-number counts, avoiding division and nonemptiness
conventions in changes of variables.
-/

namespace E713.Round
open Finset
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

open Classical in
def hits (P : X → Prop) : ℕ := ∑ x, if P x then 1 else 0

def loss (P : X → Prop) : ℕ := hits fun x => ¬ P x

lemma hits_eq_card (P : X → Prop) [DecidablePred P] :
    hits P = Fintype.card {x // P x} := by
  classical
  rw [Fintype.card_subtype]
  simp only [hits, Finset.card_filter]
  apply sum_congr rfl; intro x _; by_cases h : P x <;> simp [h]

lemma hits_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : hits P ≤ hits Q := by
  classical
  apply sum_le_sum
  intro x _; by_cases hx : P x <;> simp [*]

lemma hits_or_le (P Q : X → Prop) : hits (fun x => P x ∨ Q x) ≤ hits P + hits Q := by
  classical
  unfold hits; rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _; by_cases hp : P x <;> by_cases hq : Q x <;> simp [*]

lemma hits_add_loss (P : X → Prop) : hits P + loss P = Fintype.card X := by
  classical
  unfold loss hits; rw [← sum_add_distrib]
  rw [show Fintype.card X = ∑ _x : X, (1 : ℕ) by simp]
  apply sum_congr rfl; intro x _; by_cases h : P x <;> simp [h]

lemma loss_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : loss Q ≤ loss P :=
  hits_mono fun x => mt (h x)

lemma loss_and_le (P Q : X → Prop) : loss (fun x => P x ∧ Q x) ≤ loss P + loss Q := by
  classical
  exact (hits_mono (fun x (h : ¬ (P x ∧ Q x)) => not_and_or.mp h)).trans (hits_or_le _ _)

lemma hits_comp_equiv (e : X ≃ Y) (P : Y → Prop) : hits (fun x => P (e x)) = hits P := by
  classical
  exact Fintype.sum_equiv e _ _ fun x => rfl

lemma loss_comp_equiv (e : X ≃ Y) (P : Y → Prop) : loss (fun x => P (e x)) = loss P :=
  hits_comp_equiv e (fun y => ¬ P y)

lemma hits_comp_inj (f : X → Y) (hf : Function.Injective f) (P : Y → Prop) :
    hits (fun x => P (f x)) ≤ hits P := by
  classical
  rw [hits_eq_card, hits_eq_card]
  exact Fintype.card_le_of_injective (fun x => ⟨f x.val, x.property⟩)
    (fun x y h => Subtype.ext (hf (Subtype.ext_iff.mp h)))

lemma loss_comp_inj (f : X → Y) (hf : Function.Injective f) (P : Y → Prop) :
    loss (fun x => P (f x)) ≤ loss P := hits_comp_inj _ hf (fun y => ¬ P y)

lemma hits_prod (P : X × Y → Prop) : hits P = ∑ x, hits (fun y => P (x,y)) := by
  classical
  simp only [hits, Fintype.sum_prod_type]

lemma loss_prod (P : X × Y → Prop) : loss P = ∑ x, loss (fun y => P (x,y)) := hits_prod _

lemma exists_of_loss_lt {P : X → Prop} (h : loss P < Fintype.card X) : ∃ x, P x := by
  classical
  by_contra! hn
  simp [loss, hits, hn] at h

lemma loss_all_le (P : X → Prop) : loss P ≤ Fintype.card X := by
  have := hits_add_loss P; omega

/-- Integer Markov cutoff; also works with a zero cutoff. -/
lemma loss_cut_le (f : X → ℕ) {k q : ℕ} (h : ∑ x, f x ≤ k * q) :
    loss (fun x => f x ≤ k) ≤ q := by
  classical
  have h' : (k+1) * loss (fun x => f x ≤ k) ≤ ∑ x, f x := by
    unfold loss hits
    rw [mul_sum]; apply sum_le_sum
    intro x _; split_ifs <;> omega
  by_contra! hh
  nlinarith [Nat.mul_le_mul_left k hh.le]

lemma exists_le_average [Nonempty X] (f : X → ℕ) {q : ℕ}
    (h : ∑ x, f x ≤ Fintype.card X * q) : ∃ x, f x ≤ q := by
  by_contra! hn
  have h' : ∑ x, q < ∑ x, f x := sum_lt_sum_of_nonempty univ_nonempty fun x _ => hn x
  exact (not_lt_of_ge h (by simpa using h'))

end
end E713.Round
