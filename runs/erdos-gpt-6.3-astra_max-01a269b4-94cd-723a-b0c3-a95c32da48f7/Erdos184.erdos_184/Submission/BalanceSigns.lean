import Submission.Allocate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
## A discrepancy estimate

Sign the rows of a zero-one matrix so that all the column sums are small.
At each step the average of the two new sums of squares is at most the old
sum plus the number of columns.
-/
namespace EG
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {I J : Finset α} {B : α → Finset β} {x : α} {P : Finset β}

lemma col_insert_yes (I : Finset α) {e : β} (hx : e ∈ B x) :
    col (insert x I) B e = insert x (col I B e) := by ext; simp; grind
lemma col_insert_no (I : Finset α) {e : β} (hx : e ∉ B x) :
    col (insert x I) B e = col I B e := by
  ext y
  by_cases h : y = x
  · subst y; simp [hx]
  · simp [h]

namespace Signs

def delta (B : α → Finset β) (I J : Finset α) (e : β) : ℤ :=
  ((col (I \ J) B e).card : ℤ) - (col J B e).card

def normSq (B : α → Finset β) (P : Finset β) (I J : Finset α) : ℤ :=
  ∑ e ∈ P, delta B I J e ^ 2

lemma step (B : α → Finset β) (e : β) (hx : x ∉ I) (hj : J ⊆ I) :
    delta B (insert x I) J e ^ 2 + delta B (insert x I) (insert x J) e ^ 2 ≤
      2 * delta B I J e ^ 2 + 2 := by
  have h : x ∉ J := fun h => hx (hj h)
  have a : insert x I \ J = insert x (I \ J) := by
    ext y
    by_cases eq : y = x
    · subst y; simp [h]
    · simp [eq]
  have b : insert x I \ insert x J = I \ J := by
    ext y
    by_cases eq : y = x
    · subst y; simp [hx]
    · simp [eq]
  unfold delta
  rw [a,b]
  by_cases m : e ∈ B x
  · rw [col_insert_yes _ m,col_insert_yes _ m,
        card_insert_of_notMem (by simp [hx]),card_insert_of_notMem (by simp [h])]
    push_cast
    exact le_of_eq (by ring)
  · rw [col_insert_no _ m,col_insert_no _ m]; linarith

theorem sign (B : α → Finset β) (P : Finset β) (I : Finset α) :
    ∃ J ⊆ I, normSq B P I J ≤ (I.card : ℤ) * P.card := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp [normSq,delta,col]⟩
  | @insert x I hx ih =>
    obtain ⟨J,hj,h⟩ := ih
    have avg : normSq B P (insert x I) J + normSq B P (insert x I) (insert x J) ≤
        2 * normSq B P I J + (P.card : ℤ) * 2 := by
      unfold normSq
      rw [← sum_add_distrib, mul_sum]
      simpa only [sum_add_distrib, sum_const, nsmul_eq_mul] using
        (sum_le_sum (s := P) fun e _ => step B e hx hj)
    rw [card_insert_of_notMem hx]
    by_cases he : normSq B P (insert x I) J ≤ ((I.card+1:ℕ) : ℤ) * P.card
    · exact ⟨J, hj.trans (subset_insert ..),he⟩
    · refine ⟨insert x J,insert_subset_insert _ hj,?_⟩
      push_cast at he ⊢
      linarith
end Signs

lemma sign_rows (B : α → Finset β) (I : Finset α) (P : Finset β)
    {m : ℕ} (h : I.card * P.card ≤ m^2) :
    ∃ J ⊆ I, ∀ e ∈ P,
      (col (I \ J) B e).card ≤ (col J B e).card + m ∧
      (col J B e).card ≤ (col (I \ J) B e).card + m := by
  obtain ⟨J,hj,hs⟩ := Signs.sign B P I
  refine ⟨J,hj,?_⟩
  intro e he
  have hc : Signs.delta B I J e ^ 2 ≤ Signs.normSq B P I J :=
    single_le_sum (f := fun z => Signs.delta B I J z ^ 2) (fun z _ => sq_nonneg _) he
  have h' : (I.card:ℤ)*P.card ≤ (m:ℤ)^2 := by exact_mod_cast h
  have hh := hc.trans (hs.trans h')
  have hz : -(m:ℤ) ≤ Signs.delta B I J e ∧ Signs.delta B I J e ≤ (m:ℤ) := by
    have hm : (0:ℤ) ≤ m := by omega
    constructor <;> by_contra! hn <;> nlinarith
  unfold Signs.delta at hz
  omega
end EG
