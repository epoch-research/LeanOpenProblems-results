import Submission.Prep

/-! Finite mass budgets and the symmetric-difference geometry of ordinary neighbourhoods. -/
namespace E713.Cluster
open Finset SimpleGraph Gate
open scoped Classical
noncomputable section

/-- Charge a constant cost for each member of `T` to a nonnegative sum on `A`. -/
theorem charge {X : Type*} {T A : Finset X} {w : X → ℝ} {c : ℝ} (sub : T ⊆ A)
    (nn : ∀ x ∈ A, 0 ≤ w x) (cost : ∀ x ∈ T, c ≤ w x) :
    (T.card : ℝ)*c ≤ ∑ x ∈ A, w x := calc
  _ = ∑ _ ∈ T, c := by simp
  _ ≤ ∑ x ∈ T, w x := sum_le_sum cost
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun x hx _ => nn x hx

section Membership
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {x y : X}

theorem co_eq [DecidableEq X] : co G x y = (nb G x ∩ nb G y).card := by
  unfold co; congr 1; ext; simp

theorem in_near {τ : ℝ} : y ∈ near G τ x ↔
    y = x ∨ τ * Real.sqrt (Fintype.card X) ≤ co G x y := by simp [near]

theorem in_joint {S : Finset X} : y ∈ Quotient.joint G S ↔ ∀ w ∈ S, G.Adj w y := by
  simp [Quotient.joint]
end Membership

variable {n k : ℕ} (G : SimpleGraph (Fin n))

/-- Distance in the pseudometric of neighbourhoods (on the original labelled vertices). -/
def gap (x y : Fin n) : ℝ := (symmDiff (nb G x) (nb G y)).card

@[simp] theorem gap_self (x : Fin n) : gap G x x = 0 := by simp [gap]
theorem gap_comm (x y : Fin n) : gap G x y = gap G y x := by rw [gap,gap,symmDiff_comm]
theorem gap_triangle (x y z : Fin n) : gap G x z ≤ gap G x y + gap G y z := by
  unfold gap; exact_mod_cast (card_le_card (symmDiff_triangle (nb G x) (nb G y) (nb G z))).trans (card_union_le ..)

/-- A one-sided miss controls symmetric difference up to the degree discrepancy. -/
theorem gap_le (x y : Fin n) : gap G x y ≤ 2*((nb G x \ nb G y).card : ℝ) +
    (nb G y).card - (nb G x).card := by
  have part (i j : Fin n) : ((nb G i \ nb G j).card : ℝ) + (co G i j) = (nb G i).card := by
    rw [co_eq]; exact_mod_cast card_sdiff_add_card_inter (nb G i) (nb G j)
  have sym : co G y x = co G x y := by simp [co, inter_comm]
  have u : gap G x y ≤ ((nb G x \ nb G y).card : ℝ) + (nb G y \ nb G x).card := by
    unfold gap; rw [Finset.symmDiff_def]; exact_mod_cast card_union_le ..
  linarith only [part x y, sym ▸ part y x, u]

theorem deg_le_co_gap (x y : Fin n) : ((nb G x).card : ℝ) ≤ co G x y + gap G x y := by
  have p : ((nb G x \ nb G y).card : ℝ) + (co G x y) = (nb G x).card := by
    rw [co_eq]; exact_mod_cast card_sdiff_add_card_inter (nb G x) (nb G y)
  have h : ((nb G x \ nb G y).card : ℝ) ≤ gap G x y := by
    unfold gap; exact_mod_cast card_le_card (symmDiff_subset_sdiff (s := nb G x) (t := nb G y))
  linarith

def ball (b : Fin n) (radius : ℝ) := univ.filter (fun w => gap G b w ≤ radius)

end
end E713.Cluster
