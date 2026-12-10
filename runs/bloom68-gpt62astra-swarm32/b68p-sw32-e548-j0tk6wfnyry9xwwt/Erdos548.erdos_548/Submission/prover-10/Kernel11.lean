import FormalConjecturesUtil

/-! # Rank-prefix weights on a finite set

A uniformly random order with an independent distinguished position assigns a
weight to each prefix.  We use the factorial formula for these weights.
-/

open Finset

namespace Erdos548.Kernel11

noncomputable section

variable {V : Type*}

def wt (m j : ℕ) : ℚ :=
  (Nat.factorial j : ℚ) * Nat.factorial (m-j) / Nat.factorial (m+1)

private lemma fact_pos (n : ℕ) : 0 < (Nat.factorial n : ℚ) := by positivity

lemma wt_pos (m j : ℕ) : 0 < wt m j := by unfold wt; positivity

lemma wt_top (m : ℕ) : (m+1 : ℚ) * wt m m = 1 := by
  simp only [wt, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
    Nat.factorial_succ m, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have := fact_pos m
  field_simp

lemma wt_compl {j m : ℕ} (h : j ≤ m) : wt m (m-j) = wt m j := by
  simp [wt, show m-(m-j)=j by omega, mul_comm]

lemma wt_step {j m : ℕ} (h : j < m) :
    ((m-j : ℕ) : ℚ) * wt (m-1) j = (m+1 : ℚ) * wt m j := by
  have hm : m - 1 + 1 = m := by omega
  have hj : (m - 1 - j) + 1 = m - j := by omega
  simp only [wt, hm, Nat.factorial_succ m, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [← hj, Nat.factorial_succ, Nat.cast_mul]
  have := fact_pos m
  field_simp

/-- The mean over all occupied prefixes of a randomly ordered finite set. -/
def E (X : Finset V) (f : Finset V → ℚ) : ℚ := ∑ S ∈ X.powerset, wt X.card S.card * f S

lemma E_add (X : Finset V) (f g : Finset V → ℚ) : E X f + E X g = E X (fun S => f S + g S) := by
  simp [E, mul_add, sum_add_distrib]

lemma E_mono {X : Finset V} {f g : Finset V → ℚ} (h : ∀ S ⊆ X, f S ≤ g S) : E X f ≤ E X g := by
  apply sum_le_sum
  intro S hS
  exact mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (wt_pos _ _).le

lemma E_congr {X : Finset V} {f g : Finset V → ℚ} (h : ∀ S ⊆ X, f S = g S) : E X f = E X g := by
  unfold E
  exact sum_congr rfl fun S hS => congrArg (_ * ·) (h S (mem_powerset.mp hS))

lemma E_compl [DecidableEq V] (X : Finset V) (f : Finset V → ℚ) :
    E X (fun S => f (X\S)) = E X f := by
  unfold E
  apply sum_bij' (fun S _ => X \ S) (fun S _ => X \ S) <;> intro S hS
  · exact mem_powerset.mpr sdiff_subset
  · exact mem_powerset.mpr sdiff_subset
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hS)
  · rw [card_sdiff_of_subset (mem_powerset.mp hS), wt_compl (card_le_card (mem_powerset.mp hS))]

lemma E_delete [DecidableEq V] (X : Finset V) (f : Finset V → ℚ) :
    ∑ v ∈ X, E (X.erase v) f = ((X.card : ℚ)+1) * E X f - f X := by
  classical
  have hdel (v) (hv : v ∈ X) : E (X.erase v) f =
      ∑ S ∈ X.powerset, if v ∉ S then wt (X.card-1) S.card * f S else 0 := by
    rw [← sum_filter, E, card_erase_of_mem hv]
    congr 1
    ext S
    simp [subset_erase]
  simp_rw [sum_congr rfl hdel, sum_comm (s := X)]
  have hin (S) (hS : S ∈ X.powerset) :
      (∑ v ∈ X, if v ∉ S then wt (X.card-1) S.card * f S else 0) =
      if S = X then 0 else ((X.card : ℚ)+1) * (wt X.card S.card * f S) := by
    rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul,
      card_sdiff_of_subset (mem_powerset.mp hS)]
    split_ifs with h
    · simp [h]
    · rw [← mul_assoc, wt_step ((card_lt_card_iff_of_subset (mem_powerset.mp hS)).mpr h), mul_assoc]
  rw [sum_congr rfl hin]
  unfold E
  rw [mul_sum, sum_ite, sum_const_zero, zero_add, filter_ne', eq_sub_iff_add_eq]
  have ht : (↑X.card + 1 : ℚ) * (wt X.card X.card * f X) = f X := by
    rw [← mul_assoc, wt_top, one_mul]
  nth_rw 1 [← ht]
  exact sum_erase_add X.powerset (fun S => ((↑X.card : ℚ) + 1) * (wt X.card S.card * f S)) (mem_powerset_self X)

lemma E_const (X : Finset V) (a : ℚ) : E X (fun _ => a) = a := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have h := E_delete X (fun _ => a)
    simp_rw [sum_congr rfl (fun v hv => ih (X.erase v) (erase_ssubset hv)), sum_const,
      nsmul_eq_mul] at h
    have : (0 : ℚ) < X.card + 1 := by positivity
    nlinarith

lemma E_zero (X : Finset V) : E X (fun _ => (0:ℚ)) = 0 := E_const X 0

lemma E_piv [DecidableEq V] (X : Finset V) (f : Finset V → ℚ) :
    ∑ v ∈ X, (E (X.erase v) f - E (X.erase v) (fun S => f (insert v S))) = f ∅ - f X := by
  classical
  have hshift (v) (hv : v ∈ X) : E (X.erase v) (fun S => f (insert v S)) =
      E (X.erase v) (fun S => f (X \ S)) := by
    rw [← E_compl (X.erase v) (fun S => f (X \ S))]
    apply E_congr
    intro S hs
    congr 1
    ext u
    have : S ⊆ X := hs.trans (erase_subset _ _)
    simp only [mem_insert, mem_sdiff, mem_erase]
    by_cases hu : u = v <;> grind
  rw [sum_sub_distrib, sum_congr rfl hshift, E_delete, E_delete, E_compl]
  simp

open scoped Classical in
/-- Deficiency (probability that the allowed prefix fails `P`). -/
def h (X : Finset V) (P : Finset V → Prop) : ℚ := E X (fun S => if P S then 0 else 1)

lemma h_nonneg (X : Finset V) (P : Finset V → Prop) : 0 ≤ h X P := by
  classical
  calc _ = E X (fun _ => (0:ℚ)) := (E_zero X).symm
       _ ≤ _ := E_mono fun S _ => by split <;> norm_num

lemma h_le_one (X : Finset V) (P : Finset V → Prop) : h X P ≤ 1 := by
  classical
  calc _ ≤ E X (fun _ => (1:ℚ)) := E_mono fun S _ => by split <;> norm_num
       _ = _ := E_const X _

lemma h_false_of (X : Finset V) (P : Finset V → Prop) (hf : ∀ S ⊆ X, ¬ P S) : h X P = 1 := by
  classical
  calc _ = E X (fun _ => (1:ℚ)) := E_congr fun S hS => if_neg (hf S hS)
       _ = _ := E_const X _

lemma h_true_of (X : Finset V) (P : Finset V → Prop) (hf : ∀ S ⊆ X, P S) : h X P = 0 := by
  classical
  rw [h]
  calc _ = E X (fun _ => (0:ℚ)) := E_congr fun S hS => if_pos (hf S hS)
       _ = _ := E_zero X

lemma h_mono {X : Finset V} {P Q : Finset V → Prop} (hPQ : ∀ S ⊆ X, P S → Q S) : h X Q ≤ h X P := by
  classical
  exact E_mono fun S hS => by by_cases hp : P S <;> by_cases hq : Q S <;> simp_all

lemma h_subadd [DecidableEq V] {X : Finset V} {P Q R : Finset V → Prop}
    (hGlue : ∀ S ⊆ X, ∀ A ⊆ S, P A → Q (S \ A) → R S) : h X R ≤ h X P + h X Q := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hr : R X
    · let fail (p : Finset V → Prop) := fun S => if p S then (0:ℚ) else 1
      have hrdel := E_delete X (fail R)
      have hpdel := E_delete X (fail P)
      have hqdel := E_delete X (fail Q)
      change (∑ v ∈ X, h (X.erase v) R) = (X.card + 1 : ℚ) * h X R - fail R X at hrdel
      change (∑ v ∈ X, h (X.erase v) P) = (X.card + 1 : ℚ) * h X P - fail P X at hpdel
      change (∑ v ∈ X, h (X.erase v) Q) = (X.card + 1 : ℚ) * h X Q - fail Q X at hqdel
      have hle := Finset.sum_le_sum (s := X) (fun v hv => ih (X.erase v) (erase_ssubset hv) (fun S hS => hGlue S (hS.trans (erase_subset _ _))))
      rw [sum_add_distrib, hrdel, hpdel, hqdel] at hle
      have h0 : fail R X = 0 := if_pos hr
      have hp : 0 ≤ fail P X := by dsimp [fail]; split <;> norm_num
      have hq : 0 ≤ fail Q X := by dsimp [fail]; split <;> norm_num
      have hx : 0 < (X.card + 1 : ℚ) := by positivity
      nlinarith
    · have hc : ∀ A ⊆ X, ¬ P A ∨ ¬ Q (X \ A) := fun A hA =>
        by by_contra! h0; exact hr (hGlue X (by rfl) A hA h0.1 h0.2)
      apply le_trans (h_le_one X R)
      unfold h
      rw [← E_compl X (fun S => if Q S then (0:ℚ) else 1), E_add]
      calc _ = E X (fun _ => (1:ℚ)) := (E_const X _).symm
           _ ≤ _ := E_mono fun S hS => by
              rcases hc S hS with hP | hQ <;> split_ifs <;> norm_num at *

lemma sum_piv [DecidableEq V] (X : Finset V) (P : Finset V → Prop) :
    ∑ v ∈ X, (h (X.erase v) P - h (X.erase v) (fun S => P (insert v S))) ≤ 1 := by
  classical
  unfold h
  rw [E_piv X (fun S => if P S then (0:ℚ) else 1)]
  split_ifs <;> norm_num

end
end Erdos548.Kernel11
