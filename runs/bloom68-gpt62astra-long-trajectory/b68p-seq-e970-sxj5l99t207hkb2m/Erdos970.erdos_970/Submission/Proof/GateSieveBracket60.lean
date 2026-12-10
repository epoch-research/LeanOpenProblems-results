import Submission.Proof.GateDefs60
import Submission.Proof.BrunDefs

/-! Bonferroni bracketing for arbitrary masks on a single finite observation set. -/
namespace Erdos970.Research.Gate60.SieveAux
open Finset
open Brun (cut)
noncomputable section
open scoped Classical

variable {α : Type*}

/-- A row is a whole observation set, restricted to a joint hit. -/
def row (T : Finset α) (H : ℕ → α → Prop) (A : Finset ℕ) : Finset α :=
  T.filter fun x => ∀ p ∈ A, H p x

theorem joint_row (T : Finset α) (H : ℕ → α → Prop) (A B : Finset ℕ) :
    joint (row T H A) H B = joint T H (A ∪ B) := by
  unfold joint
  congr 1
  ext x
  simp only [row, mem_filter, forall_mem_union, and_assoc]

theorem joint_clean (T : Finset α) (H : ℕ → α → Prop) (s A : Finset ℕ) :
    joint (clean T H s) H A = (clean (row T H A) H s).card := by
  unfold joint
  congr 1
  ext x
  simp only [row, clean, mem_filter]
  tauto

theorem clean_union (T : Finset α) (H : ℕ → α → Prop) (s P : Finset ℕ) :
    clean T H (s ∪ P) = clean (clean T H s) H P := by
  ext x
  simp only [clean, mem_filter, forall_mem_union, and_assoc]

private def hits (H : ℕ → α → Prop) (P : Finset ℕ) (x : α) := P.filter fun p => H p x

private def cutWeight (L : Finset ℕ) (u : ℕ) : ℝ :=
  ∑ A ∈ cut L u, (-1 : ℝ) ^ A.card

private theorem cutWeight_succ {L : Finset ℕ} {n : ℕ} (hL : L.card = n + 1) (u : ℕ) :
    cutWeight L u = (-1 : ℝ) ^ u * n.choose u := by
  calc
    cutWeight L u = ∑ k ∈ range (u + 1), (-1 : ℝ) ^ k * (n + 1).choose k := by
      simpa only [cutWeight, cut, mem_range_succ_iff, ← powersetCard_eq_filter,
        sum_const, card_powersetCard, nsmul_eq_mul', hL] using
        (sum_fiberwise_eq_sum_filter' L.powerset (range (u + 1)) card (fun k => (-1 : ℝ) ^ k)).symm
    _ = _ := by exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := u))

private theorem cutWeight_bracket (L : Finset ℕ) (t : ℕ) :
    cutWeight L (2*t+1) ≤ (if L = ∅ then 1 else 0) ∧
      (if L = ∅ then 1 else 0) ≤ cutWeight L (2*t) := by
  cases h : L.card with
  | zero => simp [card_eq_zero.mp h, cutWeight, cut, sum_filter]
  | succ n =>
    have hne : L ≠ ∅ := fun he => by simp [he] at h
    rw [if_neg hne, cutWeight_succ h, cutWeight_succ h, pow_succ, (even_two_mul t).neg_one_pow]
    simp

private theorem alt_eq (T : Finset α) (H : ℕ → α → Prop) (P : Finset ℕ) (u : ℕ) :
    (∑ A ∈ cut P u, (-1 : ℝ) ^ A.card * (joint T H A : ℝ)) =
      ∑ x ∈ T, cutWeight (hits H P x) u := by
  calc
    _ = ∑ A ∈ cut P u, ∑ x ∈ T, if A ⊆ hits H P x then (-1 : ℝ) ^ A.card else 0 := by
      refine sum_congr rfl fun A hA => ?_
      have hAP := mem_powerset.mp (mem_filter.mp hA).1
      simp only [joint, natCast_card_filter, mul_sum, mul_ite, mul_one, mul_zero]
      refine sum_congr rfl fun x _ => ?_
      have hiff : (∀ p ∈ A, H p x) ↔ A ⊆ hits H P x :=
        ⟨fun h p hp => mem_filter.mpr ⟨hAP hp, h p hp⟩, fun h p hp => (mem_filter.mp (h hp)).2⟩
      simp only [hiff]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have heq : (cut P u).filter (fun A => A ⊆ hits H P x) = cut (hits H P x) u := by
        ext A
        simp only [cut, mem_filter, mem_powerset]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun ⟨h, hc⟩ => ⟨⟨h.trans (filter_subset _ _), hc⟩, h⟩⟩
      rw [cutWeight, ← heq, sum_filter]

/-- Odd and even alternating joint counts enclose the number passing all masks. -/
theorem bracket (T : Finset α) (H : ℕ → α → Prop) (P : Finset ℕ) (t : ℕ) :
    (∑ A ∈ cut P (2*t+1), (-1 : ℝ) ^ A.card * (joint T H A : ℝ)) ≤ (clean T H P).card ∧
    ((clean T H P).card : ℝ) ≤ ∑ A ∈ cut P (2*t), (-1 : ℝ) ^ A.card * (joint T H A : ℝ) := by
  have heq : ((clean T H P).card : ℝ) = ∑ x ∈ T, if hits H P x = ∅ then 1 else 0 := by
    simp only [clean, natCast_card_filter, hits, filter_eq_empty_iff]
  simp only [alt_eq, heq]
  exact ⟨sum_le_sum fun x _ => (cutWeight_bracket (hits H P x) t).1,
    sum_le_sum fun x _ => (cutWeight_bracket (hits H P x) t).2⟩

end
end Erdos970.Research.Gate60.SieveAux
