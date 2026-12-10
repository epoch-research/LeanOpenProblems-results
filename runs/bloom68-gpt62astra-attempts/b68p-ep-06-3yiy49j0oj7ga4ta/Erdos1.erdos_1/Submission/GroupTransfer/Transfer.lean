import Submission.GroupTransfer.Seeds
import Submission.GroupTransfer.SetBridge
import Submission.GroupTransfer.Estimates

/-!
# Buffered transfer of balanced finite-group rows

The seed and its number of cyclic factors are fixed **before** choosing the
binary padding length. No lower bound conjecture or putative disproof is used.
-/
namespace Erdos1.GroupTransfer
open Finset

variable {m k : ℕ}

/-- Finite, exact certificate: use any bases passing the `SlotBudget` inequalities. -/
theorem set_of_slotBudget (r : ℕ) (q b : Fin k → ℕ) (h : Fin m → Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (H : SlotBudget r q b h) (hsep : ModularSeparated q h) :
    ∃ A : Finset ℕ, IsSumDistinctSet A (∏ j, b j) ∧ A.card = m + k*r := by
  obtain ⟨A, hA, hc⟩ := (bufferedRow_free q b h hq H hsep).exists_set (bufferedRow_bounds q b h hq H)
  exact ⟨A, hA, by simpa using hc⟩

theorem cyclic_transfer (r : ℕ) (q : Fin k → ℕ) (h : Fin m → Fin k → ℕ)
    (hq : ∀ j, 0 < q j) (hv : ∀ i j, h i j < q j) (hsep : ModularSeparated q h) :
    ∃ A : Finset ℕ, IsSumDistinctSet A ((∏ j, q j)*(2^r + m)^k) ∧ A.card = m + k*r := by
  simpa [prod_mul_distrib] using
    set_of_slotBudget r q _ h hq (paddedBudget r q h hq hv) hsep

/-- Every dyadic padding length works. The number of added bits is `k*r`, not `m*r`. -/
theorem group_transfer {G : Type*} [AddCommGroup G] [Fintype G] (g : Fin m → G) (hg : NoBalanced g) :
    ∃ k : ℕ, 2^k ≤ Fintype.card G ∧ ∀ r : ℕ, ∃ A : Finset ℕ,
      IsSumDistinctSet A (Fintype.card G * (2^r + m)^k) ∧ A.card = m + k*r := by
  classical
  obtain ⟨k, q, hq, ⟨E⟩⟩ := cyclic_coordinates G
  let (j : Fin k) : NeZero (q j) := ⟨(hq j).ne_zero⟩
  have hc : Fintype.card G = ∏ j, q j := by
    simpa only [Fintype.card_pi, ZMod.card] using Fintype.card_congr E.toEquiv
  rw [hc]
  have hp (j) : 0 < q j := zero_lt_one.trans (hq j)
  have hk : (∏ _ : Fin k, 2) ≤ ∏ j, q j := prod_le_prod' (fun j _ => hq j)
  refine ⟨k, by simpa using hk, fun r => ?_⟩
  exact cyclic_transfer r q _ hp (fun i j => (E (g i) j).val_lt) (modularSeparated_val g hg q hp E)

/-- An arbitrarily small relative overhead for *each* seed (choose r afterwards). -/
theorem group_transfer_ratio {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin m → G) (hg : NoBalanced g) (η : ℝ) (hη : 0 < η) :
    ∃ (N : ℕ) (A : Finset ℕ), IsSumDistinctSet A N ∧ N ≠ 0 ∧ m ≤ A.card ∧
      (N:ℝ)/2^A.card < ((Fintype.card G : ℝ)/2^m)*(1+η) := by
  obtain ⟨k, _, H⟩ := group_transfer g hg
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ((k:ℝ)*m*(1+η)/η) (one_lt_two : (1:ℝ) < 2)
  obtain ⟨A, hA, hc⟩ := H r
  have hG : 0 < Fintype.card G := Fintype.card_pos
  refine ⟨_, A, hA, by positivity, by omega, ?_⟩
  rw [hc, ceiling_ratio]
  exact mul_lt_mul_of_pos_left (overhead_lt m k r η hη hr) (by positivity)

universe u

/-- This is a hypothesis, not an existence assertion proved in this module. -/
def ArbitrarilySmallSeeds : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ (m : ℕ) (G : Type u) (_ : AddCommGroup G) (_ : Fintype G) (g : Fin m → G),
    NoBalanced g ∧ (Fintype.card G : ℝ)/2^m < δ

/-- Vanishing-ratio balanced group seeds imply vanishing-ratio nonempty positive integer DSS sets. -/
theorem vanishing_transfer (seeds : ArbitrarilySmallSeeds.{u}) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Finset ℕ), IsSumDistinctSet A N ∧ N ≠ 0 ∧ A.Nonempty ∧ (N:ℝ)/2^A.card < ε := by
  obtain ⟨m, G, ag, fg, g, hg, hs⟩ := seeds (min (ε/2) 1) (lt_min (by positivity) zero_lt_one)
  obtain ⟨N, A, hA, hN, hc, hr⟩ := group_transfer_ratio g hg 1 zero_lt_one
  have hm : m ≠ 0 := by
    intro hz
    have hlt := hs.trans_le (min_le_right _ _)
    rw [hz, pow_zero, div_one] at hlt
    have hp := Fintype.card_pos (α := G)
    exact (not_le_of_gt hlt) (by exact_mod_cast hp)
  refine ⟨N, A, hA, hN, card_pos.mp (by omega), ?_⟩
  have hlt := hs.trans_le (min_le_left _ _)
  linarith

end Erdos1.GroupTransfer
