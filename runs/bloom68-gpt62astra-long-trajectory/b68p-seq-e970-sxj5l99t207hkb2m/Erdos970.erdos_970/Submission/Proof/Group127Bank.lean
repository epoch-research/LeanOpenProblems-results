import Submission.Proof.Group127Unit
import Submission.Proof.Packet126

/-! # Target normalization and the PNT-free moment price

On the full integer dyad there are exactly `Q` lookups. Every nonzero
physical entry is supported on a true allowed target. Conditioning on the
actual target bank therefore increases the q-absolute mean. The score also
forces `#targets/Q ≥ 6δ`; this, not a prime number theorem, suffices for
`momentBudget` (with one extra power of inverse signal in the width test). -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Packet126 LinePack125 Real Filter
open scoped BigOperators Topology
noncomputable section
variable (F : Family)

def targets {r : ℕ} (g : Key r) := ints g.Q ∩ F.Q

theorem target_prime {g : Key F.r} {q : ℕ} (hq : q ∈ targets F g) : q.Prime := F.banks.targetPrime _ (F.banks.targets (mem_inter.mp hq).2)

theorem zero_off (N b k H p R : ℕ) (g : Key F.r) {q : ℕ} (bad : q ∉ F.Q) : inner F N b k H p R g q = 0 := by
  apply expect_eq_zero; intro u _; unfold entry; rw [if_neg]; intro ok
  exact bad (mem_names.mp ((mask_iff F H g q u).mp ok).2.1).1

/-- All-integer versus genuine-bank score, *with the density factor*. -/
theorem bank_eq (N b k H p R : ℕ) (g : Key F.r) : qscore F N b k H p R g * g.Q =
    ∑ q ∈ targets F g, ‖inner F N b k H p R g q‖ := by
  rw [qscore,expect_eq_sum_div_card,card_ints]; by_cases z : g.Q = 0
  · simp [targets,z,ints]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr z)]
    symm; apply sum_subset inter_subset_left; intro q hq bad; rw [zero_off F _ _ _ _ _ _ g (fun h => bad (mem_inter.mpr ⟨hq,h⟩)),norm_zero]

theorem density {N b k H p R : ℕ} {g : Key F.r} (hg : g ∈ groups F H) (sep : 2*H<p) {s : ℝ}
    (high : s ≤ qscore F N b k H p R g) : s*g.Q ≤ ((targets F g).card:ℝ) := calc
  _ ≤ qscore F N b k H p R g*g.Q := mul_le_mul_of_nonneg_right high (Nat.cast_nonneg _)
  _ = _ := bank_eq ..
  _ ≤ ∑ _ ∈ targets F g, (1:ℝ) := sum_le_sum fun q _ => inner_unit F _ _ _ _ _ _ sep hg q
  _ = _ := by simp

theorem bank_high {N b k H p R : ℕ} {g : Key F.r} {s : ℝ} (sn : 0 ≤ s) (ne : (targets F g).Nonempty)
    (high : s ≤ qscore F N b k H p R g) :
    s ≤ ∑ q ∈ (Bank.uniform (targets F g) ne (fun _ => target_prime F)).Q,
      (((Bank.uniform (targets F g) ne (fun _ => target_prime F)).weight q):ℝ) * ‖inner F N b k H p R g q‖ := by
  simp [Bank.uniform,one_div,← div_eq_inv_mul]; rw [← sum_div]
  rw [le_div_iff₀ (Nat.cast_pos.mpr ne.card_pos),← bank_eq]
  have n : (targets F g).card ≤ g.Q := (card_le_card inter_subset_left).trans_eq (card_ints _)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr n) sn).trans (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg _))

/-- Dyadic moment charge with density obtained directly from (7). `c` is
any positive lower bound for the integer-normalized signal. -/
theorem density_budget {r k j Q U a n : ℕ} {c : ℝ} (hc : 0<c) (hQ : 1<Q) (hj : 2*j ≤ Q) (up : U ≤ Q^a)
    (signal : c*Q ≤ (n:ℝ)) : momentBudget r k j Q U (2*Q) (1/(n:ℝ)) ≤
      2*(j:ℝ)^(2*j*r)*Q/(k:ℝ)^(r*j) + (2/c)*(1+a*(2*j-1):ℕ) := by
  have cp : (0:ℝ)<Q := Nat.cast_pos.mpr (by omega)
  have np := (mul_pos hc cp).trans_le signal
  have hden : (2*Q:ℝ)/n ≤ 2/c := (div_le_div_iff₀ np hc).mpr (by linarith only [signal])
  have D := prime_base_receipts hQ hj up
  unfold momentBudget; push_cast
  calc _ = 2*(j:ℝ)^(2*j*r)*Q/(k:ℝ)^(r*j) + ((2*Q:ℝ)/n)*Nat.log Q (2*j*U^(2*j-1)) := by ring
       _ ≤ _ := by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using add_le_add_right (mul_le_mul hden (Nat.cast_le.mpr D) (Nat.cast_nonneg _) (by positivity)) (2*(j:ℝ)^(2*j*r)*Q/(k:ℝ)^(r*j))

end
end Erdos970.Research.Group127
