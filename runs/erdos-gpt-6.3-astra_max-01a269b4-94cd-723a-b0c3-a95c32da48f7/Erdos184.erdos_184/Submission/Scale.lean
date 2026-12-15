import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
We use integer scales throughout the packing arguments, rounding parameters
between consecutive fixed powers only for sufficiently large inputs.
-/
namespace EG
open Filter

lemma pow_scale (a Q : ℕ) : ∃ N, ∀ n : ℕ, N ≤ n →
    ∃ q : ℕ, Q ≤ q ∧ q ^ a ≤ n ∧ n ≤ q ^ (a+1) := by
  refine ⟨(Q + 2^a + 1) ^ (a+1), ?_⟩
  intro n hn
  have ex : ∃ q : ℕ, n ≤ q ^ (a+1) := ⟨n,Nat.le_self_pow (Nat.succ_ne_zero _) _⟩
  let q := Nat.find ex
  have hq : n ≤ q ^ (a+1) := Nat.find_spec ex
  have hbig := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero _)).mp (hn.trans hq)
  have hp : 1 ≤ 2^a := Nat.one_le_two_pow
  have h : (q-1) ^ (a+1) < n := lt_of_not_ge (Nat.find_min ex (show q-1 < q by omega))
  refine ⟨q, by omega, ?_, hq⟩
  calc
    _ ≤ (2 * (q - 1))^a := Nat.pow_le_pow_left (by omega) _
    _ = 2^a * (q-1)^a := Nat.mul_pow ..
    _ ≤ (q-1) * (q-1)^a := Nat.mul_le_mul_right _ (by omega)
    _ ≤ n := by rw [Nat.pow_succ'] at h; exact h.le

lemma poly_small (a : ℕ) : ∃ Q, ∀ q : ℕ, Q ≤ q → q^a ≤ 2^q := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp h
  refine ⟨Q, ?_⟩
  intro q hq
  have t : (q:ℝ)^a / 2^q < 1 := hQ q hq
  rw [div_lt_iff₀ (by positivity), one_mul] at t
  exact_mod_cast t.le

lemma pow_pad {t c a b : ℕ} (ht : 0 < t) (hc : c ≤ t) (hab : a < b) :
    c * t^a ≤ t^b := by
  exact (Nat.mul_le_mul_right (t^a) hc).trans (by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right ht hab)

lemma pow_pad_lt {t c a b : ℕ} (hc : c < t) (hab : a < b) : c * t^a < t^b := by
  have ht : 0 < t := by omega
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos ht))
    (by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right ht hab)

end EG
