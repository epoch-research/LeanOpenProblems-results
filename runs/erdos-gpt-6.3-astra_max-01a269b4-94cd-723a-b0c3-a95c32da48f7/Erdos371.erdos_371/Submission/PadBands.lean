import Submission.PadMeans

/-! Notation for independent bands of auxiliary primes. -/
noncomputable section
namespace ET.Pad
open Finset Real

/-- Probability that the ratio of two conditional samples has no contribution
from any prime in this band. -/
def agree (U : Finset ℕ) := ∏ q ∈ U, (1 - 2*b q)

/-- Cost of forcing a nonzero contribution by a prime in the band. -/
def scatter (U : Finset ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  ∑ q ∈ U, (2/(q:ℝ)) * (F (x + log q) + F (x - log q))

def band (s u : ℝ) := primes (exp (s^2)) (exp (u^2))

def slots (v K : ℝ) : ℕ := ⌈4 * K * v^12⌉₊ + 1

lemma small_safe (v : ℝ) : Safe (small v) := fun _ h ↦
  ⟨prime_of_mem h, ((mem_primes (by have := A_pos; positivity)).mp h).1.1⟩

lemma large_safe {v : ℝ} (hv : 100 ≤ v) : Safe (large v) := by
  have hl : 10*A ≤ exp (v^4) := by
    have h1 : 1 ≤ v := by linarith
    have h2 : 1010 ≤ v^4 := by
      refine le_trans ?_ (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)); nlinarith
    calc
      _ ≤ exp 10 * exp 1000 := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10]) A_pos.le
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  intro p hp
  exact ⟨prime_of_mem hp, hl.trans_lt ((mem_primes (exp_pos _).le).mp hp).1.1⟩

lemma pool_safe {v : ℝ} (hv : 100 ≤ v) : Safe (pool v) := by
  intro q hq
  exact (mem_union.mp hq).elim (small_safe v q) (large_safe hv q)

lemma pool_disjoint {v : ℝ} (hv : 1 ≤ v) : Disjoint (small v) (large v) := by
  apply disjoint_left.mpr
  intro q hqs hql
  have hs : (q:ℝ) ≤ exp v := ((mem_primes (by have := A_pos; positivity)).mp hqs).1.2
  have hl := ((mem_primes (exp_pos _).le).mp hql).1.1
  exact hl.not_ge (hs.trans (exp_le_exp.mpr (le_self_pow₀ hv (by decide))))

end ET.Pad
