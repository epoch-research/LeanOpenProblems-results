import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Standalone prime supply for the ordered square-trade chart. `primes` is
definitional with `E773.palette`; no project-specific theorem is imported. -/
noncomputable section
open Filter Finset Real
namespace E773.PrimeSupply

def primes (Y : ℕ) : Finset ℕ := (Icc 0 Y).filter (fun p => p.Prime ∧ Y ≤ 2*p)

private lemma cover (n : ℕ) : (2*n).primeCounting ≤ n.primeCounting + (primes (2*n)).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply (Finset.card_le_card (t := n.primesLE ∪ primes (2*n)) ?_).trans (Finset.card_union_le ..)
  intro p hp
  have ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
  apply Finset.mem_union.mpr
  by_cases hh : p ≤ n
  · exact Or.inl (Nat.mem_primesLE.mpr ⟨hh,hp'⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, hp', by omega⟩)

private lemma cover_real (k n : ℕ) : (((2*k*n).primeCounting : ℕ) : ℝ) ≤
    ((k*n).primeCounting : ℝ) + ((primes (2*k*n)).card : ℝ) := by
  exact_mod_cast (by simpa only [Nat.mul_assoc] using cover (k*n) :
      (2*k*n).primeCounting ≤ (k*n).primeCounting + (primes (2*k*n)).card)

/-- Every sufficiently large scale n has a prime-rich (closed) dyad with
endpoint in [n,32n]. No prime number theorem or unproved estimate. -/
theorem eventually_dyad : ∀ᶠ n : ℕ in atTop, ∃ Y : ℕ, n ≤ Y ∧ Y ≤ 32*n ∧
    (Y:ℝ) ≤ 64 * Real.log (Y:ℝ) * ((primes Y).card : ℝ) := by
  have hup := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  filter_upwards [eventually_ge_atTop 64, hup] with n hn hu
  simp only [Nat.floor_natCast] at hu
  have hnR : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnP : 0 < (n:ℝ) := by linarith
  have hL : 0 < log (n:ℝ) := Real.log_pos (by linarith)
  have h32 : 0 < log (32*(n:ℝ)) := Real.log_pos (by linarith)
  have lo := Chebyshev.pi_ge (32*n)
  push_cast at lo
  have lo' := (div_le_iff₀ h32).mp lo
  have hu' := (le_div_iff₀ hL).mp hu
  have hlog : log ((32:ℝ)*n+1) ≤ 2*n := calc
    _ ≤ log (64*(n:ℝ)) := Real.log_le_log (by linarith) (by linarith)
    _ = log 64 + log (n:ℝ) := Real.log_mul (by norm_num) hnP.ne'
    _ ≤ 2*n := by linarith [Real.log_le_sub_one_of_pos (x := 64) (by norm_num), Real.log_le_self hnP.le]
  have hlog32 : log (32*(n:ℝ)) ≤ 2*log (n:ℝ) := by
    rw [Real.log_mul (by norm_num : (32:ℝ)≠0) hnP.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<32) (show (32:ℝ)≤n by linarith)]
  have low : 7*n ≤ ((32*n).primeCounting : ℝ) * log (n:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog32 ((Nat.cast_nonneg (32*n).primeCounting): (0:ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ log 2 by linarith [Real.log_two_gt_d9]) hnP.le
    linarith
  have hi : (n.primeCounting:ℝ) * log (n:ℝ) ≤ 4*n := by
    have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (x:=4) (by norm_num)) hnP.le
    linarith
  by_contra! bad
  have small (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 32) :
      ((primes (k*n)).card : ℝ) * log (n:ℝ) < n/2 := by
    have hkn : n ≤ k*n := by simpa using (Nat.mul_le_mul_right n hk)
    have hk32 := Nat.mul_le_mul_right n hk'
    have hbad := bad (k*n) hkn hk32
    have l := Real.log_le_log hnP (show (n:ℝ) ≤ (k*n:ℕ) by exact_mod_cast hkn)
    have lp := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) (primes (k*n)).card)
    have upper : ((k*n:ℕ):ℝ) ≤ 32*n := by exact_mod_cast hk32
    linarith
  have step (k : ℕ) (hk : 1≤2*k) (hk' : 2*k≤32) :
      ((2*k*n).primeCounting : ℝ)*log (n:ℝ) < ((k*n).primeCounting:ℝ)*log (n:ℝ) + n/2 := by
    have ss := small (2*k) hk hk'
    have cc := mul_le_mul_of_nonneg_right (cover_real k n) hL.le
    linarith
  have h1 := step 1 (by decide) (by decide)
  have h2 := step 2 (by decide) (by decide)
  have h4 := step 4 (by decide) (by decide)
  have h8 := step 8 (by decide) (by decide)
  have h16 := step 16 (by decide) (by decide)
  norm_num1 at h1 h2 h4 h8 h16
  simp only [one_mul] at h1
  linarith

theorem cofinal_dyad (L : ℕ) : ∃ Y : ℕ, L ≤ Y ∧
    (Y:ℝ) ≤ 64 * Real.log (Y:ℝ) * ((primes Y).card : ℝ) := by
  obtain ⟨n,hn,hn'⟩ := (eventually_dyad.and (eventually_ge_atTop L)).exists
  obtain ⟨Y,h,nY,pY⟩ := hn
  exact ⟨Y, hn'.trans h, pY⟩

/-- For EVERY fixed subpower budget, eventually every scale is within a
factor 32 of a dyad satisfying that budget. -/
theorem eventually_rich_pow {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ Y : ℕ, n ≤ Y ∧ Y ≤ 32*n ∧ (Y:ℝ) ^ (1-ε) ≤ ((primes Y).card:ℝ) := by
  have hL := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop hε).bound (c := 1/64) (by norm_num))
  obtain ⟨k,hk⟩ := hL.exists_forall_of_atTop
  filter_upwards [eventually_dyad, eventually_ge_atTop k, eventually_ge_atTop 2]
    with n ⟨Y,hnY,hu,hp⟩ hkn hn2
  refine ⟨Y, hnY, hu, ?_⟩
  have hY : 2 ≤ (Y:ℝ) := by exact_mod_cast hn2.trans hnY
  have hYP : 0 < (Y:ℝ) := by linarith
  have h := hk Y (hkn.trans hnY)
  simp only [Real.norm_of_nonneg (Real.log_nonneg (by linarith : (1:ℝ) ≤ Y)),
    Real.norm_of_nonneg (Real.rpow_nonneg hYP.le ε)] at h
  rw [Real.rpow_sub hYP, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hYP ε)]
  have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (primes Y).card)
  linarith

theorem frequently_rich_log : ∃ᶠ Y : ℕ in atTop,
    (Y:ℝ) ≤ 64 * Real.log (Y:ℝ) * ((primes Y).card:ℝ) :=
  frequently_atTop.mpr cofinal_dyad

end E773.PrimeSupply
#print axioms E773.PrimeSupply.eventually_dyad
#print axioms E773.PrimeSupply.cofinal_dyad
#print axioms E773.PrimeSupply.eventually_rich_pow
#print axioms E773.PrimeSupply.frequently_rich_log
