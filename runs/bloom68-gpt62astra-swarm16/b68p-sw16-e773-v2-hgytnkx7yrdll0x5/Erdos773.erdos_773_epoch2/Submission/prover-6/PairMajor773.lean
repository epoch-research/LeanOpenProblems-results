import Submission.SplitPhase
import Submission.SymmetricLift
import Submission.MajorScale773

/-! # Pair major comparison on symmetric integer boxes

Restrict only the first coordinate of the relaxed pair mean, to multiples of `m*n`.
The rational approximation is to the carrier *difference*: neither carrier needs to be
major individually. Each atom becomes its original integer atom on this sample, even
when `m = n`. Both means use their own box cardinalities.
-/

namespace Erdos773.SplitMajor

open SplitPhase MajorScale
open scoped ComplexConjugate

variable (l₁ l₂ : Lift) (c₁ c₂ : Coeff) {a : ℤ} {d q M N m n S V : ℕ} {β : ℝ}
  (hD : c₁.D - c₂.D = (a : ℝ)/d + β)
  (hβ : |β| ≤ (M : ℝ)/(N : ℝ)^2)
  (hC₁ : |l₁.betaC c₁| ≤ (M : ℝ)/(N : ℝ)^2) (hC₂ : |l₂.betaC c₂| ≤ (M : ℝ)/(N : ℝ)^2)
  (hA₁ : |l₁.betaA c₁| ≤ (M : ℝ)/N) (hA₂ : |l₂.betaA c₂| ≤ (M : ℝ)/N)
  (hl₁ : 0 < l₁.q) (hl₂ : 0 < l₂.q) (h₁ : l₁.q ∣ q) (h₂ : l₂.q ∣ q) (hd : d ∣ q)
  (hq : 0 < q) (hqM : q ≤ M) (hm : m.Prime) (hn : n.Prime)
  (hmM : M < m) (hnM : M < n) (hm2 : m ≤ 2*M) (hn2 : n ≤ 2*M)
  (hM : 2 ≤ M) (hS : S = 2*M*N) (hV : M*V ≤ 2*N)

include hD hβ hC₁ hC₂ hA₁ hA₂ hl₁ hl₂ h₁ h₂ hd hq hqM hm hn hmM hnM hm2 hn2 hM hS hV

/-- The relaxed `(x,y)` and true `(t,y)` pair means differ by at most `400 M³/N`.
The sampled radius `S/(m*n)` is natural-number division; there is no lower bound on `V`. -/
theorem pairMajor (hN : 0 < N) :
    ‖boxMean S (fun x => boxMean V (fun y => l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y))) -
      boxMean (S/(m*n)) (fun t => boxMean V (fun y =>
        c₁.atom ((m : ℤ)*t) ((n : ℤ)*y) * conj (c₂.atom ((n : ℤ)*t) ((m : ℤ)*y))))‖ ≤
      400*(M : ℝ)^3/N := by
  let F (x y : ℤ) := l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y)
  have hmq := prime_unit hm hmM hq hqM
  have hnq := prime_unit hn hnM hq hqM
  have sample (t : ℤ) : F (((m*n : ℕ) : ℤ)*t) = fun y =>
      c₁.atom ((m : ℤ)*t) ((n : ℤ)*y) * conj (c₂.atom ((n : ℤ)*t) ((m : ℤ)*y)) := by
    funext y
    dsimp only [F]
    rw [← l₁.evalAtom_mul c₁ hl₁ (hnq.coprime_dvd_right h₁) hn.pos ((m : ℤ)*t) y,
      ← l₂.evalAtom_mul c₂ hl₂ (hmq.coprime_dvd_right h₂) hm.pos ((n : ℤ)*t) y]
    simp only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm]
  have hM₀ : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hS' : (S : ℝ) = 2*M*N := by exact_mod_cast hS
  have hNS : (N : ℝ) ≤ S := by
    rw [hS]
    exact_mod_cast (show N ≤ 2*M*N by simpa using Nat.mul_le_mul_right N (by omega : 1 ≤ 2*M))
  have hV' : (V : ℝ) ≤ 2*N/M := (le_div_iff₀ hM₀).mpr (by rw [mul_comm]; exact_mod_cast hV)
  have hmn : ((m*n : ℕ) : ℝ) ≤ 4*(M : ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul hm2 hn2).trans_eq (by ring : (2*M)*(2*M) = 4*M^2)
  let E := 2*Real.pi*(((m*n : ℕ) : ℝ)*q)*(12/(N : ℝ))
  have osc (y : ℤ) (hy : y ∈ box V) : ShortOsc (m*n) q S (fun x => F x y) E := by
    apply shortOsc_of_mul_abs_mul (by positivity) (by positivity)
    intro x hx x' hx' hxx'
    apply (evalAtom_mul_conj_osc l₁ l₂ c₁ c₂ y hD hd h₁ h₂ hxx' hM₀
      (by exact_mod_cast hnM.le) (by exact_mod_cast hmM.le)
      (abs_real_le_of_mem_box hx) (abs_real_le_of_mem_box hx')).trans
    exact mul_le_mul_of_nonneg_left (pair_slope hM₀ hN₀ (Nat.cast_nonneg S) hS'.le
      ((abs_real_le_of_mem_box hy).trans hV') hβ hC₁ hC₂ hA₁ hA₂) (by positivity)
  calc
    _ ≤ liftError (m*n) q S E := by
      simpa only [sample] using symmetric_lift_averaged (m*n) q S V (Nat.mul_pos hm.pos hn.pos)
        hq (hmq.mul_left hnq) F E (fun _ _ _ _ => by simp [F]) osc
    _ ≤ E + 3*((m*n : ℕ) : ℝ)*q/(2*(S : ℝ)+1) := by unfold liftError; gcongr; norm_num
    _ ≤ _ := x_lift_error hM₀.le hN₀ hNS (Nat.cast_nonneg (m*n)) hmn (Nat.cast_nonneg q)
      (by exact_mod_cast hqM) le_rfl

/-- At power heights `N = M^k` with `26 ≤ k`, the pair comparison saves a half power. -/
theorem pairMajor_half_power {k : ℕ} (hNpow : N = M^k) (hk : 26 ≤ k) :
    ‖boxMean S (fun x => boxMean V (fun y => l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y))) -
      boxMean (S/(m*n)) (fun t => boxMean V (fun y =>
        c₁.atom ((m : ℤ)*t) ((n : ℤ)*y) * conj (c₂.atom ((n : ℤ)*t) ((m : ℤ)*y))))‖ ≤
      (N : ℝ)^(-(1 : ℝ)/2) := by
  calc
    _ ≤ 400*(M : ℝ)^3/N := pairMajor l₁ l₂ c₁ c₂ hD hβ hC₁ hC₂ hA₁ hA₂ hl₁ hl₂ h₁ h₂ hd
      hq hqM hm hn hmM hnM hm2 hn2 hM hS hV (hNpow ▸ pow_pos (by omega : 0 < M) k)
    _ ≤ 1000*(M : ℝ)^3/N := by gcongr; norm_num
    _ ≤ _ := by
      rw [show (N : ℝ) = (M : ℝ)^k by exact_mod_cast hNpow]
      exact coarse_le_half_power_pow (by exact_mod_cast hM) hk

end Erdos773.SplitMajor
