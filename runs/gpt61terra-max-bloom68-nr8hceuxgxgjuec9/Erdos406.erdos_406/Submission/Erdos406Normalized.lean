import Submission.Erdos406SparseExponents
import Submission.Erdos406SparseCertificates

/-!
# Stabilized normalized three-adic quotients

A finite modular table can constrain infinitely many exponents if an independent
algebraic induction reduces every sufficiently large valuation to that table.
This file proves the necessary uniform stabilization without postulating any
three-adic analytic result or trusting a native evaluator.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace Erdos406Normalized

open Erdos406Partial Erdos406PrefixCount Erdos406Progressions
open Erdos406SparseExponents Erdos406SparseCertificates

/-- The exact normalized quotient of `4^(3^v)-1` by `3^(v+1)`.
The recursion is used symbolically; large values need never be evaluated. -/
def Q : ℕ → ℕ
  | 0 => 1
  | v+1 => Q v + 3^(v+1)*(Q v)^2 + 3^(2*v+1)*(Q v)^3

lemma Q_power_form (v : ℕ) : 4^(3^v) = 1 + 3^(v+1)*Q v := by
  induction v with
  | zero => norm_num [Q]
  | succ v ih =>
    have hp : 4^(3^(v+1)) = (4^(3^v))^3 := by
      rw [pow_succ, pow_mul]
    have h1 : 3^(v+1) = 3^v*3 := by rw [pow_succ]
    have h2 : 3^(v+2) = 3^v*9 := by rw [pow_add]; norm_num
    have h3 : 3^(2*v+1) = (3^v)^2*3 := by
      rw [show 2*v+1 = v*2+1 by omega, pow_succ, pow_mul]
    change 4^(3^(v+1)) = 1 + 3^(v+2)*Q (v+1)
    rw [hp, ih, Q, h1, h2, h3]
    ring

/-- Linearization in the exponent, with an exact multiple as the error. -/
lemma Q_power_multiple (v u : ℕ) :
    ∃ t : ℕ, 4^(3^v*u) =
      1 + 3^(v+1)*(Q v*u + 3^(v+1)*t) := by
  induction u with
  | zero => refine ⟨0, ?_⟩; simp
  | succ u ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + (Q v)^2*u + 3^(v+1)*t*Q v, ?_⟩
    rw [show 3^v*(u+1) = 3^v*u + 3^v by ring, pow_add, ht, Q_power_form]
    ring

lemma Q_next_modEq (R v : ℕ) (h : R ≤ v+1) :
    Q (v+1) ≡ Q v [MOD 3^R] := by
  have h1 : 3^R ∣ 3^(v+1) := Nat.pow_dvd_pow 3 h
  have h2 : 3^R ∣ 3^(2*v+1) := Nat.pow_dvd_pow 3 (by omega)
  have hd : 3^R ∣ 3^(v+1)*(Q v)^2 + 3^(2*v+1)*(Q v)^3 :=
    dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  simp only [Q, add_assoc]
  exact Nat.add_modEq_left_iff.mpr hd

/-- From valuation `R-1` onward the normalized quotient is fixed modulo `3^R`. -/
theorem Q_stable (R start v : ℕ) (hs : R ≤ start+1) (hv : start ≤ v) :
    Q v ≡ Q start [MOD 3^R] := by
  induction v, hv using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ v hv ih => exact (Q_next_modEq R v (by omega)).trans ih

lemma three_pow_gt_one (v : ℕ) : 1 < 3^(v+1) := by
  have h := Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ v+1 by omega)
  norm_num at h
  omega

/-- If the fixed offset is shorter than the valuation, the leading quotient is
linear in `u` modulo `3^R`. -/
theorem normalized_quotient (v u a R : ℕ) (hR : R ≤ v+1)
    (ha : 4^a < 3^(v+1)) :
    (4^(a + 3^v*u) / 3^(v+1)) % 3^R =
      (4^a * (Q v*u)) % 3^R := by
  obtain ⟨t, ht⟩ := Q_power_multiple v u
  have hA : 0 < 3^(v+1) := pow_pos (by decide) _
  have hdiv : 3^R ∣ 3^(v+1) := Nat.pow_dvd_pow 3 hR
  have heq : 4^(a + 3^v*u) =
      4^a + 3^(v+1)*(4^a*(Q v*u + 3^(v+1)*t)) := by
    rw [pow_add, ht]
    ring
  rw [heq, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt ha, zero_add]
  have heq' : 4^a * (Q v*u + 3^(v+1)*t) =
      4^a*(Q v*u) + 3^(v+1)*(4^a*t) := by ring
  rw [heq']
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hdiv _)

/-- The symbolic quotient reduces to efficient modular exponentiation. -/
lemma Q_mod_powMod (v R : ℕ) :
    Q v % 3^R = GKPCarry.powMod 4 (3^v) (3^(v+1+R)) / 3^(v+1) := by
  rw [GKPCarry.powMod_eq_pow_mod, pow_add, Nat.mod_mul_right_div_self,
    Q_power_form, Nat.add_mul_div_left _ _ (pow_pos (by decide) _),
    Nat.div_eq_of_lt (three_pow_gt_one v), zero_add]

lemma Q14_checked : Q 14 % 3^15 = 5769970 := by
  rw [Q_mod_powMod]
  exact normalized_modulus_15

lemma Q7_checked : Q 7 % 3^8 = 2851 := by
  rw [Q_mod_powMod]
  exact normalized_modulus_8

/-- A uniform, kernel-certified unbounded-tail reduction for the unshifted case. -/
theorem high_normalized (v u : ℕ) (hv : 14 ≤ v) :
    (4^(3^v*u) / 3^(v+1)) % 3^15 = (5769970*u) % 3^15 := by
  have h := normalized_quotient v u 0 15 (by omega) (by simpa using three_pow_gt_one v)
  have hstable := Q_stable 15 14 v (by omega) hv
  have hconst : Q 14 ≡ 5769970 [MOD 3^15] := by
    change Q 14 % 3^15 = 5769970 % 3^15
    rw [Q14_checked]
    decide
  have hm := (hstable.trans hconst).mul_right u
  simp only [pow_zero, one_mul, zero_add] at h
  exact h.trans hm

/-- A uniform, kernel-certified unbounded-tail reduction for the offset-one case. -/
theorem high_shifted_normalized (v u : ℕ) (hv : 7 ≤ v) :
    (4^(1 + 3^v*u) / 3^(v+1)) % 3^8 = (4*2851*u) % 3^8 := by
  have hsmall : 4^1 < 3^(v+1) := by
    have h := Nat.pow_le_pow_right (n := 3) (by decide) (show 2 ≤ v+1 by omega)
    norm_num at h ⊢
    omega
  have h := normalized_quotient v u 1 8 (by omega) hsmall
  have hstable := Q_stable 8 7 v (by omega) hv
  have hconst : Q 7 ≡ 2851 [MOD 3^8] := by
    change Q 7 % 3^8 = 2851 % 3^8
    rw [Q7_checked]
    decide
  have hm := ((hstable.trans hconst).mul_right u).mul_left 4
  simp only [pow_one] at h
  calc
    _ = (4*(Q v*u)) % 3^8 := h
    _ = (4*(2851*u)) % 3^8 := hm
    _ = _ := by rw [mul_assoc]

#print axioms Q_power_form
#print axioms Q_stable
#print axioms high_normalized
#print axioms high_shifted_normalized

end Erdos406Normalized
