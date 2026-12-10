import Submission.Budget

/-! # An overlap budget for induction directly on the number of vertices.

The leading coefficient is allowed to rise a little on moving up one dyadic
level. At a sparse split this pays for duplication of a small separator even
when each duplicate consumes the *full inductive cost*. -/

namespace EGOverlap

open EGBudget

noncomputable def allowance (C s : ℕ) : ℕ := ⌊(C : ℝ) * ((s:ℝ) + credit s)⌋₊

lemma allowance_cast_le (C s : ℕ) : (allowance C s : ℝ) ≤ C * ((s:ℝ) + credit s) :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (add_nonneg (Nat.cast_nonneg _) (credit_nonneg _)))

lemma le_allowance_of_cast {x C s : ℕ} (h : (x:ℝ) ≤ C * ((s:ℝ)+credit s)) : x ≤ allowance C s :=
  Nat.le_floor h

lemma linear_le (C s : ℕ) : C*s ≤ allowance C s := by
  apply le_allowance_of_cast
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
  linarith [credit_nonneg s]

lemma allowance_le_linear (C s : ℕ) : allowance C s ≤ (2*C)*s := by
  have h := allowance_cast_le C s
  have hc : (s:ℝ) + credit s ≤ 2*s := by linarith [credit_le_half s, Nat.cast_nonneg (α := ℝ) s]
  have h' : (allowance C s : ℝ) ≤ (2 * C) * s := by
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) C)]
  exact_mod_cast h'

/-- A large dense part of size `b` is replaced by at most one vertex. Apart
from reusing the inductive decomposition on `r` vertices, the whole step owns
the budget `K*b`. -/
lemma contraction {s b K C r paid : ℕ} (hb : 2 ≤ b) (hr : r+b ≤ s+1)
    (hC : 2*K ≤ C) (hp : paid ≤ K*b) : paid + allowance C r ≤ allowance C s := by
  have h1 : r ≤ s := by omega
  have hcred : credit r ≤ credit s := by
    have h := credit_pack ({()} : Finset Unit) (fun _ ↦ r) (s := s) (by simpa using h1)
    simpa using h
  have hb2 : b ≤ 2*(s-r) := by omega
  have hpay : paid ≤ C * (s-r) := calc
    _ ≤ K*b := hp
    _ ≤ K*(2*(s-r)) := Nat.mul_le_mul_left _ hb2
    _ = (2*K)*(s-r) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hC
  have hpay' : (paid:ℝ) ≤ (C:ℝ)*((s:ℝ)-(r:ℝ)) := by
    rw [← Nat.cast_sub h1]; exact_mod_cast hpay
  apply le_allowance_of_cast
  push_cast
  linarith [allowance_cast_le C r, mul_le_mul_of_nonneg_left hcred (Nat.cast_nonneg (α:=ℝ) C)]

/-- A halving split can spend some overhead on both the overlap `extra` and the
already emitted cycles `paid`. In particular `extra⋅L²≤s/4` and
`paid⋅L²≤s/4` are more than sufficient, for `L=log₂(s)+1`. -/
lemma splitting {I : Type*} (A : Finset I) (sz : I → ℕ) {s C extra paid : ℕ}
    (hs : 4 ≤ s) (hC : 1 ≤ C) (hsum : ∑ i ∈ A, sz i ≤ s + extra)
    (hhalf : ∀ i ∈ A, 2*sz i ≤ s) (hpay : (2*extra+paid) * (level s)^2 ≤ s) :
    paid + ∑ i ∈ A, allowance C (sz i) ≤ allowance C s := by
  apply le_allowance_of_cast
  push_cast
  let slope : ℝ := 1 + rate s - 1/(level s : ℝ)^2
  have slope0 : 0 ≤ slope := by
    have h := rate_add_inv_sq_le (t:=0) hs (by omega)
    have h' := rate_nonneg 0
    dsimp [slope]; linarith
  have slope2 : slope ≤ 2 := by
    have hpos : (0:ℝ) ≤ 1/(level s : ℝ)^2 := by positivity
    dsimp [slope]; linarith [rate_le_half s]
  have hpay' : (2*(extra:ℝ)+(paid:ℝ)) ≤ (s:ℝ)/(level s : ℝ)^2 := by
    have hp : (0:ℝ) < (level s:ℝ)^2 := by positivity [level_pos s]
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast hpay
  have hsum' : (∑ i ∈ A, (sz i : ℝ)) ≤ (s:ℝ)+extra := by exact_mod_cast hsum
  have hslope : ∑ i ∈ A, ((sz i:ℝ)+credit (sz i)) ≤ ((s:ℝ)+extra)*slope := calc
    _ ≤ ∑ i ∈ A, (sz i:ℝ)*slope := by
      apply Finset.sum_le_sum; intro i hi
      unfold credit
      rw [← mul_one_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (sz i))
      dsimp [slope]
      linarith [rate_add_inv_sq_le hs (hhalf i hi)]
    _ = (∑ i ∈ A, (sz i : ℝ)) * slope := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum' slope0
  have hsave : (paid:ℝ) + ((s:ℝ)+extra)*slope ≤ (s:ℝ)+credit s := by
    have h := mul_le_mul_of_nonneg_left slope2 (Nat.cast_nonneg (α:=ℝ) extra)
    have he : (s:ℝ) * slope = s + credit s - s/(level s : ℝ)^2 := by unfold slope credit; ring
    rw [add_mul,he]
    linarith
  have hfloor := Finset.sum_le_sum (s:=A) (fun (i : I) _ ↦ allowance_cast_le C (sz i))
  rw [← Finset.mul_sum] at hfloor
  have hC' : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hcPay : (paid:ℝ) ≤ (C:ℝ)*paid := by simpa using mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg (α:=ℝ) paid)
  have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl (paid:ℝ)) hslope |>.trans hsave) (Nat.cast_nonneg (α:=ℝ) C)
  linarith

end EGOverlap
