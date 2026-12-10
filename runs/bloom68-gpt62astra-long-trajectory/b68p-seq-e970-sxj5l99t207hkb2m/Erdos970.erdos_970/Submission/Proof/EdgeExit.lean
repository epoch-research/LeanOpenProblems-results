import Submission.Proof.EdgeModel
import Submission.Proof.EdgeDiscrete
import Submission.Proof.EdgeBoundary
import Submission.Proof.SharpCap
import Submission.Proof.EdgeExitGeometry

/-! # One-sided comparison at strict Buchstab exits

`Model.gap` is the actual count minus the model count. The exit charge is
`-σ * Model.gap σ ...`: model minus actual for even, actual minus model
for odd. Neither comparison bounds the absolute gap. The conductor of the
actual row changes to `d*p`; the model uses the child's sign at length `T/p`.

`exit_gap_le` bounds one such charge by `exitPointConst * exitBudget h (T/p)`.
`exit_sum_le` bounds their sum on **any subset** of `exitChildren T V s` by
`exitSumConst * exitBudget h T`. Both constants are absolute.
-/

namespace Erdos970.Research.Brun.Edge
open Finset Real
noncomputable section

/-- The model count uses exactly the positive, floored target set in the
boundary estimates, not a sum on a rounded child interval. -/
theorem Model.sifted_eq_targets (σ h t : ℝ) (P : Finset ℕ) :
    Model.sifted σ h t P = ∑ n ∈ Boundary.targets P h t, Parity.parityWeight σ h t n := by
  simp [Model.sifted, Model.rowMass, Model.sites, Model.supportEnd, Boundary.targets]

/-- Oriented first-hit identity: it is precisely the *opposite-sign* child's
`-(-σ) * gap (-σ)` that adds to the seed charge in a parent's upper bound. -/
theorem Model.oriented_gap_buchstab {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hc : ∀ p ∈ P, d.Coprime p) (r : ℕ) (a : ℤ) (m : ℕ) (σ h T : ℝ) :
    -σ * Model.gap σ h T P d a m = -σ * Model.gap σ h T (P.filter (· ≤ r)) d a m +
      ∑ p ∈ P.filter (r < ·), -(-σ) * Model.gap (-σ) h (T/p) (P.filter (· < p)) (d*p) a m := by
  rw [neg_neg, ← mul_sum, ← Model.gap_buchstab hP hc r a m σ h T]
  ring

/-- The common allowance in length units; the width is not reset on a child. -/
def exitBudget (h t : ℝ) : ℝ := (h+1) * secondaryUnit t + (1/h) * primaryUnit t

theorem exitBudget_nonneg {h t : ℝ} (hh : 0 < h) (ht : 1 < t) : 0 ≤ exitBudget h t := by
  have ht₀ := zero_lt_one.trans ht
  have hL := log_pos ht
  unfold exitBudget secondaryUnit primaryUnit
  positivity

/-- Absolute pointwise constant, independent of the sign, conductor, phase and width. -/
def exitPointConst : ℝ := 16 * (4 + primeReciprocalConst)^2

theorem exitPointConst_pos : 0 < exitPointConst := by
  unfold exitPointConst
  positivity [primeReciprocalConst_pos]

/-- Both orientations before taking a common constant. Even uses **only**
nonnegativity of the actual count. Odd uses the sharp row cap with its own
exact length `t`; the leading `2*t/log t` cancels the odd lower benchmark. -/
theorem oversieved_gap_bounds {h t : ℝ} {p d' m : ℕ} {a : ℤ} (hp : p.Prime)
    (hsq : sqrt t < p) (hpt : (p : ℝ) ≤ t) (hd : 0 < d')
    (hc : ∀ q ∈ Nat.primesBelow p, d'.Coprime q) (hlen : (m : ℝ) / d' = t)
    (hh : 0 < h) (hw : 6*h ≤ log t) :
    -Model.gap 1 h t (Nat.primesBelow p) d' a m ≤
      exitPointConst * (h * secondaryUnit t + (1/h) * primaryUnit t) ∧
    Model.gap (-1) h t (Nat.primesBelow p) d' a m ≤
      (3*h+256) * secondaryUnit t + (2*primeReciprocalConst) * (1/h) * primaryUnit t := by
  have hb := Boundary.oversieved_exit_bounds hp hh hsq.le hpt hw
  constructor
  · rw [Model.gap, Model.sifted_eq_targets, neg_sub]
    have hcount : 0 ≤ ((liv (Nat.primesBelow p) d' a m).card : ℝ) := Nat.cast_nonneg _
    refine ((sub_le_self _ hcount).trans hb.2.2).trans_eq ?_
    unfold exitPointConst secondaryUnit primaryUnit
    ring
  · have ht := (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ)).trans_le hpt
    have hcap := Sharp.sharp_row_cap (fun q hq => (Nat.mem_primesBelow.mp hq).2) ht
      (primesLE_floor_sqrt_subset_primesBelow hsq) hd hc a m
    rw [hlen] at hcap
    rw [Model.gap, Model.sifted_eq_targets]
    refine (sub_le_sub hcap hb.1).trans_eq ?_
    unfold secondaryUnit primaryUnit
    ring

/-- In the signed form used when propagating gaps, with arbitrary actual
conductor `d'` and real child length. The sign is the *child's* sign. -/
theorem oversieved_signed_gap_le {σ h t : ℝ} {p d' m : ℕ} {a : ℤ} (hp : p.Prime)
    (hsq : sqrt t < p) (hpt : (p : ℝ) ≤ t) (hd : 0 < d')
    (hc : ∀ q ∈ Nat.primesBelow p, d'.Coprime q) (hlen : (m : ℝ) / d' = t)
    (hh : 1 ≤ h) (hw : 6*h ≤ log t) (hσ : σ = 1 ∨ σ = -1) :
    -σ * Model.gap σ h t (Nat.primesBelow p) d' a m ≤ exitPointConst * exitBudget h t := by
  have hh₀ := zero_lt_one.trans_le hh
  have ht := (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ)).trans_le hpt
  have ht₀ := zero_lt_one.trans ht
  have hF : 0 ≤ secondaryUnit t := div_nonneg ht₀.le (sq_nonneg _)
  have hG : 0 ≤ primaryUnit t := div_nonneg ht₀.le (log_pos ht).le
  have hbounds := oversieved_gap_bounds (a := a) hp hsq hpt hd hc hlen hh₀ hw
  rcases hσ with rfl | rfl
  · rw [neg_one_mul]
    refine hbounds.1.trans (mul_le_mul_of_nonneg_left ?_ exitPointConst_pos.le)
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hF) le_rfl
  · rw [neg_neg, one_mul]
    have hC := primeReciprocalConst_pos
    have h256 : 256 ≤ exitPointConst := by
      unfold exitPointConst; nlinarith only [hC, sq_nonneg primeReciprocalConst]
    have h2C : 2*primeReciprocalConst ≤ exitPointConst := by
      unfold exitPointConst; nlinarith only [hC, sq_nonneg primeReciprocalConst]
    have hcoeff : 3*h+256 ≤ exitPointConst*(h+1) := by
      rw [mul_add, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h256]) hh₀.le) h256
    refine hbounds.2.trans ?_
    rw [exitBudget, mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hcoeff hF)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2C (one_div_pos.mpr hh₀).le) hG)

/-- A pointwise exit estimate on the inherited child row. The length equality
is at the child; `Model.child_length` obtains it from a parent length equality. -/
theorem exit_gap_le {σ h T V s : ℝ} {p d m : ℕ} {a : ℤ}
    (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V) (hp : p ∈ edgeChildren T V s)
    (hv : childParam T p < 2) (hd : 0 < d) (hc : ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q)
    (hlen : (m : ℝ) / (d*p : ℕ) = T/p) (hh : 1 ≤ h) (hw : 6*h ≤ log (T/p))
    (hσ : σ = 1 ∨ σ = -1) :
    -σ * Model.gap σ h (T/p) (Nat.primesBelow p) (d*p) a m ≤ exitPointConst * exitBudget h (T/p) := by
  have hprime := (mem_edgeChildren.mp hp).1
  exact oversieved_signed_gap_le hprime (sqrt_child_length_lt_prime hT hprime hv)
    (prime_le_child_length hT hprime (one_le_childParam_of_mem_edgeChildren hT hs hsV hp))
    (Nat.mul_pos hd hprime.pos) hc hlen hh hw hσ

/- Total charge for an arbitrary subset of the exits. -/

/-- Transport the two terms with the *same* width on parent and child. -/
theorem exitBudget_child_le {h T : ℝ} {p : ℕ} (hh : 0 < h) (hT : 1 < T) (hp : p.Prime)
    (hv : 1 ≤ childParam T p) : exitBudget h (T/p) ≤ (4 / (p : ℝ)) * exitBudget h T := by
  have hT₀ := zero_lt_one.trans hT
  have hL := log_pos hT
  have hF : 0 < secondaryUnit T := div_pos hT₀ (sq_pos_of_pos hL)
  have hG : 0 < primaryUnit T := div_pos hT₀ hL
  obtain ⟨hsec, hpri⟩ := exit_unit_ratios_le hT hp hv
  calc _ ≤ (h+1) * (4/p * secondaryUnit T) + (1/h) * (4/p * primaryUnit T) :=
           add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ hF).mp hsec) (by positivity))
             (mul_le_mul_of_nonneg_left ((div_le_iff₀ hG).mp hpri) (one_div_pos.mpr hh).le)
       _ = _ := by unfold exitBudget; ring

/-- Total of the allowances, not of the absolute errors. Subsets need not be
intervals or full prefixes. -/
theorem sum_exitBudget_le {h T V s : ℝ} (hh : 0 < h) (hT : 1 < T) (hs : 2 ≤ s)
    (hsV : s ≤ V) (hL : 3 ≤ log T) {R : Finset ℕ} (hR : R ⊆ exitChildren T V s) :
    (∑ p ∈ R, exitBudget h (T/p)) ≤ 4 * exitHarmonicConst * exitBudget h T := by
  calc _ ≤ ∑ p ∈ R, (4 / (p : ℝ)) * exitBudget h T := by
           apply sum_le_sum
           intro p hp
           have he := (mem_exitChildren.mp (hR hp)).1
           exact exitBudget_child_le hh hT (mem_edgeChildren.mp he).1
             (one_le_childParam_of_mem_edgeChildren hT hs hsV he)
       _ = 4 * (∑ p ∈ R, (p : ℝ)⁻¹) * exitBudget h T := by simp only [div_eq_mul_inv, mul_sum, sum_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
         (exit_harmonic_le hT hs hsV hL hR) (by norm_num)) (exitBudget_nonneg hh hT)

/-- One absolute constant for all exit sums, including sums with mixed signs. -/
def exitSumConst : ℝ := exitPointConst * (4 * exitHarmonicConst)

theorem exitSumConst_pos : 0 < exitSumConst :=
  mul_pos exitPointConst_pos (mul_pos (by norm_num) exitHarmonicConst_pos)

/-- Sum of oriented gaps with lengths supplied at the children. The signs
may even be chosen separately on the selected rows. No enlargement of a sum
of signed errors to a larger index set is used. -/
theorem exit_sum_le_of_child_lengths {h T V s : ℝ} {R : Finset ℕ} {d m : ℕ} {a : ℤ} {σ : ℕ → ℝ}
    (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V) (hR : R ⊆ exitChildren T V s) (hd : 0 < d)
    (hc : ∀ p ∈ R, ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q)
    (hlen : ∀ p ∈ R, (m : ℝ) / (d*p : ℕ) = T/p) (hh : 1 ≤ h) (hw : 12*h ≤ log T)
    (hσ : ∀ p ∈ R, σ p = 1 ∨ σ p = -1) :
    (∑ p ∈ R, -(σ p) * Model.gap (σ p) h (T/p) (Nat.primesBelow p) (d*p) a m) ≤
      exitSumConst * exitBudget h T := by
  calc _ ≤ ∑ p ∈ R, exitPointConst * exitBudget h (T/p) := by
           apply sum_le_sum
           intro p hp
           obtain ⟨he, hv⟩ := mem_exitChildren.mp (hR hp)
           have hlog := half_log_le_log_child_length hT (mem_edgeChildren.mp he).1
             (one_le_childParam_of_mem_edgeChildren hT hs hsV he)
           exact exit_gap_le hT hs hsV he hv hd (hc p hp) (hlen p hp) hh
             (by linarith only [hw, hlog]) (hσ p hp)
       _ = exitPointConst * ∑ p ∈ R, exitBudget h (T/p) := (mul_sum ..).symm
       _ ≤ exitPointConst * (4 * exitHarmonicConst * exitBudget h T) := mul_le_mul_of_nonneg_left
         (sum_exitBudget_le (zero_lt_one.trans_le hh) hT hs hsV (by linarith only [hh, hw]) hR)
         exitPointConst_pos.le
       _ = _ := (mul_assoc exitPointConst (4 * exitHarmonicConst) _).symm

/-- **Exit sum on an inherited row.** The sign is the common child sign and
`m/d = T` is the *parent* length. To restrict to any `R ⊆ edgeChildren` on
which `v < 2`, use `subset_exitChildren_iff`. At `s ≥ 3` the exit pool is empty.
There is no further large-`T` threshold once `T > 1` and `12*h ≤ log T`. -/
theorem exit_sum_le {σ h T V s : ℝ} {R : Finset ℕ} {d m : ℕ} {a : ℤ}
    (hT : 1 < T) (hs : 2 ≤ s) (hsV : s ≤ V) (hR : R ⊆ exitChildren T V s) (hd : 0 < d)
    (hc : ∀ p ∈ R, ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q)
    (hlen : (m : ℝ) / d = T) (hh : 1 ≤ h) (hw : 12*h ≤ log T) (hσ : σ = 1 ∨ σ = -1) :
    (∑ p ∈ R, -σ * Model.gap σ h (T/p) (Nat.primesBelow p) (d*p) a m) ≤
      exitSumConst * exitBudget h T :=
  exit_sum_le_of_child_lengths (σ := fun _ => σ) hT hs hsV hR hd hc
    (fun p _ => Model.child_length hlen p) hh hw (fun _ _ => hσ)

end
end Erdos970.Research.Brun.Edge
