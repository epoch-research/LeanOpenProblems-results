import FormalConjecturesUtil

/-!
# Finite Bernoulli variance tensorization

A purely finite-algebra API for a product of `n` Bernoulli variables, each with
parameter `q`. Expectation is defined recursively on `Fin n → Bool`; no measure
space or independence assumptions are required. The main result is `poincare`.

This is auxiliary support, not a solution to the Erdős–Gallai conjecture.
-/

open scoped BigOperators

namespace BernoulliVariance

/-- The finite Boolean cube with `n` coordinates. -/
abbrev Cube (n : ℕ) := Fin n → Bool

noncomputable section

/-- Finite product expectation. The parameter is unrestricted in the definition;
positivity results assume `0 ≤ q ≤ 1`. -/
def expect (q : ℝ) : {n : ℕ} → (Cube n → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n + 1, f =>
      (1 - q) * expect q (fun w : Cube n => f (Fin.cons false w)) +
        q * expect q (fun w : Cube n => f (Fin.cons true w))

@[simp] theorem expect_zero (q : ℝ) (f : Cube 0 → ℝ) :
    expect q f = f Fin.elim0 := rfl

theorem expect_succ (q : ℝ) {n : ℕ} (f : Cube (n + 1) → ℝ) :
    expect q f =
      (1 - q) * expect q (fun w => f (Fin.cons false w)) +
        q * expect q (fun w => f (Fin.cons true w)) := rfl

/-- Pointwise equal functions have the same finite expectation. -/
theorem expect_congr (q : ℝ) {n : ℕ} {f g : Cube n → ℝ}
    (h : ∀ w, f w = g w) : expect q f = expect q g :=
  congrArg (expect q) (funext h)

@[simp] theorem expect_const (q : ℝ) (n : ℕ) (c : ℝ) :
    expect q (fun _ : Cube n => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [expect_succ, ih]
      ring

@[simp] theorem expect_add (q : ℝ) {n : ℕ} (f g : Cube n → ℝ) :
    expect q (fun w => f w + g w) = expect q f + expect q g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [expect_succ, ih]
      ring

@[simp] theorem expect_sub (q : ℝ) {n : ℕ} (f g : Cube n → ℝ) :
    expect q (fun w => f w - g w) = expect q f - expect q g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [expect_succ, ih]
      ring

@[simp] theorem expect_const_mul (q : ℝ) {n : ℕ} (c : ℝ) (f : Cube n → ℝ) :
    expect q (fun w => c * f w) = c * expect q f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [expect_succ, ih]
      ring

/-- Expectation commutes with every finite sum. -/
@[simp] theorem expect_sum (q : ℝ) {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Cube n → ℝ) :
    expect q (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, expect q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, expect_add, ih]

/-- Monotonicity of finite Bernoulli expectation. -/
theorem expect_mono (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {f g : Cube n → ℝ} (h : ∀ w, f w ≤ g w) :
    expect q f ≤ expect q g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
      rw [expect_succ, expect_succ]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih (fun w => h (Fin.cons false w)))
          (sub_nonneg.mpr hq1))
        (mul_le_mul_of_nonneg_left (ih (fun w => h (Fin.cons true w))) hq0)

/-- Nonnegativity of the expectation of a pointwise nonnegative function. -/
theorem expect_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} {f : Cube n → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ expect q f := by
  simpa only [expect_const] using expect_mono q hq0 hq1 h

/-- The usual finite variance, `E[f²] - E[f]²`. -/
def variance (q : ℝ) {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  expect q (fun w => (f w) ^ 2) - (expect q f) ^ 2

/-- The second centered moment equals variance, without assumptions on `q`. -/
theorem expect_centered_sq (q : ℝ) {n : ℕ} (f : Cube n → ℝ) :
    expect q (fun w => (f w - expect q f) ^ 2) = variance q f := by
  calc
    _ = expect q (fun w => (f w) ^ 2 - (2 * expect q f) * f w +
        (expect q f) ^ 2) := expect_congr q (fun _ => by ring)
    _ = variance q f := by
      rw [expect_add, expect_sub, expect_const_mul, expect_const]
      unfold variance
      ring

/-- Square Jensen for finite Bernoulli expectation. -/
theorem sq_expect_le_expect_sq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) :
    (expect q f) ^ 2 ≤ expect q (fun w => (f w) ^ 2) := by
  have h := expect_nonneg q hq0 hq1 (fun w => sq_nonneg (f w - expect q f))
  rw [expect_centered_sq] at h
  exact sub_nonneg.mp h

theorem variance_nonneg (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) : 0 ≤ variance q f :=
  sub_nonneg.mpr (sq_expect_le_expect_sq q hq0 hq1 f)

/-- Total variance after conditioning on the first coordinate. -/
theorem variance_succ (q : ℝ) {n : ℕ} (f : Cube (n + 1) → ℝ) :
    variance q f =
      (1 - q) * variance q (fun w => f (Fin.cons false w)) +
      q * variance q (fun w => f (Fin.cons true w)) +
      q * (1 - q) * (expect q (fun w => f (Fin.cons true w)) -
        expect q (fun w => f (Fin.cons false w))) ^ 2 := by
  simp only [variance, expect_succ]
  ring

/-- The discrete difference in one coordinate. It does not depend on that
coordinate's original value. -/
def coordinateDiff {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (w : Cube n) : ℝ :=
  f (Function.update w i true) - f (Function.update w i false)

@[simp] theorem coordinateDiff_cons_succ {n : ℕ} (f : Cube (n + 1) → ℝ)
    (i : Fin n) (a : Bool) (w : Cube n) :
    coordinateDiff f i.succ (Fin.cons a w) =
      coordinateDiff (fun v => f (Fin.cons a v)) i w := by
  simp only [coordinateDiff, ← Fin.cons_update]

/-- Expectation of the square of the first-coordinate difference is just an
expectation over the remaining coordinates. -/
theorem expect_sq_coordinateDiff_zero (q : ℝ) {n : ℕ}
    (f : Cube (n + 1) → ℝ) :
    expect q (fun w => (coordinateDiff f 0 w) ^ 2) =
      expect q (fun w => (f (Fin.cons true w) - f (Fin.cons false w)) ^ 2) := by
  rw [expect_succ]
  simp only [coordinateDiff, Fin.update_cons_zero]
  ring

/-- The sum of the expected squared coordinate differences. -/
def energy (q : ℝ) {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, expect q (fun w => (coordinateDiff f i w) ^ 2)

/-- Recursion for the finite Dirichlet energy. -/
theorem energy_succ (q : ℝ) {n : ℕ} (f : Cube (n + 1) → ℝ) :
    energy q f =
      expect q (fun w => (f (Fin.cons true w) - f (Fin.cons false w)) ^ 2) +
      (1 - q) * energy q (fun w => f (Fin.cons false w)) +
      q * energy q (fun w => f (Fin.cons true w)) := by
  unfold energy
  rw [Fin.sum_univ_succ, expect_sq_coordinateDiff_zero]
  simp only [expect_succ, coordinateDiff_cons_succ, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Finite Bernoulli-product Poincaré / variance tensorization.
The theorem includes `n = 0` and both endpoints `q = 0, 1`. -/
theorem poincare (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) :
    variance q f ≤ q * (1 - q) *
      ∑ i : Fin n, expect q (fun w =>
        (f (Function.update w i true) - f (Function.update w i false)) ^ 2) := by
  change variance q f ≤ q * (1 - q) * energy q f
  induction n with
  | zero => simp [variance, energy]
  | succ n ih =>
      have hj := sq_expect_le_expect_sq q hq0 hq1
        (fun w : Cube n => f (Fin.cons true w) - f (Fin.cons false w))
      rw [expect_sub] at hj
      calc
        variance q f =
            (1 - q) * variance q (fun w => f (Fin.cons false w)) +
            q * variance q (fun w => f (Fin.cons true w)) +
            q * (1 - q) * (expect q (fun w => f (Fin.cons true w)) -
              expect q (fun w => f (Fin.cons false w))) ^ 2 := variance_succ q f
        _ ≤ (1 - q) * (q * (1 - q) * energy q (fun w => f (Fin.cons false w))) +
            q * (q * (1 - q) * energy q (fun w => f (Fin.cons true w))) +
            q * (1 - q) * expect q
              (fun w => (f (Fin.cons true w) - f (Fin.cons false w)) ^ 2) :=
          add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hq1))
              (mul_le_mul_of_nonneg_left (ih _) hq0))
            (mul_le_mul_of_nonneg_left hj (mul_nonneg hq0 (sub_nonneg.mpr hq1)))
        _ = q * (1 - q) * energy q f := by
          rw [energy_succ]
          ring

/-- The loss on deleting an active coordinate, and zero on an inactive one. -/
def deletionLoss {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (w : Cube n) : ℝ :=
  if w i then f w - f (Function.update w i false) else 0

/-- Deleting an already inactive coordinate does nothing, so the conditional
in `deletionLoss` can always be removed. -/
theorem deletionLoss_eq_sub {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (w : Cube n) :
    deletionLoss f i w = f w - f (Function.update w i false) := by
  cases h : w i with
  | false =>
      have hu : Function.update w i false = w := by
        simpa only [h] using Function.update_eq_self i w
      simp [deletionLoss, h, hu]
  | true => simp [deletionLoss, h]

@[simp] theorem deletionLoss_cons_succ {n : ℕ} (f : Cube (n + 1) → ℝ)
    (i : Fin n) (a : Bool) (w : Cube n) :
    deletionLoss f i.succ (Fin.cons a w) =
      deletionLoss (fun v => f (Fin.cons a v)) i w := by
  simp only [deletionLoss, Fin.cons_succ, ← Fin.cons_update]

/-- The exact deletion-loss identity. This is polynomial algebra and does not
require `q` to be in the unit interval; in particular, no division by `q` is used. -/
theorem expect_deletionLoss_sq (q : ℝ) {n : ℕ} (f : Cube n → ℝ) (i : Fin n) :
    expect q (fun w => (deletionLoss f i w) ^ 2) =
      q * expect q (fun w => (coordinateDiff f i w) ^ 2) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          rw [expect_sq_coordinateDiff_zero, expect_succ]
          simp [deletionLoss, Fin.update_cons_zero]
      | succ i =>
          simp only [expect_succ, deletionLoss_cons_succ, coordinateDiff_cons_succ, ih]
          ring

/-- Poincaré expressed in terms of one-sided deletion losses. -/
theorem poincare_deletion (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) :
    variance q f ≤ (1 - q) * ∑ i : Fin n,
      expect q (fun w => (deletionLoss f i w) ^ 2) := by
  calc
    variance q f ≤ q * (1 - q) * energy q f := poincare q hq0 hq1 f
    _ = (1 - q) * ∑ i : Fin n,
        expect q (fun w => (deletionLoss f i w) ^ 2) := by
      simp only [expect_deletionLoss_sq, energy, ← Finset.mul_sum]
      ring

/-- The sharp bounded-deletion/self-bounding variance bound, retaining `1 - q`.
No separate nonnegativity hypothesis on `f` or `r` is necessary: the pointwise
self-bounding assumption and the nonnegative losses provide what is needed. -/
theorem selfBounding_sharp (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) (b r : ℝ) (hb : 0 ≤ b)
    (hloss : ∀ (i : Fin n) (w : Cube n),
      0 ≤ deletionLoss f i w ∧ deletionLoss f i w ≤ b)
    (hsum : ∀ w : Cube n, ∑ i : Fin n, deletionLoss f i w ≤ r * f w) :
    variance q f ≤ (1 - q) * b * r * expect q f := by
  have hpoint (w : Cube n) :
      (∑ i : Fin n, (deletionLoss f i w) ^ 2) ≤ b * r * f w := by
    calc
      _ ≤ ∑ i : Fin n, b * deletionLoss f i w := by
        apply Finset.sum_le_sum
        intro i _hi
        rcases hloss i w with ⟨h0, hb'⟩
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr hb')]
      _ = b * ∑ i : Fin n, deletionLoss f i w := (Finset.mul_sum ..).symm
      _ ≤ b * (r * f w) := mul_le_mul_of_nonneg_left (hsum w) hb
      _ = b * r * f w := by ring
  calc
    variance q f ≤ (1 - q) * ∑ i : Fin n,
        expect q (fun w => (deletionLoss f i w) ^ 2) := poincare_deletion q hq0 hq1 f
    _ = (1 - q) * expect q (fun w => ∑ i : Fin n, (deletionLoss f i w) ^ 2) := by
      rw [expect_sum]
    _ ≤ (1 - q) * expect q (fun w => b * r * f w) :=
      mul_le_mul_of_nonneg_left (expect_mono q hq0 hq1 hpoint) (sub_nonneg.mpr hq1)
    _ = (1 - q) * b * r * expect q f := by
      rw [expect_const_mul]
      ring

/-- The bounded-deletion/self-bounding corollary `Var f ≤ b * r * E f`.
In particular this applies whenever `b, r ≥ 0`, all deletion losses lie in
`[0, b]`, and their pointwise sum is at most `r * f`. The theorem actually needs
no separate assumption `0 ≤ r`. -/
theorem selfBounding (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {n : ℕ} (f : Cube n → ℝ) (b r : ℝ) (hb : 0 ≤ b)
    (hloss : ∀ (i : Fin n) (w : Cube n),
      0 ≤ deletionLoss f i w ∧ deletionLoss f i w ≤ b)
    (hsum : ∀ w : Cube n, ∑ i : Fin n, deletionLoss f i w ≤ r * f w) :
    variance q f ≤ b * r * expect q f := by
  have hrf : 0 ≤ r * expect q f := by
    rw [← expect_const_mul]
    apply expect_nonneg q hq0 hq1
    intro w
    exact le_trans (Finset.sum_nonneg fun i _hi => (hloss i w).1) (hsum w)
  have hnonneg : 0 ≤ b * r * expect q f := by
    simpa only [mul_assoc] using mul_nonneg hb hrf
  calc
    variance q f ≤ (1 - q) * (b * r * expect q f) := by
      simpa only [mul_assoc] using selfBounding_sharp q hq0 hq1 f b r hb hloss hsum
    _ ≤ 1 * (b * r * expect q f) :=
      mul_le_mul_of_nonneg_right (sub_le_self 1 hq0) hnonneg
    _ = b * r * expect q f := one_mul _

end

end BernoulliVariance
