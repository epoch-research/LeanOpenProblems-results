import Submission.StarWindowGap
import Submission.StarWindowFiniteKernel

/-!
# The current-degree lazy kernel

All degrees in this file belong to the supplied actual simple graph. Powers
are genuine finite stochastic matrices, and `powerLaw` is an actual normalized
finite law. No mixing assertion is an input to this module.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowMixing

open StarWindow FiniteLaw StarWindowFiniteKernel
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- Current degree, as a real number. -/
abbrev degree (v : V) : ℝ := B.degree v

/-- Current volume (twice the number of actual undirected edges). -/
def volume : ℝ := ∑ v, degree B v

/-- Current degree-proportional stationary density. -/
def pi (v : V) : ℝ := degree B v / volume B

/-- Laziness is a holding transition, not a physical graph edge. -/
def transition : Matrix V V ℝ := fun u v =>
  (if u = v then 1 / 2 else 0) +
    (if B.Adj u v then 1 / (2 * degree B u) else 0)

lemma degree_nonneg (v : V) : 0 ≤ degree B v := Nat.cast_nonneg _

lemma volume_pos [Nonempty V] (hpos : ∀ v, 0 < B.degree v) : 0 < volume B := by
  apply Finset.sum_pos
  · intro v _
    exact_mod_cast hpos v
  · exact Finset.univ_nonempty

lemma pi_pos [Nonempty V] (hpos : ∀ v, 0 < B.degree v) (v : V) : 0 < pi B v :=
  div_pos (by exact_mod_cast hpos v) (volume_pos B hpos)

lemma pi_total [Nonempty V] (hpos : ∀ v, 0 < B.degree v) : ∑ v, pi B v = 1 := by
  simp only [pi, ← Finset.sum_div]
  change volume B / volume B = 1
  exact div_self (ne_of_gt (volume_pos B hpos))

lemma transition_nonneg (u v : V) : 0 ≤ transition B u v := by
  unfold transition
  split_ifs <;> positivity

lemma transition_self (v : V) : transition B v v = 1 / 2 := by
  simp [transition]

lemma transition_of_adj {u v : V} (huv : B.Adj u v) :
    transition B u v = 1 / (2 * degree B u) := by
  simp [transition, huv, huv.ne]

lemma transition_pos_iff (hpos : ∀ v, 0 < B.degree v) (u v : V) :
    0 < transition B u v ↔ u = v ∨ B.Adj u v := by
  have hd : 0 < degree B u := by exact_mod_cast hpos u
  by_cases he : u = v
  · subst v
    simp [transition_self]
  · by_cases ha : B.Adj u v <;> simp [transition, he, ha, hd]

lemma transition_total (hpos : ∀ v, 0 < B.degree v) (u : V) :
    ∑ v, transition B u v = 1 := by
  have hd : degree B u ≠ 0 := ne_of_gt (by exact_mod_cast hpos u)
  have hs : (∑ v, if B.Adj u v then (1 : ℝ) else 0) = degree B u := by
    exact (B.degree_eq_sum_if_adj (R := ℝ) u).symm
  simp only [transition, Finset.sum_add_distrib]
  have he : (∑ v, if u = v then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp [eq_comm]
  rw [he]
  have hrow : (∑ v, if B.Adj u v then 1 / (2 * degree B u) else 0) = 1 / 2 := by
    calc
      (∑ v, if B.Adj u v then 1 / (2 * degree B u) else 0) =
          (∑ v, if B.Adj u v then (1 : ℝ) else 0) / (2 * degree B u) := by
        simp only [Finset.sum_div, ite_div, zero_div]
      _ = 1 / 2 := by rw [hs]; field_simp
  rw [hrow]
  norm_num

/-- Detailed balance uses the actual degrees, not a frozen reference degree. -/
lemma degree_balance (hpos : ∀ v, 0 < B.degree v) (u v : V) :
    degree B u * transition B u v = degree B v * transition B v u := by
  have hu : degree B u ≠ 0 := ne_of_gt (by exact_mod_cast hpos u)
  have hv : degree B v ≠ 0 := ne_of_gt (by exact_mod_cast hpos v)
  by_cases he : u = v
  · subst v; rfl
  · by_cases ha : B.Adj u v
    · rw [transition_of_adj B ha, transition_of_adj B ha.symm]
      field_simp
    · simp [transition, he, Ne.symm he, ha, B.adj_comm v u]

lemma detailed_balance (hpos : ∀ v, 0 < B.degree v) (u v : V) :
    pi B u * transition B u v = pi B v * transition B v u := by
  unfold pi
  simpa only [div_mul_eq_mul_div] using congrArg (fun x => x / volume B)
    (degree_balance B hpos u v)

/-- A normalized finite next-step law. -/
def kernel (hpos : ∀ v, 0 < B.degree v) (u : V) : Distribution V where
  weight := transition B u
  nonneg := transition_nonneg B u
  total := transition_total B hpos u

/-- The current degree law as an actual normalized finite probability vector. -/
def stationaryLaw [Nonempty V] (hpos : ∀ v, 0 < B.degree v) : Distribution V where
  weight := pi B
  nonneg v := (pi_pos B hpos v).le
  total := pi_total B hpos

lemma kernel_reversible [Nonempty V] (hpos : ∀ v, 0 < B.degree v) (u v : V) :
    (stationaryLaw B hpos).weight u * (kernel B hpos u).weight v =
      (stationaryLaw B hpos).weight v * (kernel B hpos v).weight u :=
  detailed_balance B hpos u v

/-- The actual scalar transition powers. -/
def power (r : ℕ) : Matrix V V ℝ := (transition B : Matrix V V ℝ) ^ r

@[simp] lemma power_zero (u v : V) : power B 0 u v = if u = v then 1 else 0 := by
  simp [power, Matrix.one_apply]

lemma power_succ (r : ℕ) (u v : V) :
    power B (r + 1) u v = ∑ w, power B r u w * transition B w v := by
  simp [power, pow_succ, Matrix.mul_apply]

lemma power_succ_left (r : ℕ) (u v : V) :
    power B (r + 1) u v = ∑ w, transition B u w * power B r w v := by
  simp [power, pow_succ', Matrix.mul_apply]

lemma power_add (r s : ℕ) (u v : V) :
    power B (r + s) u v = ∑ w, power B r u w * power B s w v := by
  simp [power, pow_add, Matrix.mul_apply]

lemma power_nonneg (r : ℕ) (u v : V) : 0 ≤ power B r u v := by
  induction r generalizing u v with
  | zero => simp only [power_zero]; split_ifs <;> norm_num
  | succ r ih =>
    rw [power_succ_left]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (transition_nonneg B u w) (ih w v)

lemma power_total (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (u : V) :
    ∑ v, power B r u v = 1 := by
  induction r with
  | zero => simp [power_zero, eq_comm]
  | succ r ih =>
    simp only [power_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, transition_total B hpos, mul_one, ih]

lemma power_degree_balance (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (u v : V) :
    degree B u * power B r u v = degree B v * power B r v u := by
  induction r generalizing u v with
  | zero =>
    by_cases he : u = v
    · subst v; rfl
    · simp [power_zero, he, Ne.symm he]
  | succ r ih =>
    rw [power_succ_left, power_succ, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    calc
      degree B u * (transition B u w * power B r w v) =
          (degree B w * transition B w u) * power B r w v := by
        rw [← mul_assoc, degree_balance B hpos]
      _ = degree B v * (power B r v w * transition B w u) := by
        rw [mul_right_comm, ih w v]
        ring

lemma power_balance (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (u v : V) :
    pi B u * power B r u v = pi B v * power B r v u := by
  unfold pi
  simpa only [div_mul_eq_mul_div] using congrArg (fun x => x / volume B)
    (power_degree_balance B hpos r u v)

lemma power_stationary_degree (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (v : V) :
    (∑ u, degree B u * power B r u v) = degree B v := by
  simp_rw [power_degree_balance B hpos r]
  rw [← Finset.mul_sum, power_total B hpos, mul_one]

lemma power_stationary (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (v : V) :
    (∑ u, pi B u * power B r u v) = pi B v := by
  simp_rw [power_balance B hpos r]
  rw [← Finset.mul_sum, power_total B hpos, mul_one]

/-- Each time-r row is itself a full finite probability vector. -/
def powerLaw (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (u : V) : Distribution V where
  weight := power B r u
  nonneg := power_nonneg B r u
  total := power_total B hpos r u

/-- Matrix powers agree with sequential finite-kernel sampling. -/
lemma powerLaw_succ (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (u : V) :
    powerLaw B hpos (r + 1) u = bind (powerLaw B hpos r u) (kernel B hpos) := by
  apply distribution_ext
  intro v
  exact power_succ B r u v

lemma powerLaw_zero (hpos : ∀ v, 0 < B.degree v) (u : V) :
    powerLaw B hpos 0 u = Distribution.pointMass u := by
  apply distribution_ext
  intro v
  simp [powerLaw, power_zero, Distribution.pointMass, eq_comm]

/-- This is the law of the actual Markov iteration, not merely a stationary row. -/
lemma stateLaw_eq_powerLaw (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (u : V) :
    stateLaw (Distribution.pointMass u) (fun _ => kernel B hpos) r = powerLaw B hpos r u := by
  induction r with
  | zero => exact (powerLaw_zero B hpos u).symm
  | succ r ih => rw [stateLaw, ih, powerLaw_succ]

/-- Scalar action of the actual time-r kernel. -/
def action (r : ℕ) (f : V → ℝ) (u : V) : ℝ := ∑ v, power B r u v * f v

@[simp] lemma action_zero (f : V → ℝ) : action B 0 f = f := by
  funext u
  simp [action, power_zero, ite_mul, eq_comm]

lemma action_succ (r : ℕ) (f : V → ℝ) (u : V) :
    action B (r + 1) f u = ∑ v, transition B u v * action B r f v := by
  simp only [action, power_succ_left, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

lemma action_const (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (c : ℝ) (u : V) :
    action B r (fun _ => c) u = c := by
  simp only [action, ← Finset.sum_mul, power_total B hpos, one_mul]

lemma action_sub (r : ℕ) (f g : V → ℝ) (u : V) :
    action B r (fun v => f v - g v) u = action B r f u - action B r g u := by
  simp [action, mul_sub, Finset.sum_sub_distrib]

lemma action_mean (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (f : V → ℝ) :
    (∑ u, degree B u * action B r f u) = ∑ u, degree B u * f u := by
  simp only [action, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, power_stationary_degree B hpos]

/-- The matrix action and the genuine finite-law expectation coincide. -/
lemma action_eq_expectation (hpos : ∀ v, 0 < B.degree v) (r : ℕ)
    (f : V → ℝ) (u : V) : action B r f u = (powerLaw B hpos r u).expectation f := rfl

end StarWindowMixing
