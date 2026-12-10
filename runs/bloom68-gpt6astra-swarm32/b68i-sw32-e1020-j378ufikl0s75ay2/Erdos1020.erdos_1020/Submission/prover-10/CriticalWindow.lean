import FormalConjecturesUtil

/-!
# A conditional critical-window reduction for the Erdős matching bound

This file proves only binomial arithmetic and a reduction for a natural-valued
function satisfying an explicit increment hypothesis. It does not assert that
the hypergraph extremal function satisfies that hypothesis, and does not import
`Submission.Spec`.
-/

namespace Erdos1020Aux.CriticalWindow

/-- The binomial star expression, with natural subtraction as in the conjecture. -/
def star (r k n : ℕ) : ℕ := n.choose r - (n - k + 1).choose r

/-- Adjacent binomial coefficients at a uniform partition size. -/
theorem choose_mul_sub_one_eq (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r * k - 1).choose r = (k - 1) * (r * k - 1).choose (r - 1) := by
  have heq := Nat.choose_succ_right_eq (r * k - 1) (r - 1)
  rw [Nat.sub_add_cancel hr] at heq
  have hrk : r ≤ r * k := by nlinarith
  have hsub : r * k - 1 - (r - 1) = r * (k - 1) := by
    rw [Nat.mul_sub]
    simp only [Nat.mul_one]
    omega
  rw [hsub] at heq
  apply Nat.eq_of_mul_eq_mul_right hr
  nlinarith [heq]

/-- Moving two top arguments further apart increases the sum of their
binomial coefficients: the forward differences are monotone. -/
theorem choose_pair_spread (a b q : ℕ) (hab : a ≤ b) :
    (a + 1).choose q + b.choose q ≤ a.choose q + (b + 1).choose q := by
  cases q with
  | zero => simp
  | succ q =>
      rw [Nat.choose_succ_succ', Nat.choose_succ_succ']
      have h := Nat.choose_le_choose q hab
      omega

/-- Discrete convexity at an integral midpoint. -/
theorem two_mul_choose_le_symmetric_pair (a d q : ℕ) :
    2 * (a + d).choose q ≤ a.choose q + (a + 2 * d).choose q := by
  induction d generalizing a with
  | zero => simp; omega
  | succ d ih =>
      have h₁ := ih (a + 1)
      have h₂ := choose_pair_spread a (a + 1 + 2 * d) q (by omega)
      have e₁ : a + 1 + d = a + (d + 1) := by omega
      have e₂ : a + 1 + 2 * d + 1 = a + 2 * (d + 1) := by omega
      rw [e₁] at h₁
      rw [e₂] at h₂
      exact h₁.trans h₂

/-- A midpoint-pair inequality also allowing the pair's mean to exceed `c`. -/
theorem two_mul_choose_le_pair (a b c q : ℕ) (hmean : 2 * c ≤ a + b) :
    2 * c.choose q ≤ a.choose q + b.choose q := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [Nat.add_comm] using this b a (by omega) (by omega)
  by_cases hca : c ≤ a
  · have h₁ := Nat.choose_le_choose q hca
    have h₂ := Nat.choose_le_choose q (hca.trans hab)
    omega
  · have hac : a ≤ c := by omega
    have h₁ := two_mul_choose_le_symmetric_pair a (c - a) q
    rw [Nat.add_sub_of_le hac] at h₁
    have h₂ := Nat.choose_le_choose q (show a + 2 * (c - a) ≤ b by omega)
    omega

/-- Symmetric pairing bounds a sum of consecutive binomial coefficients by
its width times the coefficient at any integral point below its mean. -/
theorem mul_choose_le_sum (a s c q : ℕ) (hmean : 2 * c ≤ 2 * a + s - 1) :
    s * c.choose q ≤ ∑ i ∈ Finset.range s, (a + i).choose q := by
  have hsum := Finset.sum_le_sum (s := Finset.range s)
    (f := fun _ => 2 * c.choose q)
    (g := fun i => (a + i).choose q + (a + (s - 1 - i)).choose q)
    (fun i hi => two_mul_choose_le_pair (a + i) (a + (s - 1 - i)) c q (by
      have hi' : i < s := Finset.mem_range.mp hi
      omega))
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun i => (a + i).choose q)]
    at hsum
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  nlinarith

/-- The additive, hence truncation-free, finite-difference formula for choose. -/
theorem choose_add_eq_add_sum (a s q : ℕ) :
    (a + s).choose (q + 1) =
      a.choose (q + 1) + ∑ i ∈ Finset.range s, (a + i).choose q := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ]
      rw [show a + (s + 1) = (a + s) + 1 by omega, Nat.choose_succ_succ', ih]
      omega

/-- A binomial chord lies above width times its midpoint forward difference. -/
theorem choose_interval_midpoint (a s c q : ℕ) (hmean : 2 * c ≤ 2 * a + s - 1) :
    s * c.choose q + a.choose (q + 1) ≤ (a + s).choose (q + 1) := by
  have h₁ := mul_choose_le_sum a s c q hmean
  have h₂ := choose_add_eq_add_sum a s q
  omega

/-- At the right endpoint of the critical integer window, the star is at least
the clique. Here `N = r*k`, `s = k-1`, and the endpoint is `N + floor(s/2)`. -/
theorem star_critical_endpoint (r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) :
    (r * k - 1).choose r ≤ star r k (r * k + (k - 1) / 2) := by
  have hkn : k ≤ r * k := by nlinarith
  have hrk : 0 < r * k := Nat.mul_pos (by omega) hk
  have hsum := choose_interval_midpoint
    (r * k + (k - 1) / 2 - k + 1) (k - 1) (r * k - 1) (r - 1) (by omega)
  have he : r * k + (k - 1) / 2 - k + 1 + (k - 1) = r * k + (k - 1) / 2 := by
    omega
  rw [he, Nat.sub_add_cancel (by omega : 1 ≤ r)] at hsum
  rw [← choose_mul_sub_one_eq r k (by omega) hk] at hsum
  unfold star
  omega

/-- The exact first-integer identity for `k = 3`, stated additively. -/
theorem star_three_first (r : ℕ) (hr : 2 ≤ r) :
    star r 3 (3 * r + 1) = (3 * r - 1).choose r + (3 * r - 1).choose (r - 2) := by
  have h₀ : (3 * r - 1).choose r = 2 * (3 * r - 1).choose (r - 1) := by
    simpa only [Nat.mul_comm, Nat.reduceSub] using
      choose_mul_sub_one_eq r 3 (by omega) (by omega)
  have h₁ := Nat.choose_eq_choose_pred_add (n := 3 * r + 1) (k := r) (by omega) (by omega)
  have h₂ := Nat.choose_eq_choose_pred_add (n := 3 * r) (k := r) (by omega) (by omega)
  have h₃ := Nat.choose_eq_choose_pred_add (n := 3 * r) (k := r - 1) (by omega) (by omega)
  norm_num only [Nat.add_sub_cancel, Nat.sub_sub] at h₁ h₂ h₃
  unfold star
  rw [show 3 * r + 1 - 3 + 1 = 3 * r - 1 by omega]
  omega

/-- The exact first-integer identity for `k = 4`, stated additively. -/
theorem star_four_first (r : ℕ) (hr : 3 ≤ r) :
    star r 4 (4 * r + 1) = (4 * r - 1).choose r + (4 * r - 2).choose (r - 3) := by
  have h₀ : (4 * r - 1).choose r = 3 * (4 * r - 1).choose (r - 1) := by
    simpa only [Nat.mul_comm, Nat.reduceSub] using
      choose_mul_sub_one_eq r 4 (by omega) (by omega)
  have h₁ := Nat.choose_eq_choose_pred_add (n := 4 * r + 1) (k := r) (by omega) (by omega)
  have h₂ := Nat.choose_eq_choose_pred_add (n := 4 * r) (k := r) (by omega) (by omega)
  have h₃ := Nat.choose_eq_choose_pred_add (n := 4 * r - 1) (k := r) (by omega) (by omega)
  have h₄ := Nat.choose_eq_choose_pred_add (n := 4 * r) (k := r - 1) (by omega) (by omega)
  have h₅ := Nat.choose_eq_choose_pred_add (n := 4 * r - 1) (k := r - 1) (by omega) (by omega)
  have h₆ := Nat.choose_eq_choose_pred_add (n := 4 * r - 1) (k := r - 2) (by omega) (by omega)
  norm_num only [Nat.add_sub_cancel, Nat.sub_sub] at h₁ h₂ h₃ h₄ h₅ h₆
  unfold star
  rw [show 4 * r + 1 - 4 + 1 = 4 * r - 2 by omega]
  omega

/-- The critical endpoint inequality with the star expression expanded. -/
theorem choose_critical_endpoint (r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) :
    (r * k - 1).choose r ≤
      (r * k + (k - 1) / 2).choose r -
        (r * k + (k - 1) / 2 - k + 1).choose r :=
  star_critical_endpoint r k hr hk

/-- Subtractive form of the exact `k = 3` identity. -/
theorem star_three_first_sub (r : ℕ) (hr : 2 ≤ r) :
    star r 3 (3 * r + 1) - (3 * r - 1).choose r = (3 * r - 1).choose (r - 2) := by
  rw [star_three_first r hr, Nat.add_sub_cancel_left]

/-- Subtractive form of the exact `k = 4` identity. -/
theorem star_four_first_sub (r : ℕ) (hr : 3 ≤ r) :
    star r 4 (4 * r + 1) - (4 * r - 1).choose r = (4 * r - 2).choose (r - 3) := by
  rw [star_four_first r hr, Nat.add_sub_cancel_left]

/-- The star expression is monotone, including below the matching range. -/
theorem star_mono (r k : ℕ) (hk : 0 < k) : Monotone (star r k) := by
  change Monotone (fun n : ℕ => n.choose r - (n - k + 1).choose r)
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n < k
  · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
    by_cases hn' : n + 1 < k
    · have hsub' : n + 1 - k = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp only [hsub, hsub', zero_add]
      exact Nat.sub_le_sub_right (Nat.choose_le_choose r (by omega)) _
    · have hsub' : n + 1 - k = 0 := by omega
      simp only [hsub, hsub', zero_add]
      exact Nat.sub_le_sub_right (Nat.choose_le_choose r (by omega)) _
  · have hkn : k ≤ n := by omega
    cases r with
    | zero => simp
    | succ r =>
      have hsub : n + 1 - k + 1 = (n - k + 1) + 1 := by omega
      have hsuble : n - k + 1 ≤ n := by omega
      have hchoose := Nat.choose_le_choose (r + 1) hsuble
      have hchoose' := Nat.choose_le_choose r hsuble
      rw [hsub, Nat.choose_succ_succ n r, Nat.choose_succ_succ (n - k + 1) r]
      simp only [Nat.succ_eq_add_one] at *
      omega

/-- In the matching range, the increment of a star is the lower-rank star.
This is an arithmetic identity, not a recurrence for an extremal function. -/
theorem star_succ_eq_add_link (r k n : ℕ) (hr : 0 < r) (hk : 0 < k) (hn : k ≤ n) :
    star r k (n + 1) = star r k n + star (r - 1) k n := by
  have hsub : n + 1 - k + 1 = (n - k + 1) + 1 := by omega
  have hsuble : n - k + 1 ≤ n := by omega
  have hchoose := Nat.choose_le_choose r hsuble
  have hchoose' := Nat.choose_le_choose (r - 1) hsuble
  unfold star
  rw [hsub, Nat.choose_succ_left n r hr, Nat.choose_succ_left (n - k + 1) r hr]
  omega

/-- Explicit binomial form of the star increment. -/
theorem star_succ_sub_eq_link (r k n : ℕ) (hr : 0 < r) (hk : 0 < k) (hn : k ≤ n) :
    star r k (n + 1) - star r k n =
      n.choose (r - 1) - (n - k + 1).choose (r - 1) := by
  rw [star_succ_eq_add_link r k n hr hk hn, Nat.add_sub_cancel_left]
  rfl

/-- Abstract propagation: once a monotone barrier dominates the constant
endpoint, a bound on the initial finite window propagates, PROVIDED the
function's increments are bounded by those of the barrier. -/
theorem max_bound_of_window (g B : ℕ → ℕ) (A L U : ℕ)
    (hLU : L ≤ U) (hB : Monotone B) (hAU : A ≤ B U)
    (hwindow : ∀ n, L ≤ n → n ≤ U → g n ≤ max A (B n))
    (hstep : ∀ n, U ≤ n → g (n + 1) ≤ g n + (B (n + 1) - B n)) :
    ∀ n, L ≤ n → g n ≤ max A (B n) := by
  have hbase : g U ≤ B U := by
    simpa only [max_eq_right hAU] using hwindow U hLU le_rfl
  have htail : ∀ n, U ≤ n → g n ≤ B n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hbase
    | succ n hn ih =>
      have h₁ := hstep n hn
      have h₂ := hB (show n ≤ n + 1 by omega)
      omega
  intro n hn
  by_cases hnu : n ≤ U
  · exact hwindow n hn hnu
  · exact (htail n (by omega)).trans (le_max_right _ _)

/-- The abstract finite-window equivalence, conditional on the stated
increment hypothesis. The forward implication is just restriction. -/
theorem max_bound_iff_window (g B : ℕ → ℕ) (A L U : ℕ)
    (hLU : L ≤ U) (hB : Monotone B) (hAU : A ≤ B U)
    (hstep : ∀ n, U ≤ n → g (n + 1) ≤ g n + (B (n + 1) - B n)) :
    (∀ n, L ≤ n → g n ≤ max A (B n)) ↔
      (∀ n, L ≤ n → n ≤ U → g n ≤ max A (B n)) := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h
    exact max_bound_of_window g B A L U hLU hB hAU h hstep

/-- A bounded critical-window proof suffices for all larger integers ONLY
under the displayed recurrence hypothesis on `g`. No such hypothesis for the
EMC extremal function is asserted here. -/
theorem bound_of_critical_window (r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (g : ℕ → ℕ)
    (hwindow : ∀ n, r * k - 1 ≤ n → n ≤ r * k + (k - 1) / 2 →
      g n ≤ max ((r * k - 1).choose r) (star r k n))
    (hstep : ∀ n, r * k + (k - 1) / 2 ≤ n →
      g (n + 1) ≤ g n + (star r k (n + 1) - star r k n)) :
    ∀ n, r * k - 1 ≤ n → g n ≤ max ((r * k - 1).choose r) (star r k n) := by
  exact max_bound_of_window g (star r k) ((r * k - 1).choose r)
    (r * k - 1) (r * k + (k - 1) / 2) (by omega)
    (star_mono r k hk) (star_critical_endpoint r k hr hk) hwindow hstep

/-- Exact bounded-window equivalence for the binomial matching bound,
conditional on the increment bound for `g` beyond the critical endpoint. -/
theorem bound_iff_critical_window (r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (g : ℕ → ℕ)
    (hstep : ∀ n, r * k + (k - 1) / 2 ≤ n →
      g (n + 1) ≤ g n + (star r k (n + 1) - star r k n)) :
    (∀ n, r * k - 1 ≤ n → g n ≤ max ((r * k - 1).choose r) (star r k n)) ↔
      (∀ n, r * k - 1 ≤ n → n ≤ r * k + (k - 1) / 2 →
        g n ≤ max ((r * k - 1).choose r) (star r k n)) := by
  exact max_bound_iff_window g (star r k) ((r * k - 1).choose r)
    (r * k - 1) (r * k + (k - 1) / 2) (by omega)
    (star_mono r k hk) (star_critical_endpoint r k hr hk) hstep

/-- The same equivalence with the recurrence given directly by its binomial
link increment. This hypothesis still has to be proved for any proposed `g`. -/
theorem bound_iff_critical_window_of_link_increment
    (r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (g : ℕ → ℕ)
    (hstep : ∀ n, r * k + (k - 1) / 2 ≤ n →
      g (n + 1) ≤ g n + (n.choose (r - 1) - (n - k + 1).choose (r - 1))) :
    (∀ n, r * k - 1 ≤ n → g n ≤ max ((r * k - 1).choose r) (star r k n)) ↔
      (∀ n, r * k - 1 ≤ n → n ≤ r * k + (k - 1) / 2 →
        g n ≤ max ((r * k - 1).choose r) (star r k n)) := by
  apply bound_iff_critical_window r k hr hk g
  intro n hn
  have hkn : k ≤ r * k := by nlinarith
  rw [star_succ_sub_eq_link r k n (by omega) hk (by omega)]
  exact hstep n hn

end Erdos1020Aux.CriticalWindow
