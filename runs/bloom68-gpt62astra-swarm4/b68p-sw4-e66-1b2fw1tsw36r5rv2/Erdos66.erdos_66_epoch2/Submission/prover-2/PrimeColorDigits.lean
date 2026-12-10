import FormalConjecturesUtil

/-!
# Integer digit sums with controlled carries

`digitSum M x` reads a `Fin e`-indexed digit string least significant digit first.
The coefficients need not be standard base-`M` digits. At an odd radix, two
congruent digits of the same parity and at distance `< 2*M` must coincide.
Induction from the low end then rules out nontrivial carries. Signed digits at
distance `< M` from zero give a separate uniqueness statement requiring no parity.
-/

namespace PrimeColorDigits

open scoped BigOperators

section DigitSum

variable {R : Type*} [Semiring R] {e : ℕ}

/-- The value of a finite digit string in radix `M`, low digit first. -/
def digitSum (M : R) (x : Fin e → R) : R := ∑ k, M ^ k.val * x k

@[simp] theorem digitSum_zero (M : R) : digitSum M (0 : Fin e → R) = 0 := by
  simp [digitSum]

theorem digitSum_succ (M : R) (x : Fin (e + 1) → R) :
    digitSum M x = x 0 + M * digitSum M (fun k : Fin e ↦ x k.succ) := by
  rw [digitSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
    digitSum, Finset.mul_sum]

theorem digitSum_add (M : R) (x y : Fin e → R) :
    digitSum M (x + y) = digitSum M x + digitSum M y := by
  simp [digitSum, mul_add, Finset.sum_add_distrib]

/-- Express the value of the first `e` terms of a sequence as a sum over `range e`. -/
theorem digitSum_eq_sum_range (M : R) (x : ℕ → R) :
    digitSum M (fun k : Fin e ↦ x k.val) = ∑ k ∈ Finset.range e, M ^ k * x k :=
  Fin.sum_univ_eq_sum_range (fun k ↦ M ^ k * x k) e

end DigitSum

/-- Generic no-carry induction. It is enough that congruence modulo the radix
separates the two candidate digits at each position. -/
theorem eq_of_digitSum_eq_of_separated {M : ℤ} (hM : M ≠ 0) {e : ℕ}
    {x y : Fin e → ℤ} (hsep : ∀ k, x k ≡ y k [ZMOD M] → x k = y k)
    (hs : digitSum M x = digitSum M y) : x = y := by
  induction e with
  | zero => exact Subsingleton.elim _ _
  | succ e ih =>
    rw [digitSum_succ M x, digitSum_succ M y] at hs
    have hd : M ∣ y 0 - x 0 :=
      ⟨digitSum M (fun k : Fin e ↦ x k.succ) - digitSum M (fun k : Fin e ↦ y k.succ), by
        rw [mul_sub]; linarith⟩
    have h0 := hsep 0 (Int.modEq_of_dvd hd)
    rw [h0] at hs
    have ht := ih (x := fun k ↦ x k.succ) (y := fun k ↦ y k.succ) (fun k ↦ hsep k.succ)
      (mul_left_cancel₀ hM (add_left_cancel hs))
    exact funext (Fin.cases h0 (congrFun ht))

/-- Local parity rule for an odd radix: the carry between congruent digits with
an even difference is even. Thus a difference of magnitude `< 2*M` is zero. -/
theorem eq_of_modEq_of_even_sub {M a b : ℤ} (hodd : Odd M) (hmod : a ≡ b [ZMOD M])
    (heven : Even (b - a)) (hsize : |b - a| < 2 * M) : a = b := by
  obtain ⟨t, ht⟩ := hmod.dvd
  rw [ht] at heven
  obtain ⟨u, hu⟩ := (Int.even_mul.mp heven).resolve_left (Int.not_even_iff_odd.mpr hodd)
  have hd : 2 * M ∣ b - a := ⟨u, by rw [ht, hu]; ring⟩
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hsize)).symm

/-- Even digit sums of two ordinary digits lie in `[0, 2*M-1)`. Their weighted
sum determines every such coefficient, including those that are at least `M`. -/
theorem eq_of_even_digitSum_eq {M : ℤ} (hM : 1 < M) (hodd : Odd M) {e : ℕ}
    {x y : Fin e → ℤ} (hx : ∀ k, 0 ≤ x k ∧ x k < 2 * M - 1)
    (hy : ∀ k, 0 ≤ y k ∧ y k < 2 * M - 1) (hex : ∀ k, Even (x k))
    (hey : ∀ k, Even (y k)) (hs : digitSum M x = digitSum M y) : x = y := by
  apply eq_of_digitSum_eq_of_separated (by omega : M ≠ 0) _ hs
  intro k hk
  apply eq_of_modEq_of_even_sub hodd hk ((hey k).sub (hex k))
  obtain ⟨_, _⟩ := hx k
  obtain ⟨_, _⟩ := hy k
  rw [abs_lt]
  omega

/-- A vanishing sum with signed coefficients in `(-M, M)` has all coefficients
zero. No parity, primality, or separate hypothesis on `M` is required. -/
theorem eq_zero_of_digitSum_eq_zero {M : ℤ} {e : ℕ} {z : Fin e → ℤ}
    (hz : ∀ k, |z k| < M) (hs : digitSum M z = 0) : z = 0 := by
  by_cases hM : M = 0
  · funext k
    exact ((abs_nonneg (z k)).not_gt (hM ▸ hz k)).elim
  apply eq_of_digitSum_eq_of_separated hM _ (hs.trans (digitSum_zero M).symm)
  intro k hk
  exact Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp hk) (hz k)

/-- For equality of *whole* expansions, unlike a single congruence, the radix
need not be odd: halve the even differences to get signed digits of size `< M`. -/
theorem eq_of_digitSum_eq_of_small_even_sub {M : ℤ} {e : ℕ} {x y : Fin e → ℤ}
    (hpar : ∀ k, Even (x k - y k)) (hsize : ∀ k, |x k - y k| < 2 * M)
    (hs : digitSum M x = digitSum M y) : x = y := by
  choose d hd using hpar
  have hsmall (k : Fin e) : |d k| < M := by
    have h := hsize k
    rw [hd k, ← two_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at h
    omega
  have hxy : x = y + d + d := by
    funext k
    have := hd k
    simp only [Pi.add_apply]
    omega
  rw [hxy, digitSum_add, digitSum_add] at hs
  have hd0 := eq_zero_of_digitSum_eq_zero hsmall (by omega)
  simpa [hd0] using hxy

section Range

/-- Natural-index version. Only the indices strictly below `e` are constrained
or recovered; there is no assumption on the rest of either sequence. -/
theorem eq_on_range_of_even_sum_eq {M : ℤ} (hM : 1 < M) (hodd : Odd M) {e : ℕ}
    {x y : ℕ → ℤ} (hx : ∀ k < e, 0 ≤ x k ∧ x k < 2 * M - 1)
    (hy : ∀ k < e, 0 ≤ y k ∧ y k < 2 * M - 1)
    (hex : ∀ k < e, Even (x k)) (hey : ∀ k < e, Even (y k))
    (hs : (∑ k ∈ Finset.range e, M ^ k * x k) = ∑ k ∈ Finset.range e, M ^ k * y k) :
    ∀ k < e, x k = y k := by
  have h := eq_of_even_digitSum_eq (x := fun k : Fin e ↦ x k.val) (y := fun k : Fin e ↦ y k.val)
    hM hodd (fun k ↦ hx k k.isLt) (fun k ↦ hy k k.isLt) (fun k ↦ hex k k.isLt)
    (fun k ↦ hey k k.isLt) (by simpa only [digitSum_eq_sum_range] using hs)
  exact fun k hk ↦ congrFun h ⟨k, hk⟩

/-- Vanishing signed digits over `Finset.range e`. -/
theorem eq_zero_on_range_of_sum_eq_zero {M : ℤ} {e : ℕ} {z : ℕ → ℤ}
    (hz : ∀ k < e, |z k| < M) (hs : (∑ k ∈ Finset.range e, M ^ k * z k) = 0) :
    ∀ k < e, z k = 0 := by
  have h := eq_zero_of_digitSum_eq_zero (z := fun k : Fin e ↦ z k.val)
    (fun k ↦ hz k k.isLt) (by simpa only [digitSum_eq_sum_range] using hs)
  exact fun k hk ↦ congrFun h ⟨k, hk⟩

end Range

section Coordinates

variable {ι : Type*} {M : ℤ} {e : ℕ}

/-- Apply digit uniqueness in every coordinate of an integer vector. Neither a
finite coordinate type nor a basis is required; for `d` coordinates take `ι := Fin d`. -/
theorem eq_of_even_digitSum_eq_coordwise (hM : 1 < M) (hodd : Odd M) {x y : Fin e → ι → ℤ}
    (hx : ∀ k j, 0 ≤ x k j ∧ x k j < 2 * M - 1) (hy : ∀ k j, 0 ≤ y k j ∧ y k j < 2 * M - 1)
    (hex : ∀ k j, Even (x k j)) (hey : ∀ k j, Even (y k j))
    (hs : (∑ k : Fin e, M ^ k.val • x k) = ∑ k : Fin e, M ^ k.val • y k) : x = y := by
  funext k j
  have hj : digitSum M (fun i ↦ x i j) = digitSum M (fun i ↦ y i j) := by
    simpa [digitSum, Finset.sum_apply, zsmul_eq_mul] using congrFun hs j
  exact congrFun (eq_of_even_digitSum_eq hM hodd (fun i ↦ hx i j) (fun i ↦ hy i j)
    (fun i ↦ hex i j) (fun i ↦ hey i j) hj) k

/-- Vector-valued zero-sum test with a strict bound on each signed coordinate. -/
theorem eq_zero_of_digitSum_eq_zero_coordwise {z : Fin e → ι → ℤ}
    (hz : ∀ k j, |z k j| < M) (hs : (∑ k : Fin e, M ^ k.val • z k) = 0) : z = 0 := by
  funext k j
  have hj : digitSum M (fun i ↦ z i j) = 0 := by
    simpa [digitSum, Finset.sum_apply, zsmul_eq_mul] using congrFun hs j
  exact congrFun (eq_zero_of_digitSum_eq_zero (fun i ↦ hz i j) hj) k

end Coordinates

/-- For bounded natural digits, suppose the endpoints of each pair have matching
parities digit by digit. Equal sums of the two encoded endpoints then imply
identical digit sums (hence identical digitwise midpoints), in any radix. -/
theorem aligned_nat_pair_sums_eq {M e : ℕ} {a b c d : Fin e → ℕ}
    (hab : ∀ k, a k < M ∧ b k < M) (hcd : ∀ k, c k < M ∧ d k < M)
    (pab : ∀ k, a k ≡ b k [MOD 2]) (pcd : ∀ k, c k ≡ d k [MOD 2])
    (hs : digitSum M a + digitSum M b = digitSum M c + digitSum M d) :
    ∀ k, a k + b k = c k + d k := by
  let liftPair (x y : Fin e → ℕ) (k : Fin e) : ℤ := (x k : ℤ) + y k
  have hcast (x y : Fin e → ℕ) :
      ((digitSum M x + digitSum M y : ℕ) : ℤ) = digitSum (M : ℤ) (liftPair x y) := by
    simp [liftPair, digitSum, mul_add, Finset.sum_add_distrib]
  have hpar (x y : Fin e → ℕ) (hp : ∀ k, x k ≡ y k [MOD 2]) (k : Fin e) :
      Even (liftPair x y k) := by
    have hp' : x k % 2 = y k % 2 := hp k
    rw [Int.even_iff]
    dsimp [liftPair]
    omega
  have h := eq_of_digitSum_eq_of_small_even_sub (M := (M : ℤ))
    (fun k ↦ (hpar a b pab k).sub (hpar c d pcd k)) (fun k ↦ by
      obtain ⟨_, _⟩ := hab k
      obtain ⟨_, _⟩ := hcd k
      dsimp [liftPair]
      rw [abs_lt]
      omega) ((hcast a b).symm.trans ((congrArg (fun n : ℕ ↦ (n : ℤ)) hs).trans (hcast c d)))
  intro k
  exact_mod_cast (show (a k : ℤ) + b k = (c k : ℤ) + d k from congrFun h k)

/-- If `c` encodes the midpoint of two parity-aligned strings of bounded natural
digits, its individual digits are the midpoints of the corresponding digits. -/
theorem aligned_nat_midpoint_digits {M e : ℕ} {a b c : Fin e → ℕ}
    (hab : ∀ k, a k < M ∧ b k < M) (hc : ∀ k, c k < M) (hp : ∀ k, a k ≡ b k [MOD 2])
    (hs : digitSum M a + digitSum M b = 2 * digitSum M c) :
    ∀ k, (a k + b k) / 2 = c k := by
  have h := aligned_nat_pair_sums_eq hab (fun k ↦ ⟨hc k, hc k⟩) hp (fun _ ↦ Nat.ModEq.rfl)
    (by simpa only [two_mul] using hs)
  intro k
  have := h k
  omega

section Examples

-- Recover actual (not reduced modulo 3) coefficients: 46 = 4 + 3·2 + 9·4.
example (x : Fin 3 → ℤ) (hx : ∀ k, 0 ≤ x k ∧ x k < 5) (he : ∀ k, Even (x k))
    (hs : digitSum 3 x = 46) : x = ![4, 2, 4] := by
  apply eq_of_even_digitSum_eq (M := 3) (by decide) (by decide) hx (by decide) he (by decide)
  exact hs.trans (by decide)

-- A negative coefficient of magnitude M-1 cannot be canceled by the other digits.
example (z : Fin 3 → ℤ) (hz : ∀ k, |z k| < 4) (h : z 1 = -3) : digitSum 4 z ≠ 0 := by
  intro hs
  have h1 : z 1 = 0 := congrFun (eq_zero_of_digitSum_eq_zero hz hs) 1
  omega

-- At magnitude M cancellation really is possible.
example : digitSum (3 : ℤ) ![3, -1] = 0 := by decide

end Examples

end PrimeColorDigits
