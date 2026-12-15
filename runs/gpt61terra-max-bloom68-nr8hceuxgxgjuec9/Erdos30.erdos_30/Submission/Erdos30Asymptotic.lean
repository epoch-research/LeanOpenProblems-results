import Submission.Erdos30Upper
import Submission.Erdos30Lower

/-!
# Unconditional asymptotic limsup for Erdős problem 30

Here `h N` is the maximum cardinality of a Sidon subset of `[1,N]`, defined
independently of the conjecture module.  The fourth-root upper error and the
prime-square Ruzsa construction imply that `limsup (h N / √N) = 1`.  In
addition, the normalized values at `(p-1)^2`, with `p` the `n`th prime, tend
to 1.  This does not prove the much stronger conjectural error estimate.
-/

namespace Erdos30Asymptotic

open Filter
open scoped Topology

/-- Maximum cardinality of a Sidon subset of the interval `[1,N]`. -/
noncomputable abbrev h (N : ℕ) : ℕ :=
  Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- The ratio `h(N)/√N`.  At `N = 0` Lean's real division assigns it value 0. -/
noncomputable def ratio (N : ℕ) : ℝ := (h N : ℝ) / Real.sqrt (N : ℝ)

/-- The index `m = p - 1`, for `p` the `n`th prime. -/
noncomputable def primeMinusOne (n : ℕ) : ℕ := Nat.nth Nat.Prime n - 1

/-- The square `(p-1)^2` associated with the `n`th prime. -/
noncomputable def primeSquare (n : ℕ) : ℕ := (primeMinusOne n) ^ 2

/-- For each positive `ε`, the global upper bound is eventually
`h(N) ≤ (1 + ε)√N`. -/
theorem eventually_h_le_sqrt (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (h N : ℝ) ≤ (1 + ε) * Real.sqrt (N : ℝ) := by
  have hfourth : Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt (N : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hfourth.eventually (eventually_ge_atTop (1 : ℝ)),
    hfourth.eventually (eventually_ge_atTop (2 / ε))] with N hx1 hxε
  let x : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hx1' : 1 ≤ x := hx1
  have hxε' : 2 ≤ ε * x := by
    have hh := (div_le_iff₀ hε).mp hxε
    nlinarith
  have hx2 : x ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have herr : x + 1 / 2 ≤ ε * x ^ 2 := by
    have hp := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ ε * x - 2 by linarith)
    nlinarith
  calc
    (h N : ℝ) ≤ Real.sqrt (N : ℝ) + x + 1 / 2 :=
      Erdos30Upper.maxSidon_le_sqrt_add_fourth_root N
    _ ≤ (1 + ε) * Real.sqrt (N : ℝ) := by
      rw [← hx2]
      nlinarith

/-- The same global upper bound with the threshold written explicitly. -/
theorem h_le_sqrt_eventually_explicit (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (h N : ℝ) ≤ (1 + ε) * Real.sqrt (N : ℝ) :=
  eventually_atTop.mp (eventually_h_le_sqrt ε hε)

/-- There are arbitrarily large square-cut examples with `h(N) ≥ √N`. -/
theorem arbitrarily_large_h_ge_sqrt (B : ℕ) :
    ∃ N : ℕ, B ≤ N ∧ Real.sqrt (N : ℝ) ≤ (h N : ℝ) :=
  Erdos30Partial.arbitrarily_large_n_nonnegative B

/-- The prime-square construction itself, before taking any limits. -/
theorem prime_square_h_ge (p : ℕ) (hp : p.Prime) :
    p - 1 ≤ h ((p - 1) ^ 2) :=
  Erdos30Partial.ruzsa_square_lower_bound hp

/-- The normalized ratio is nonnegative, including at zero. -/
theorem ratio_nonneg (N : ℕ) : 0 ≤ ratio N := by
  exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The global normalized upper bound. -/
theorem eventually_ratio_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ratio N ≤ 1 + ε := by
  filter_upwards [eventually_h_le_sqrt ε hε, eventually_gt_atTop (0 : ℕ)] with N hN hNpos
  have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  exact (div_le_iff₀ hspos).mpr hN

/-- The prime-square sequence goes to infinity. -/
theorem primeSquare_tendsto_atTop : Tendsto primeSquare atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  have hle : n ≤ primeMinusOne n := by
    dsimp [primeMinusOne]
    have hp := Nat.add_two_le_nth_prime n
    omega
  calc
    n ≤ primeMinusOne n := hle
    _ ≤ primeSquare n := Nat.le_self_pow (by decide) _

/-- The square root of the `n`th prime-square index is its associated `m`. -/
theorem sqrt_primeSquare (n : ℕ) :
    Real.sqrt (primeSquare n : ℝ) = (primeMinusOne n : ℝ) := by
  dsimp [primeSquare]
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- At every prime-square index, the normalized ratio is at least one. -/
theorem one_le_ratio_primeSquare (n : ℕ) : 1 ≤ ratio (primeSquare n) := by
  have hmpos : 0 < primeMinusOne n := by
    dsimp [primeMinusOne]
    have hp := Nat.add_two_le_nth_prime n
    omega
  have hmposR : (0 : ℝ) < primeMinusOne n := Nat.cast_pos.mpr hmpos
  have hlower : (primeMinusOne n : ℝ) ≤ (h (primeSquare n) : ℝ) := by
    exact_mod_cast prime_square_h_ge (Nat.nth Nat.Prime n) (Nat.prime_nth_prime n)
  dsimp [ratio]
  rw [sqrt_primeSquare]
  exact (le_div_iff₀ hmposR).mpr (by simpa using hlower)

/-- Along `m = (Nat.nth Nat.Prime n) - 1`, one has
`h(m²)/(m:ℝ) → 1`. -/
theorem prime_square_ratio_tendsto :
    Tendsto (fun n : ℕ => (h (primeSquare n) : ℝ) / (primeMinusOne n : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
  have hcomp : Tendsto (ratio ∘ primeSquare) atTop (𝓝 (1 : ℝ)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n => ha.trans_le (one_le_ratio_primeSquare n))
    · intro b hb
      let ε : ℝ := (b - 1) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have he : 1 + ε < b := by dsimp [ε]; linarith
      filter_upwards [primeSquare_tendsto_atTop.eventually (eventually_ratio_le ε hε)] with n hn
      exact hn.trans_lt he
  change Tendsto (fun n : ℕ => ratio (primeSquare n)) atTop (𝓝 (1 : ℝ)) at hcomp
  simpa only [ratio, sqrt_primeSquare] using hcomp

/-- The prime-square convergence with the sequence written out explicitly. -/
theorem nth_prime_square_ratio_tendsto :
    Tendsto (fun n : ℕ =>
      (h ((Nat.nth Nat.Prime n - 1) ^ 2) : ℝ) /
        ((Nat.nth Nat.Prime n - 1 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) :=
  prime_square_ratio_tendsto

/-- The normalized ratio is eventually bounded above. -/
theorem ratio_isBoundedUnder : IsBoundedUnder (· ≤ ·) atTop ratio := by
  refine ⟨2, ?_⟩
  change ∀ᶠ N : ℕ in atTop, ratio N ≤ 2
  filter_upwards [eventually_ratio_le 1 (by norm_num)] with N hN
  linarith

/-- Global upper limit of the normalized ratio is at most one. -/
theorem limsup_ratio_le_one : limsup ratio atTop ≤ 1 := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop ratio :=
    isCoboundedUnder_le_of_le atTop ratio_nonneg
  apply le_of_forall_gt
  intro b hb
  let ε : ℝ := (b - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he : 1 + ε < b := by dsimp [ε]; linarith
  exact (limsup_le_of_le hcob (eventually_ratio_le ε hε)).trans_lt he

/-- Values of the global normalized ratio at least one occur arbitrarily far out. -/
theorem frequently_one_le_ratio : ∃ᶠ N : ℕ in atTop, 1 ≤ ratio N := by
  apply frequently_atTop.mpr
  intro B
  obtain ⟨N, hN, hlower⟩ := arbitrarily_large_h_ge_sqrt (max B 1)
  refine ⟨N, (le_max_left B 1).trans hN, ?_⟩
  have hNpos : 0 < N := by
    have h1 := (le_max_right B 1).trans hN
    omega
  have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  dsimp [ratio]
  exact (le_div_iff₀ hspos).mpr (by simpa using hlower)

/-- The unconditional global limsup of `h(N)/√N` is exactly one. -/
theorem limsup_ratio_eq_one : limsup ratio atTop = 1 := by
  exact le_antisymm limsup_ratio_le_one
    (le_limsup_of_frequently_le frequently_one_le_ratio ratio_isBoundedUnder)

/-- The same limsup, with `ratio` expanded in the statement. -/
theorem limsup_h_div_sqrt_eq_one :
    limsup (fun N : ℕ => (h N : ℝ) / Real.sqrt (N : ℝ)) atTop = 1 :=
  limsup_ratio_eq_one

end Erdos30Asymptotic
