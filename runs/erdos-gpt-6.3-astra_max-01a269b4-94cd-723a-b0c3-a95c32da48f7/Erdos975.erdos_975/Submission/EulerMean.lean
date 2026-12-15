import Mathlib

/-!
# Summing a multiplicative Dirichlet series

We use this at `s = 1` for the correction factor to the ideal count. Its
prime coefficients vanish for all large primes, and the coefficients at prime
powers are bounded by a linear function of the exponent.
-/

noncomputable section

open Filter ArithmeticFunction Finset
open scoped Topology

namespace Erdos975

variable {a b : ArithmeticFunction ℝ} {p : ℕ}

/-- Coefficients of one Euler factor at 1. -/
def wTerm (a : ArithmeticFunction ℝ) (p j : ℕ) : ℝ := a (p ^ j) / (↑(p ^ j) : ℝ)

def eFactor (a : ArithmeticFunction ℝ) (p : ℕ) : ℝ := ∑' j, wTerm a p j

lemma mul_at_power (a b : ArithmeticFunction ℝ) (hp : p.Prime) (k : ℕ) :
    (a * b) (p ^ k) = ∑ i ∈ range (k + 1), a (p ^ i) * b (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => a x * b y),
    Nat.divisors_prime_pow hp, sum_map]
  apply sum_congr rfl
  intro i hi
  simp only [Function.Embedding.coeFn_mk, Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]

lemma mul_at_prime (a b : ArithmeticFunction ℝ) (hp : p.Prime) :
    (a * b) p = a 1 * b p + a p * b 1 := by
  simpa [sum_range_succ] using mul_at_power a b hp 1

lemma wTerm_mul (a b : ArithmeticFunction ℝ) (hp : p.Prime) (k : ℕ) :
    wTerm (a * b) p k = ∑ i ∈ range (k + 1), wTerm a p i * wTerm b p (k - i) := by
  rw [wTerm, mul_at_power a b hp, Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  simp only [wTerm, div_mul_div_comm, ← Nat.cast_mul, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma eFactor_mul (hp : p.Prime) (ha : Summable (wTerm a p)) (hb : Summable (wTerm b p)) :
    eFactor (a * b) p = eFactor a p * eFactor b p := by
  rw [eFactor, eFactor, eFactor, ha.tsum_mul_tsum_eq_tsum_sum_range hb
    (summable_mul_of_summable_norm ha.norm hb.norm)]
  exact tsum_congr fun k => wTerm_mul _ _ hp k

lemma wTerm_summable (hp : p.Prime) {C : ℝ} (hC : ∀ j : ℕ, |a (p ^ j)| ≤ C) :
    Summable (wTerm a p) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (inv_nonneg.mpr (Nat.cast_nonneg p)) (inv_lt_one_of_one_lt₀ h)).mul_left C) ?_
  intro i
  rw [Real.norm_eq_abs, wTerm, abs_div, Nat.abs_cast, Nat.cast_pow, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hC i) (by positivity)

lemma prime_power_bound_of_mul {C D : ℝ} (hp : p.Prime) (hC : ∀ j, |a (p ^ j)| ≤ C)
    (hD : ∀ j, |b (p ^ j)| ≤ D) (k : ℕ) :
    |(a * b) (p ^ k)| ≤ (↑k + 1) * (C * D) := by
  rw [mul_at_power a b hp]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc ∑ i ∈ range (k + 1), |a (p ^ i) * b (p ^ (k - i))|
    _ ≤ ∑ _i ∈ range (k + 1), C * D := sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul (hC i) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC i))
    _ = _ := by simp

private lemma wTerm_tail_bound {C : ℝ} (hp : p.Prime)
    (hC : ∀ j : ℕ, |a (p ^ j)| ≤ (↑j + 1) * C) (k : ℕ) :
    ‖wTerm a p (k + 2)‖ ≤ ((↑k + 3) * (1/2 : ℝ) ^ k * C) * (1 / (p : ℝ) ^ 2) := by
  have hC' : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ = |a (p ^ (k+2))| / ((p : ℝ) ^ k * (p : ℝ) ^ 2) := by
      rw [wTerm, Real.norm_eq_abs, abs_div, Nat.abs_cast, Nat.cast_pow, pow_add (p : ℝ)]
    _ ≤ ((↑(k + 2 : ℕ) + 1) * C) / (2 ^ k * (p : ℝ) ^ 2) := by
      have hp' : 0 < (p : ℝ) := by linarith
      exact div_le_div₀ (by positivity) (hC _) (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h k) (by positivity))
    _ = _ := by rw [div_pow, one_pow, Nat.cast_add, Nat.cast_ofNat]; ring

private lemma wTerm_tail_summable {C : ℝ} :
    Summable (fun k : ℕ => (↑k + 3) * (1/2 : ℝ) ^ k * C) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)
  simpa [add_mul] using (h.add ((summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left 3)).mul_right C

private lemma wTerm_summable_of_linear {C : ℝ} (hp : p.Prime)
    (hC : ∀ j : ℕ, |a (p ^ j)| ≤ (↑j + 1) * C) : Summable (wTerm a p) := by
  rw [← summable_nat_add_iff 2]
  exact Summable.of_norm_bounded (wTerm_tail_summable.mul_right _) (wTerm_tail_bound hp hC)

private def tail (a : ArithmeticFunction ℝ) (p : ℕ) : ℝ :=
  if p.Prime then ∑' j, ‖wTerm a p (j + 1)‖ else 0

private lemma tail_nonneg (a : ArithmeticFunction ℝ) (p : ℕ) : 0 ≤ tail a p := by
  unfold tail; split <;> positivity

private lemma tail_summable {C : ℝ} (hC : ∀ p : ℕ, p.Prime → ∀ j : ℕ,
    |a (p ^ j)| ≤ (↑j + 1) * C) {N : ℕ} (hN : ∀ p : ℕ, p.Prime → N ≤ p → a p = 0) :
    Summable (tail a) := by
  let W (k : ℕ) := (↑k + 3) * (1/2 : ℝ) ^ k * C
  have h₀ : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 2 Nat.prime_two 0)
  have hW : 0 ≤ ∑' k, W k := tsum_nonneg fun k => by unfold W; positivity
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (∑' k, W k)) ?_
  filter_upwards [eventually_ge_atTop N] with p hp'
  rw [Real.norm_eq_abs, abs_of_nonneg (tail_nonneg _ _), tail]
  split_ifs with hp
  · have hs := (summable_nat_add_iff 1).mpr (wTerm_summable_of_linear hp (hC p hp)).norm
    rw [hs.tsum_eq_zero_add]
    have h1 : wTerm a p (0 + 1) = 0 := by simp [wTerm, hN p hp hp']
    rw [h1, norm_zero, zero_add, ← tsum_mul_right]
    exact ((summable_nat_add_iff 2).mpr (wTerm_summable_of_linear hp (hC p hp)).norm).tsum_le_tsum
      (wTerm_tail_bound hp (hC p hp)) (wTerm_tail_summable.mul_right _)
  · exact mul_nonneg hW (by positivity)

/-- Sum absolutely by first summing over the smooth numbers. -/
private lemma summable_of_tail (ha : a.IsMultiplicative)
    (hl : ∀ p : ℕ, p.Prime → Summable (wTerm a p)) (ht : Summable (tail a)) :
    Summable (fun n => ‖a n / (n : ℝ)‖) := by
  let f (n : ℕ) := ‖a n / (n : ℝ)‖
  have hf₁ : f 1 = 1 := by simp [f, ha.1]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f, ha.2 hmn, Nat.cast_mul, ← div_mul_div_comm, norm_mul]
  have hsum {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖f (p ^ n)‖) :=
    (hl p hp).norm.norm
  refine summable_of_sum_range_le (c := Real.exp (∑' p, tail a p)) (fun _ => norm_nonneg _) ?_
  intro n
  have hs : HasSum (n.smoothNumbers.indicator f)
      (∏ p ∈ n.primesBelow, ∑' j, f (p ^ j)) :=
    hasSum_subtype_iff_indicator.mp
      (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf₁ hmul hsum n).2
  change ∑ i ∈ range n, f i ≤ _
  have eqf : ∀ i ∈ range n, f i = n.smoothNumbers.indicator f i := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp [Set.indicator, f]
    exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero h)
      (mem_range.mp hi)) _).symm
  rw [sum_congr rfl eqf]
  calc
    _ ≤ ∑' i : ℕ, n.smoothNumbers.indicator f i := hs.summable.sum_le_tsum _ (fun _ _ =>
      Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    _ = _ := hs.tsum_eq
    _ ≤ ∏ p ∈ n.primesBelow, Real.exp (tail a p) := by
      refine Finset.prod_le_prod (fun _ _ => tsum_nonneg fun _ => norm_nonneg _) ?_
      intro p hp
      have hpp := (Nat.mem_primesBelow.mp hp).2
      have hlp : Summable (fun j => f (p ^ j)) := (hl p hpp).norm
      rw [hlp.tsum_eq_zero_add, pow_zero, hf₁, add_comm]
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [tail, if_pos hpp]; exact le_rfl
    _ ≤ _ := by rw [← Real.exp_sum, Real.exp_le_exp]; exact ht.sum_le_tsum _ (fun p _ =>
        tail_nonneg a p)

/-- A correction term with vanishing prime coefficients outside a finite set
has an absolutely convergent Dirichlet series at 1, nonzero if no Euler factor vanishes. -/
theorem euler_correction (ha : a.IsMultiplicative)
    {C : ℝ} (hC : ∀ p : ℕ, p.Prime → ∀ j : ℕ, |a (p ^ j)| ≤ (↑j + 1) * C)
    {N : ℕ} (hN : ∀ p : ℕ, p.Prime → N ≤ p → a p = 0)
    (hne : ∀ p : ℕ, p.Prime → eFactor a p ≠ 0) :
    Summable (fun n => ‖a n / (n : ℝ)‖) ∧ (∑' n, a n / (n : ℝ)) ≠ 0 := by
  have hl (p : ℕ) (hp : p.Prime) := wTerm_summable_of_linear hp (hC p hp)
  have ht := tail_summable hC hN
  have hs := summable_of_tail ha hl ht
  refine ⟨hs, ?_⟩
  let f (n : ℕ) := a n / (n : ℝ)
  have h₁ : f 1 = 1 := by simp [f, ha.1]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f, ha.2 hmn, Nat.cast_mul, ← div_mul_div_comm]
  have hprod := EulerProduct.eulerProduct_hasProd_mulIndicator h₁ hmul hs (by simp [f])
  let F := Set.mulIndicator {p | Nat.Prime p} (eFactor a)
  have hF (p : ℕ) : F p = if p.Prime then eFactor a p else 1 := by
    by_cases hp : p.Prime <;> simp [F, hp]
  let g := fun p => F p - 1
  have hg (p : ℕ) : 1 + g p = F p := by simp [g]
  have hn : ∀ p, 1 + g p ≠ 0 := by
    intro p
    rw [hg, hF]
    split
    · exact hne p ‹_›
    · exact one_ne_zero
  have hu : Summable (fun p => ‖g p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ht
    intro p
    dsimp only [g]
    rw [hF, tail]
    split_ifs with hp
    · rw [eFactor, (hl p hp).tsum_eq_zero_add, show wTerm a p 0 = 1 by simp [wTerm, ha.1],
        add_sub_cancel_left]
      exact norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr (hl p hp).norm)
    · simp
  have hh := tprod_one_add_ne_zero_of_summable hn hu
  rw [show (fun p => 1 + g p) = F from funext hg] at hh
  exact hprod.tprod_eq.symm ▸ hh

end Erdos975
