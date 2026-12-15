import Submission.Parameters

/-!
# Exponential growth rate of the cube Ramsey numbers

Group stars on spheres of large but fixed radius to obtain a polynomial
overlap bound. Then the errors in the pilot and resampling steps allow
arbitrarily small fixed exponential slack.
-/

noncomputable section
namespace Erdos181
open Filter SimpleGraph

namespace Estimate

lemma overlap_poly {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (overlapLimit n (n^r+1) : ℝ) ≤ 96 * (n:ℝ)^(4+r) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold overlapLimit
  push_cast
  calc
    _ ≤ 2 * (2*n:ℝ)^4 * (3 * n^r) := by
      gcongr
      · linarith
      · linarith [one_le_pow₀ (n := r) h]
    _ = _ := by rw [pow_add]; ring

lemma poly {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    let D : ℝ := overlapLimit n (n^r+1)
    16*D*(n+4+D*5+8) ≤ 1000000 * (n:ℝ)^((4+r)*2) := by
  intro D
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ) ≤ (n:ℝ)^(4+r) := le_self_pow₀ h (by omega)
  have h₂ : D ≤ 96 * (n:ℝ)^(4+r) := overlap_poly hn r
  have hd : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ 16*(96 * (n:ℝ)^(4+r))*(500*(n:ℝ)^(4+r)) := by
      exact mul_le_mul (by gcongr) (by linarith) (by positivity) (by positivity)
    _ = 768000 * ((n:ℝ)^(4+r))^2 := by ring
    _ ≤ _ := by rw [pow_mul]; gcongr; norm_num

lemma poly_eventually {u : ℝ} {A : ℕ} (hu : 1 < u) (hA : 2 ≤ A)
    (j : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^j ≤ u^(n/A) := by
  let v := u^((↑(2*A):ℝ)⁻¹)
  have hA' : 0 < A := by omega
  have hv : 1 < v := Real.one_lt_rpow hu (by positivity)
  have he : v^(2*A) = u := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt j hv
  filter_upwards [eventually_ge_atTop A, ht.eventually_lt_const (by positivity : (0:ℝ) < 1/C)]
    with n hn hc
  have hi : 1 ≤ n/A := (Nat.le_div_iff_mul_le hA').mpr (by simpa)
  have he' : n ≤ 2*A*(n/A) := by
    apply (Nat.lt_mul_div_succ n hA').le.trans
    rw [mul_assoc, mul_left_comm]
    gcongr
    omega
  have hh : C * (n:ℝ)^j ≤ v^n := by
    rw [div_lt_div_iff₀ (by positivity) hC, one_mul, mul_comm] at hc
    exact hc.le
  exact hh.trans ((pow_le_pow_right₀ hv.le he').trans_eq (by rw [pow_mul, he]))

lemma estimate {u : ℝ} (hu : 1 < u) (hu' : u ≤ 2) :
    ∀ᶠ n : ℕ in atTop, diagonalGraphRamsey (hypercube n) ≤ 4 * ⌈(2*u^4)^n⌉₊ := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt 4 hu
  let A := a+2
  have hA : 2 ≤ A := by unfold A; omega
  have hA' : 0 < A := by omega
  have huA : 4 ≤ u^A := ha.le.trans (pow_le_pow_right₀ hu.le (by unfold A; omega))
  obtain ⟨r,hr⟩ := Hamming.small_groups hA
  filter_upwards [eventually_ge_atTop ((r+1)*A), poly_eventually hu hA 1 16 (by norm_num),
    poly_eventually hu hA ((4+r)*2) 1000000 (by norm_num)] with n hn hd hp
  let k := n/A
  have hk : r+1 ≤ k := (Nat.le_div_iff_mul_le hA').mpr hn
  have hn' : A*k ≤ n := Nat.mul_div_le ..
  have hkn : 2*k ≤ n := (Nat.mul_le_mul_right _ hA).trans hn'
  have he' : n ≤ 2*A*k := by
    refine (Nat.lt_mul_div_succ n hA').le.trans ?_
    change A*(k+1) ≤ _
    rw [mul_assoc, mul_left_comm]
    gcongr
    omega
  obtain ⟨l⟩ := hr _ hk n hn' he'
  refine criterion l (by omega) hkn hu hu' ?_ (Nat.le_ceil _) ?_ ?_
  · exact (pow_le_pow_left₀ (by norm_num) huA k).trans
      ((pow_mul u A k).ge.trans (pow_le_pow_right₀ hu.le hn'))
  · refine le_trans ?_ hd
    push_cast
    rw [pow_one]
    have : (k:ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    linarith
  · exact (poly (by omega : 1 ≤ n) r).trans hp

end Estimate

/-- For every fixed constant larger than two the corresponding power is an
eventual upper bound on the diagonal Ramsey number of the hypercube. -/
theorem ramsey_exponential {c : ℝ} (hc : 2 < c) :
    ∀ᶠ n : ℕ in atTop, (diagonalGraphRamsey (hypercube n) : ℝ) ≤ c ^ n := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show 1 < min (c/2) (2:ℝ) by
    rw [lt_min_iff]; constructor <;> linarith)
  let u := b ^ ((↑(4:ℕ):ℝ)⁻¹)
  have hu : 1 < u := Real.one_lt_rpow hb (by norm_num)
  have he : u^4 = b := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hu' : u ≤ 2 := (le_self_pow₀ hu.le (by decide : 4 ≠ 0)).trans
    (he.le.trans (hb'.le.trans (min_le_right _ _)))
  have ht : 1 < c / (2*b) := (one_lt_div (by positivity)).mpr (by
    linarith [lt_of_lt_of_le hb' (min_le_left _ _)])
  filter_upwards [Estimate.estimate hu hu',
    (tendsto_pow_atTop_atTop_of_one_lt ht).eventually (eventually_ge_atTop 8)] with n hn h
  rw [he] at hn
  have h1 : (1:ℝ) ≤ (2*b)^n := one_le_pow₀ (by linarith)
  have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2*b)^n by positivity)
  rw [div_pow, le_div_iff₀ (by positivity)] at h
  have h3 : (diagonalGraphRamsey (hypercube n) : ℝ) ≤ 4 * (⌈(2*b)^n⌉₊ : ℝ) := by
    exact_mod_cast hn
  linarith

end Erdos181
