import Submission.Pieces
/-! The sieve: notation for the Vaughan identity and the two types of sum. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical ArithmeticFunction
variable (a : Frame)

def mu (n : ℕ) : ℝ := ArithmeticFunction.moebius n

def sieve := (Icc 1 (a.Y^a.t)).filter (· ∣ primorial a.Y)

def mask (n : ℕ) : ℝ := if rough a.Y n then 1 else 0

def mask' (n : ℕ) := ∑ s ∈ a.sieve, if s ∣ n then mu s else 0

def delta' (D : Finset ℕ) (n : ℕ) := a.blank D (n-1) - a.unroll D

def Light (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ d ∈ Icc 1 a.U, ∀ e ∈ Icc 1 a.U, |F d e| ≤ (a.K:ℝ)^2

def light (F : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ Icc 1 a.U, ∑ e ∈ Icc 1 a.U, if d*e ∣ n then F d e else 0

def index := Icc 1 a.U ×ˢ Icc 1 a.U ×ˢ a.sieve

def key (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2

def sign (F : ℕ → ℕ → ℝ) (p : ℕ × ℕ × ℕ) := F p.1 p.2.1 * mu p.2.2

def term (x b n : ℕ) : ℝ :=
  if x ∣ n then (if b ∣ n-1 then 1 else 0) - 1/b else 0

def wide (D : Finset ℕ) (α β : ℕ → ℝ) :=
  ∑ n ∈ Ioc a.U a.X, ∑ m ∈ Ioc a.U a.X,
    if n*m ∈ a.patch then α n * β m * a.delta D (n*m) else 0

def fit (α : ℕ → ℝ) := ∀ n ∈ Ioc a.U a.X, |α n| ≤ (a.K:ℝ) * tau n

def muLow (n : ℕ) := ∑ d ∈ Icc 1 a.U, if d ∣ n then mu d else 0

def mainCoeff (d e : ℕ) := if e = 1 then mu d else 0

def subCoeff (d e : ℕ) := mainCoeff d e * Real.log d + mu d * Λ e

def rest (n : ℕ) := ∑ e ∈ n.divisors,
    if a.U < e ∧ a.U < n/e then Λ e * a.muLow (n/e) else 0

def primeSum (D : Finset ℕ) := ∑ n ∈ a.patch, Λ n * a.delta D n

lemma mu_le (n : ℕ) : |mu n| ≤ 1 := by
  unfold mu; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

lemma mu_sum (n : ℕ) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ)) n
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply,mu] using h

lemma kU : a.K^200000 ≤ a.U := a.kle.trans a.yu'
lemma tU : a.Y^a.t ≤ a.U := (Nat.le_pow (by decide)).trans a.yu
lemma ubig : 1000000 ≤ a.U := a.kbig.trans ((Nat.le_pow (by decide)).trans a.kU)
lemma xbig : 1000000 ≤ a.X := a.kbig.trans a.kx
lemma x8 : a.X ≤ a.X^8 := Nat.le_pow (by decide)
lemma xk : a.X < 2^a.K := by
  have h : 2 ≤ a.X := le_trans (by decide) a.xbig
  exact lt_of_lt_of_le (by simpa using pow_lt_pow_right₀ (show 1 < a.X from h) (show 1<8 by decide)) a.logSize
lemma u_small : a.U < a.X / 16 := by
  have h0 : a.U^2 ≤ a.X := (Nat.pow_le_pow_right a.upos (by decide)).trans a.ux
  have h1 : 32*a.U ≤ a.U^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) a.ubig)
  have := a.ubig; omega
lemma zone_u {n : ℕ} (hn : n ∈ a.zone) : a.U < n := a.u_small.trans_le (mem_Ico.mp hn).1
lemma zone_x {n : ℕ} (hn : n ∈ a.zone) : n < a.X := (mem_Ico.mp hn).2
lemma zone_low {n : ℕ} (hn : n ∈ a.zone) : 2 ≤ n := Nat.lt_of_le_of_lt a.upos (a.zone_u hn)
end E821.Frame
