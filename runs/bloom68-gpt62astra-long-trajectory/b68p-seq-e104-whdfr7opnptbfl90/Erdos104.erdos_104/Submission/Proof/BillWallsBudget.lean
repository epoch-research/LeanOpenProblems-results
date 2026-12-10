import Submission.Proof.LayerWall
import Submission.Proof.DiscBudget

/-! # The scale budget in original half-ticks
`a` is the forced bill relative to the active pool, `η` a retained site
floor relative to the caller's ambient pin budget. Neither is a batch load.
The discriminant must be priced for the very same clock as the derivative. -/
namespace BillWalls
noncomputable section
open Audit104 Audit104.SpanWall Audit104.LocalDeriv Audit104.LayerWall Module

structure Prices where
  a : ℝ
  C : ℝ
  η : ℝ
  L : ℕ
  ha : 0 < a
  hC : 0 < C
  hη : 0 < η
  hL : 0 < L

namespace Prices
variable (P : Prices)

def longRate := P.a/(4*P.C)*P.η
def coreRate := P.longRate/2
def load := P.coreRate*(P.a/4)
def gain := P.load/(4*P.L)
def fraction := (P.load/(16*P.L*P.C))^2
def captured := P.fraction*P.coreRate
def seedCoeff := P.gain/256
def start := (⌈128*P.C/P.gain⌉₊+1)^2

theorem long_pos : 0 < P.longRate := mul_pos (div_pos P.ha (mul_pos (by norm_num) P.hC)) P.hη
theorem core_pos : 0 < P.coreRate := half_pos P.long_pos
theorem load_pos : 0 < P.load := mul_pos P.core_pos (div_pos P.ha (by norm_num))
theorem gain_pos : 0 < P.gain := div_pos P.load_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr P.hL))
theorem seed_pos : 0 < P.seedCoeff := div_pos P.gain_pos (by norm_num)
theorem fraction_pos : 0 < P.fraction := by
  have := P.hL; have := P.load_pos; have := P.hC; unfold fraction; positivity
theorem captured_pos : 0 < P.captured := mul_pos P.fraction_pos P.core_pos
theorem start_pos : 0 < P.start := Nat.pow_pos (Nat.succ_pos _)

theorem gain_eq (k : ℕ) (J : ℝ) : P.gain*k*J = P.load*k*J/(4*P.L) := by unfold gain; ring

/-- Separate coefficient and ramification budgets. The bare interpolation
term costs `4 M`; the clock correction costs `24 floor(√k) R`, not `24 R`.
There is no lower cutoff on `J` and no rounding up of the scalar height. -/
theorem tick_budget {k M R : ℕ} {J : ℝ} (hJ : 0 < J) (hk : P.start ≤ k)
    (hm : (M:ℝ) ≤ P.seedCoeff*k*J) (hr : (R:ℝ) ≤ 2*P.seedCoeff*k.sqrt*J) :
    (tickCost k ⌊P.C*J⌋₊ R M : ℝ) < P.load*k*J/(4*P.L) := by
  have sq : (k.sqrt : ℝ)^2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
  have st := Nat.le_sqrt'.mpr hk
  change ⌈128*P.C/P.gain⌉₊+1 ≤ k.sqrt at st
  have hg : 128*P.C ≤ (k.sqrt:ℝ)*P.gain := (div_le_iff₀ P.gain_pos).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans st)))
  have hf := Nat.floor_le (mul_pos P.hC hJ).le
  have hb : 32*(k.sqrt:ℝ)*⌊P.C*J⌋₊ ≤ P.gain*k*J/4 := by
    have h1 := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k.sqrt:ℝ)*J by positivity)
    have h2 := mul_le_mul_of_nonneg_right sq (mul_pos P.gain_pos hJ).le
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) k.sqrt)]
  have rs := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) k.sqrt)
  have ss := mul_le_mul_of_nonneg_right sq (mul_pos P.seed_pos hJ).le
  have strict := mul_pos (mul_pos P.gain_pos (Nat.cast_pos.mpr (P.start_pos.trans_le hk) : 0 < (k:ℝ))) hJ
  rw [tickCost_eq,← P.gain_eq]; push_cast
  dsimp only [seedCoeff] at hm rs ss
  linarith only [hm,rs,ss,hb,strict]

variable {F ι : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
  [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] [Fintype ι]

/-- A basis-only sufficient condition, obtained from the clock discriminant;
`A` may be a supplied effective seed envelope rather than the minimal one. -/
theorem clock_budget (b : Basis ι (RatFunc ℂ) F) {A : Div ℂ F} (hb : ∀ j, b j ∈ SpanWall.L A)
    {k : ℕ} {J : ℝ} (hJ : 0 < J) (hk : P.start ≤ k) (small : (A.degree:ℝ) ≤ P.seedCoeff*k.sqrt*J) :
    (tickCost k ⌊P.C*J⌋₊ (jetLossDiv (clock_transcendental ℂ F) 1).degree A.degree : ℝ) < P.load*k*J/(4*P.L) := by
  apply P.tick_budget hJ hk
  · apply small.trans; gcongr; exacts [P.seed_pos.le,Nat.sqrt_le_self _]
  · have loss : ((jetLossDiv (clock_transcendental ℂ F) 1).degree:ℝ) ≤ 2*A.degree := by
      exact_mod_cast DiscBudget.degree_jetLossDiv_clock_le b hb
    linarith only [loss,small]

end Prices

/-- Pay for going from the ambient budget `n` to a used pin budget `m`.
A deliberately slack integral threshold, independent of `n`. -/
def ambientStart (η : ℝ) (M : ℕ) := ⌈(M:ℝ)^2/η⌉₊+1

theorem active_large {η : ℝ} (pos : 0 < η) {M m n : ℕ} (big : ambientStart η M ≤ n)
    (mass : η*(n:ℝ)^2 ≤ (m:ℝ)^2) : M ≤ m := by
  have mn : (M:ℝ)^2 ≤ n*η := (div_le_iff₀ pos).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans big)))
  have nn : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact_mod_cast ((pow_le_pow_iff_left₀ (Nat.cast_nonneg M : 0 ≤ (M:ℝ)) (Nat.cast_nonneg m) (by decide : 2 ≠ 0)).mp
    (mn.trans (by simpa only [mul_comm (n:ℝ) η] using (mul_le_mul_of_nonneg_left nn pos.le).trans mass)))

end
end BillWalls
