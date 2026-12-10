import FormalConjecturesUtil

/-! # Uniform endpoint and short-window estimates for the nominal convolution -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Real
namespace E66.Nominal

/-- A uniform upper envelope for the nominal weights. -/
def Upper (w : ℕ → ℝ) (C : ℝ) : Prop := ∀ a : ℕ,
  w a ≤ C * sqrt (log ((a:ℝ)+2) / ((a:ℝ)+1))

theorem upper_sqrt (w : ℕ → ℝ) {C : ℝ} (hw : Upper w C) (hC : 0 ≤ C)
    {a n : ℕ} (ha : a ≤ n) :
    w a ≤ C * sqrt (log ((n:ℝ)+2)) / sqrt ((a:ℝ)+1) := by
  have hlog := Real.log_nonneg (show 1 ≤ (a:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) a])
  refine (hw a).trans ?_
  rw [Real.sqrt_div hlog,←mul_div_assoc']
  gcongr

/-- A discrete endpoint integral: the singularity `a⁻¹ᐟ²` costs at most `2√z`. -/
theorem sum_inv_sqrt_le (N : ℕ) :
    (∑ a ∈ range N, 1 / sqrt ((a:ℝ)+1)) ≤ 2 * sqrt N := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h := Real.sq_sqrt (x := n) (by positivity)
    have h' := Real.sq_sqrt (x := (n:ℝ)+1) (by positivity)
    have hdiff : 0 ≤ (sqrt ((n:ℝ)+1)-sqrt n)^2 := sq_nonneg _
    have hi : 1 / sqrt ((n:ℝ)+1) ≤ 2 * (sqrt ((n:ℝ)+1)-sqrt n) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- Upper bound for single weights on a macroscopic interval: `n≤k·a` suffices. -/
theorem upper_bulk (w : ℕ → ℝ) {C : ℝ} (hw : Upper w C) (hC : 0 ≤ C)
    {a n : ℕ} (ha : a ≤ n) {k : ℕ} (hk : 0<k) (hk' : n ≤ k*a) :
    w a ≤ sqrt k * (C * sqrt (log ((n:ℝ)+2))) / sqrt ((n:ℝ)+1) := by
  refine (upper_sqrt w hw hC ha).trans ?_
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hkn : (n:ℝ)+1 ≤ (k:ℝ) * ((a:ℝ)+1) := by
    have h1 : (n:ℝ) ≤ (k:ℝ)*(a:ℝ) := by exact_mod_cast hk'
    have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hle := Real.sqrt_le_sqrt hkn
  rw [Real.sqrt_mul hk₀.le] at hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (C * sqrt (log ((n:ℝ)+2))) * (sqrt k * sqrt ((a:ℝ)+1)) := by gcongr
       _ = _ := by ring

/-- On any left endpoint set of length `z+1`, the total weight is
`O(log n * sqrt ((z+1)/(n+1)))`, including `n=0`. The two weights need not be equal. -/
theorem endpoint_sum (w v : ℕ → ℝ) {C : ℝ} (hw : Upper w C) (hv : Upper v C)
    (hC : 0 ≤ C) (hv₀ : ∀ x, 0 ≤ v x) {n z : ℕ} (hz : 2*z ≤ n)
    (S : Finset ℕ) (hS : ∀ a∈S, a ≤ z) :
    ∑ a∈S, w a * v (n-a) ≤ 4*C^2*log ((n:ℝ)+2) * sqrt (((z:ℝ)+1)/((n:ℝ)+1)) := by
  let F := 2*C^2*log ((n:ℝ)+2) / sqrt ((n:ℝ)+1)
  have hlog : 0 ≤ log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hpt a (ha : a∈S) : w a * v (n-a) ≤ F * (1/sqrt ((a:ℝ)+1)) := by
    have hle := hS a ha
    have hleft := upper_sqrt w hw hC (show a ≤ n by omega)
    have hright := upper_bulk v hv hC (Nat.sub_le n a) (k:=4) (by norm_num) (by omega)
    norm_num at hright
    refine (mul_le_mul hleft hright (hv₀ _) (by positivity)).trans_eq ?_
    calc _ = 2*C^2*(sqrt (log ((n:ℝ)+2)))^2 / sqrt ((n:ℝ)+1) * (1/sqrt ((a:ℝ)+1)) := by ring
         _ = _ := by rw [Real.sq_sqrt hlog]
  have hs' : S ⊆ range (z+1) := by intro a ha; exact mem_range.mpr (Nat.lt_succ_of_le (hS a ha))
  calc _ ≤ ∑ a ∈ S, F*(1/sqrt ((a:ℝ)+1)) := sum_le_sum hpt
       _ = F * ∑ a∈S, 1/sqrt ((a:ℝ)+1) := (Finset.mul_sum ..).symm
       _ ≤ F * (2*sqrt (z+1:ℕ)) := by
         apply mul_le_mul_of_nonneg_left _ hF
         exact (sum_le_sum_of_subset_of_nonneg hs' (by intros; positivity)).trans (sum_inv_sqrt_le _)
       _ = _ := by rw [Real.sqrt_div (by positivity)]; push_cast; dsimp [F]; ring

end E66.Nominal
