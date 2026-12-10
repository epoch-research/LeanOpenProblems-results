import Submission.Proof66.Work66.Endpoint

/-! Absolute error envelopes for near-pair endpoints. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Nominal

/-- The near-domain pointwise error envelope before multiplying by the period. -/
def pointCap (C t : ℝ) (m N : ℕ) : ℝ := 4*C^2*t / Real.sqrt ((m:ℝ)*N)

theorem pointCap_nonneg (C : ℝ) {t : ℝ} (ht : 0≤t) (m N : ℕ) : 0 ≤ pointCap C t m N := by
  unfold pointCap
  positivity

/-- `M⋅U` has the small square-root factor required in the partial-period error. -/
theorem period_mul_pointCap (C t : ℝ) {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    (m:ℝ) * pointCap C t m N = 4*C^2*t * Real.sqrt ((m:ℝ)/N) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [pointCap, Real.sqrt_div hm'.le, Real.sqrt_mul hm'.le]
  field_simp
  linear_combination -(C^2*t)*(Real.sq_sqrt hm'.le)

/-- Pointwise envelope allowing the less central endpoint to be as low as one quarter of
`N`; this includes the cell-rounding margin next to the central split. -/
theorem pair_envelope (w v : ℕ → ℝ) {C t : ℝ} (hw : Upper w C) (hv : Upper v C)
    (hC : 0 ≤ C) (hv₀ : ∀ x, 0 ≤ v x) {n a b m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (han : a≤n) (hbn : b≤n) (ham : m≤a+1) (hbN : N≤4*(b+1)) (ht : Real.log ((n:ℝ)+2) ≤ 2*t) :
    w a * v b ≤ 4*C^2*t / Real.sqrt ((m:ℝ)*N) := by
  let A := (a:ℝ)+1
  let B := (b:ℝ)+1
  let T := Real.log ((n:ℝ)+2)
  have hT : 0 ≤ T := Real.log_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hA' : (m : ℝ) ≤ A := by dsimp [A]; exact_mod_cast ham
  have hB' : (N : ℝ) ≤ 4*B := by dsimp [B]; exact_mod_cast hbN
  have hM' : (0:ℝ) < m := by exact_mod_cast hm
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hden : Real.sqrt ((m:ℝ)*N) ≤ 2*(Real.sqrt A*Real.sqrt B) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
    exact (mul_le_mul hA' hB' hN'.le hA.le).trans_eq (by ring)
  calc
    w a * v b ≤ (C*Real.sqrt T / Real.sqrt A) * (C*Real.sqrt T / Real.sqrt B) :=
      mul_le_mul (upper_sqrt w hw hC han) (upper_sqrt v hv hC hbn) (hv₀ _) (by positivity)
    _ = C^2*T / (Real.sqrt A * Real.sqrt B) := by rw [div_mul_div_comm, ← sq, mul_pow, Real.sq_sqrt hT]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        C^2*T * Real.sqrt ((m:ℝ)*N) ≤ C^2*T * (2*(Real.sqrt A*Real.sqrt B)) := by gcongr
        _ = (2*C^2*T) * (Real.sqrt A * Real.sqrt B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg C)]) (by positivity)

/-- `a ≤ n-a` guarantees the denominator bound, including the natural-number endpoints. -/
theorem near_pair_envelope (w v : ℕ → ℝ) {C t : ℝ} (hw : Upper w C) (hv : Upper v C)
    (hC : 0 ≤ C) (hv₀ : ∀ x, 0 ≤ v x) {n a m N : ℕ} (hm : 0 < m) (hN : 0 < N) (hNn : N ≤ n)
    (hma : m≤a) (ha : a≤n-a) (ht : Real.log ((n:ℝ)+2) ≤ 2*t) :
    w a * v (n-a) ≤ 4*C^2*t / Real.sqrt ((m:ℝ)*N) :=
  pair_envelope w v hw hv hC hv₀ hm hN (by omega) (Nat.sub_le _ _) (by omega) (by omega) ht

/-- Small-end sum in the normalized quantities `t`, `cut`, `N`, without an endpoint `+1`:
strict upper cutoff `a<cut` corresponds to `z=cut-1`. -/
theorem nearSmall_subsum (w v : ℕ → ℝ) {C t : ℝ} (hw : Upper w C) (hv : Upper v C)
    (hC : 0 ≤ C) (hv₀ : ∀ x, 0 ≤ v x) {n cut N : ℕ} (hN : 0 < N) (hNn : N≤n)
    (hcut : 2*cut≤n) (S : Finset ℕ) (hS : ∀ a∈S, a<cut) (ht : Real.log ((n:ℝ)+2) ≤ 2*t) :
    ∑ a∈S, w a*v (n-a) ≤ 8*C^2*t * Real.sqrt ((cut:ℝ)/N) := by
  have hT : 0 ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by have := (Nat.cast_nonneg n : (0:ℝ)≤n); linarith)
  rcases Nat.eq_zero_or_pos cut with rfl | hc
  · have hE : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun a h ↦ (Nat.not_lt_zero a) (hS a h))
    simp [hE]
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h₁ : ∑ a∈S, w a*v (n-a) ≤ 4*C^2*Real.log ((n:ℝ)+2) * Real.sqrt ((((cut-1:ℕ):ℝ)+1)/((n:ℝ)+1)) :=
    endpoint_sum w v hw hv hC hv₀ (by omega) S (fun a ha ↦ by have := hS a ha; omega)
  have hcut' : (((cut-1:ℕ):ℝ)+1) = cut := by exact_mod_cast (show cut-1+1=cut by omega)
  rw [hcut'] at h₁
  refine h₁.trans ?_
  have hcoeff : 4*C^2*Real.log ((n:ℝ)+2) ≤ 8*C^2*t := by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg C)]
  have ht0 : 0≤t := by linarith
  refine mul_le_mul hcoeff (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN' (by exact_mod_cast (show N ≤ n+1 by omega))

end E66.Nominal
