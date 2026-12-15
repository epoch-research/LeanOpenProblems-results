import Submission.SignMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rounding to signs, with a trace majorant independent of the input vector. -/
namespace Erdos431.Chaos
open Finset Cube Real
open scoped InnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
variable {ι E J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : ι → E →ₗ[ℝ] E} {ρ : ℝ} {h : ι → ℝ}

def weighted (B : ι → E →ₗ[ℝ] E) (h : ι → ℝ) (x : E) := ∑ i, h i • B i x

private theorem iterate_add (B : ι → E →ₗ[ℝ] E) (σ : Vertex ι) (x : E) (k n : ℕ) :
    iterateSign B σ x (k+n) = iterateSign B σ (iterateSign B σ x k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,iterateSign,ih]; rfl

private theorem adjoint (hf : Frame B ρ) (σ : Vertex ι) (x y : E) (n : ℕ) :
    ⟪iterateSign B σ x n,y⟫_ℝ = ⟪x,iterateSign B σ y n⟫_ℝ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    have hs (u v : E) : ⟪signed B σ u,v⟫_ℝ = ⟪u,signed B σ v⟫_ℝ := by
      simp only [signed,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,hf.symm]
    rw [iterateSign,hs,ih,show signed B σ y = iterateSign B σ y 1 from rfl,
      ← iterate_add B σ y 1 n,add_comm 1]

private theorem convex_sq (hh : ∀ i, |h i| ≤ 1) (g : Vertex ι → ℝ) :
    (∑ σ, prob h σ * g σ)^2 ≤ ∑ σ, prob h σ * (g σ)^2 := by
  have he (σ : Vertex ι) : √(prob h σ) * (√(prob h σ)*g σ) = prob h σ * g σ := by
    rw [← mul_assoc,mul_self_sqrt (prob_nonneg hh _)]
  have hs (σ : Vertex ι) : (√(prob h σ)*g σ)^2 = prob h σ * (g σ)^2 := by
    rw [mul_pow,sq_sqrt (prob_nonneg hh _)]
  have hv := sum_mul_sq_le_sq_mul_sq univ (fun σ ↦ √(prob h σ)) (fun σ ↦ √(prob h σ)*g σ)
  simpa only [he,hs,fun σ ↦ sq_sqrt (prob_nonneg hh σ),prob_sum,one_mul] using hv

private theorem weighted_mean (B : ι → E →ₗ[ℝ] E) (h : ι → ℝ) (x : E) :
    weighted B h x = ∑ σ, prob h σ • signed B σ x := by
  simp only [signed,smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← sum_smul,prob_bit,weighted]

theorem weighted_moment (hf : Frame B ρ) (hh : ∀ i, |h i| ≤ 1) (x : E) (hx : ‖x‖ ≤ 1)
    (d : ℕ) : ‖weighted B h x‖^(2*2^d) ≤ moment B h x (2^d) := by
  induction d with
  | zero =>
    simp only [pow_zero,mul_one,moment,iterateSign]
    have hn : ‖weighted B h x‖ ≤ ∑ σ, prob h σ * ‖signed B σ x‖ := by
      rw [weighted_mean]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun σ _ ↦ ?_))
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (prob_nonneg hh _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (convex_sq hh _)
  | succ d ih =>
    rw [pow_succ,← mul_assoc,pow_mul]
    refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
    unfold moment
    refine (convex_sq hh (fun σ ↦ ‖iterateSign B σ x (2^d)‖^2)).trans ?_
    refine sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left ?_ (prob_nonneg hh _)
    rw [Nat.mul_two,iterate_add]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [← real_inner_self_eq_norm_sq,adjoint hf]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx))

/-- The vectors `v` can be any tight frame of the Hilbert space. -/
structure Spanning (v : J → E) (D : ℝ) : Prop where
  controls : ∀ y, ‖y‖^2 ≤ ∑ j, ⟪y,v j⟫_ℝ^2
  size : ∑ j, ‖v j‖^2 ≤ D

def traceBound (B : ι → E →ₗ[ℝ] E) (v : J → E) (h : ι → ℝ) (k : ℕ) :=
  ∑ j, moment B h (v j) k

variable {v : J → E} {D : ℝ}

theorem weighted_trace (hf : Frame B ρ) (hv : Spanning v D) (hh : ∀ i, |h i| ≤ 1)
    (x : E) (hx : ‖x‖ ≤ 1) (d : ℕ) :
    ‖weighted B h x‖^(2*2^d) ≤ traceBound B v h (2^d) := by
  refine (weighted_moment hf hh x hx d).trans ?_
  unfold traceBound moment
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun σ _ ↦ ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg hh _)
  refine (hv.controls _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [adjoint hf,sq_le_sq,abs_of_nonneg (norm_nonneg _)]
  exact (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

def envelope (B : ι → E →ₗ[ℝ] E) (v : J → E) (h : ι → ℝ) (d : ℕ) :=
  (traceBound B v h (2^d)) ^ ((2*2^d:ℕ):ℝ)⁻¹

private theorem trace_nonneg (B : ι → E →ₗ[ℝ] E) (v : J → E) (hh : ∀ i, |h i| ≤ 1) (k : ℕ) :
    0 ≤ traceBound B v h k := by
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun σ _ ↦ mul_nonneg (prob_nonneg hh _) (sq_nonneg _)

theorem envelope_nonneg (B : ι → E →ₗ[ℝ] E) (v : J → E) (hh : ∀ i, |h i| ≤ 1) (d : ℕ) :
    0 ≤ envelope B v h d := rpow_nonneg (trace_nonneg B v hh _) _

theorem envelope_pow (B : ι → E →ₗ[ℝ] E) (v : J → E) (hh : ∀ i, |h i| ≤ 1) (d : ℕ) :
    envelope B v h d ^ (2*2^d) = traceBound B v h (2^d) := by
  rw [envelope,← Real.rpow_mul_natCast (trace_nonneg B v hh _)]
  rw [inv_mul_cancel₀ (by positivity),rpow_one]

theorem envelope_controls (hf : Frame B ρ) (hv : Spanning v D) (hh : ∀ i, |h i| ≤ 1)
    (d : ℕ) (x : E) : ‖weighted B h x‖ ≤ envelope B v h d * ‖x‖ := by
  have hn := envelope_nonneg B v hh d
  by_cases hx : x = 0
  · simp [hx,weighted]
  have hp := norm_pos_iff.mpr hx
  have hu : ‖‖x‖⁻¹ • x‖ ≤ 1 := by simp [norm_smul,inv_mul_cancel₀ hp.ne']
  have hb := weighted_trace hf hv hh _ hu d
  rw [← envelope_pow B v hh d] at hb
  have hu' : weighted B h (‖x‖⁻¹ • x) = ‖x‖⁻¹ • weighted B h x := by
    simp only [weighted,smul_sum,map_smul,smul_comm _ ‖x‖⁻¹]
  rw [hu',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at hb
  by_contra! he
  have he' : envelope B v h d < ‖x‖⁻¹ * ‖weighted B h x‖ := by
    rw [← div_eq_inv_mul,lt_div_iff₀ hp]; exact he
  exact hb.not_gt (pow_lt_pow_left₀ he' hn (by positivity))

variable {H : ℕ → ι → ℝ} {N d : ℕ} {ε δ : ℝ}

theorem envelope_third (hc : Correlations H N (2^d) ε) (hf : Frame B ρ) (hv : Spanning v D)
    (hd : 0 < d) (hδ : 0 < δ)
    (h : ((4*(↑(2^d:ℕ):ℝ)*ρ)^(2^d) + ε * (Fintype.card ι:ℝ)^(2*2^d)) * D ≤ δ^(2*2^d)) :
    ∑ i ∈ range N, envelope B v (H i) d ^ 3 ≤ 2 * N * δ^3 := by
  let m := 2*2^d
  have hm : 3 ≤ m := by
    have ha : 2^1 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
    unfold m; omega
  have ht : ∑ i ∈ range N, envelope B v (H i) d ^ m ≤ N * δ^m := by
    have hs := sum_le_sum (s := univ) fun j _ ↦ hc.moment_bound hf (v j)
    rw [sum_comm,← mul_sum] at hs
    have he (i : ℕ) (hi : i ∈ range N) := envelope_pow B v (hc.bounded i hi) d
    rw [sum_congr rfl he]
    refine hs.trans ?_
    rw [mul_assoc]
    have := hc.nonneg; have := hf.pos
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv.size (by positivity)).trans h)
      (by positivity)
  have hu (i : ℕ) (hi : i ∈ range N) :
      envelope B v (H i) d ^ 3 * δ^(m-3) ≤ δ^m + envelope B v (H i) d ^ m := by
    have he := envelope_nonneg B v (hc.bounded i hi) d
    rcases le_total (envelope B v (H i) d) δ with h'|h'
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      conv_rhs => rw [← Nat.add_sub_of_le hm,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h' _) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      conv_rhs => rw [← Nat.add_sub_of_le hm,pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h' _) (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hδ (m-3))
  rw [sum_mul,mul_assoc _ (δ^3),← pow_add,Nat.add_sub_of_le hm]
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]; linarith only [ht]
end
end Erdos431.Chaos
