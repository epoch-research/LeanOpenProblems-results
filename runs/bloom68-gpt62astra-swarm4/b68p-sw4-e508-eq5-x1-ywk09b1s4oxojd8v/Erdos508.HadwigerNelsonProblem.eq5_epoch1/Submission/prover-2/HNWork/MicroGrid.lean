import Submission.HNWork.MicroMesh
import Submission.HNWork.MicroBox

/-! # A common sequence of bounded micro-displacements

At stage `n`, put `M=(n+1)^2`, `d=2M`. Take a Følner box of the first `n` sites,
subtracting their Gaussian-mesh approximants *generator by generator*. Add an
independent `0,…,M` square of mesh `1/d`. All weights are positive and equal.
The key bound is `boundary_estimate`: a nonvanishing Fourier average would
control the chordal defect of the site character by a constant times the
physical norm, forcing physical continuity. This telescoping argument needs
neither a classification of characters on ℚ(i) nor coherent logarithms.
-/

noncomputable section
open Set Filter Function Topology Finset
open scoped BigOperators
namespace HNWork.Micro
open HNWork.Stationary HNWork.Dual HNWork.GaussianTower

private def site : ℕ → Ω := (exists_surjective_nat Ω).choose
private def width (n : ℕ) := (n+1)^2
private def den (n : ℕ) := 2 * width n
private theorem den_pos (n : ℕ) : 0 < den n := by unfold den width; positivity

private abbrev Axis (n : ℕ) := Fin n ⊕ Bool
private def sides (n : ℕ) : Axis n → ℕ := Sum.elim (fun _ ↦ n) (fun _ ↦ width n)
private def steps (n : ℕ) : Axis n → Ω := Sum.elim
  (fun j ↦ residual (den n) (site j.val)) (fun b ↦ if b then meshI (den n) else meshR (den n))

/-- Each element of the finite nonempty sample space gets equal weight;
different samples may represent the same multiplier. -/
abbrev Sample (n : ℕ) := Box (sides n)

def t (n : ℕ) (k : Sample n) : Ω := boxSum (sides n) (steps n) k

theorem norm_t_le_two (n : ℕ) (k : Sample n) : ‖t n k‖ ≤ 2 := by
  let u : Axis n → ℝ := Sum.elim (fun _ ↦ n/(den n:ℝ)) (fun _ ↦ (width n:ℝ)/(den n:ℝ))
  calc
    ‖t n k‖ ≤ ∑ i, ‖((k i).val • steps n i : Ω)‖ := by
      unfold t boxSum; exact norm_sum_le _ _
    _ ≤ ∑ i, u i := by
      apply sum_le_sum; intro i _
      have hki : ((k i).val:ℝ) ≤ (sides n i:ℝ) := by exact_mod_cast Nat.le_of_lt_succ (k i).isLt
      apply norm_nsmul_le.trans
      cases i with
      | inl j => exact (mul_le_mul hki (norm_residual _ (den_pos n) _) (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp [u, sides, div_eq_mul_inv])
      | inr b =>
        have hb : ‖steps n (.inr b)‖ = 1/(den n:ℝ) := by
          cases b
          · exact norm_meshR _
          · exact norm_meshI _
        rw [hb]
        exact (mul_le_mul_of_nonneg_right hki (by positivity)).trans_eq (by simp [sides, u, div_eq_mul_inv])
    _ ≤ 2 := by
      rw [Fintype.sum_sum_type]; simp only [u, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      simp [den, width]; field_simp; nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The complex version of the given circle-valued site character. -/
def wave (x : YΩ) : AddChar Ω ℂ := circlePhase.compAddMonoidHom (hom x)

@[simp] theorem wave_apply (x : YΩ) (a : Ω) : wave x a = e a x := rfl

def average (n : ℕ) (x : YΩ) : ℂ := boxAverage (sides n) (steps n) (wave x)

theorem average_eq (n : ℕ) (x : YΩ) : average n x = 𝔼 k : Sample n, e (t n k) x := rfl

theorem norm_average_le (n : ℕ) (x : YΩ) : ‖average n x‖ ≤ 1 :=
  norm_boxAverage_le _ _ _ fun a ↦ norm_e a x

/-- A shift by any fixed enumerated site costs the two boundary faces in its
residual coordinate, plus the two boundaries of the rounded Gaussian shift. -/
private theorem boundary_estimate (n : ℕ) (j : Fin n) (x : YΩ) :
    ‖average n x‖ * defect (wave x) (site j) ≤ 8 * ‖site j‖ + 4 / ((n:ℝ)+1) := by
  let a := site j.val
  let d := den n
  let M := width n
  let A := ‖average n x‖
  let ψ := wave x
  have hψ (b : Ω) : ‖ψ b‖ = 1 := norm_e b x
  have h (i : Axis n) : A * defect ψ (steps n i) ≤ 2/((sides n i:ℝ)+1) := box_boundary _ _ _ hψ i
  have hR : A * defect ψ (meshR d) ≤ 2/((M:ℝ)+1) := h (.inr false)
  have hI : A * defect ψ (meshI d) ≤ 2/((M:ℝ)+1) := h (.inr true)
  have hj : A * defect ψ (residual d a) ≤ 2/((n:ℝ)+1) := h (.inl j)
  have ha : defect ψ a ≤ defect ψ (residual d a) + (|(digitR d a:ℝ)| * defect ψ (meshR d) +
      |(digitI d a:ℝ)| * defect ψ (meshI d)) := by
    nth_rw 1 [show a = residual d a + (digitR d a • meshR d + digitI d a • meshI d) by simp [residual]]
    exact (defect_add ψ hψ _ _).trans <| add_le_add le_rfl <| (defect_add ψ hψ _ _).trans <|
      add_le_add (defect_zsmul ψ hψ ..) (defect_zsmul ψ hψ ..)
  have hd : (d:ℝ) = 2*(M:ℝ) := by norm_cast
  have hM : (n:ℝ) ≤ M := by dsimp [M, width]; push_cast; nlinarith [sq_nonneg (n:ℝ)]
  calc A * defect ψ a ≤ A * _ := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
       _ = A * defect ψ (residual d a) + (|(digitR d a:ℝ)| * (A * defect ψ (meshR d)) +
            |(digitI d a:ℝ)| * (A * defect ψ (meshI d))) := by ring
       _ ≤ 2/((n:ℝ)+1) + (|(digitR d a:ℝ)| + |(digitI d a:ℝ)|) * (2/((M:ℝ)+1)) := by
         rw [add_mul]; exact add_le_add hj (add_le_add (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
           (mul_le_mul_of_nonneg_left hI (abs_nonneg _)))
       _ ≤ 2/((n:ℝ)+1) + (2*d*‖a‖+1) * (2/((M:ℝ)+1)) := by
         exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (digits_le d a) (by positivity))
       _ ≤ 2/((n:ℝ)+1) + (8*‖a‖ + 2/((M:ℝ)+1)) := by
         gcongr 1
         rw [hd]; field_simp; nlinarith [norm_nonneg a]
       _ ≤ 8 * ‖a‖ + 4 / ((n:ℝ)+1) := by
         have hh : (2:ℝ)/((M:ℝ)+1) ≤ 2/((n:ℝ)+1) := by gcongr
         rw [show (4:ℝ)/((n:ℝ)+1) = 2/((n:ℝ)+1) + 2/((n:ℝ)+1) by ring]
         linarith only [hh]

private theorem phys_of_defect_bound (x : YΩ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ a, ε * defect (wave x) a ≤ 8*‖a‖) : x ∈ Phys := by
  rw [mem_Phys_iff_continuousAt]
  let H := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  apply H.isInducing.tendsto_nhds_iff.mpr
  apply (Topology.IsEmbedding.subtypeVal (p := fun z : ℂ ↦ z ∈ Metric.sphere 0 1)).isInducing.tendsto_nhds_iff.mpr
  change Tendsto (fun a : Ω ↦ ((H (x.val a) : Circle) : ℂ)) (𝓝 0) (𝓝 ((H (x.val 0) : Circle) : ℂ))
  simp only [H, AddCircle.homeomorphCircle_apply, x.property.1, AddCircle.toCircle_zero]
  apply Metric.tendsto_nhds.mpr; intro η hη
  filter_upwards [Metric.ball_mem_nhds (0 : Ω) (show 0 < ε*η/8 by positivity)] with a ha
  rw [Metric.mem_ball, dist_zero_right] at ha
  rw [dist_eq_norm]
  change ‖wave x a - 1‖ < η
  have hh := h a
  change ε * ‖wave x a - 1‖ ≤ _ at hh
  nlinarith

/-- Pointwise Fourier cancellation, for **all** nonphysical characters, along
the same sequence of finite laws. -/
theorem average_tendsto_zero (x : YΩ) (hx : x ∉ Phys) : Tendsto (fun n ↦ average n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨a,ha⟩ : ∃ a : Ω, 8*‖a‖ < ε * defect (wave x) a := by
    by_contra! hn
    exact hx (phys_of_defect_bound x hε hn)
  obtain ⟨j,rfl⟩ := (exists_surjective_nat Ω).choose_spec a
  change 8*‖site j‖ < ε * defect (wave x) (site j) at ha
  have hzero : Tendsto (fun n : ℕ ↦ 4 / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
  filter_upwards [eventually_gt_atTop j, hzero.eventually_lt_const (sub_pos.mpr ha)] with n hn hsmall
  rw [dist_zero_right]
  by_contra! hbad
  have hb := boundary_estimate n ⟨j,hn⟩ x
  have hm := mul_le_mul_of_nonneg_right hbad (show 0 ≤ defect (wave x) (site j) from norm_nonneg _)
  change ‖average n x‖ * defect (wave x) (site j) ≤ 8 * ‖site j‖ + 4 / ((n:ℝ)+1) at hb
  linarith

end HNWork.Micro
