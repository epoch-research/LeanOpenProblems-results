import Submission.NearScalar

/-! ## Uniform scalar concentration of sparse masked edge forms

Select a single tilt and tolerance for **every** cut of **every** row at a scale.
The caps on heavy entries may depend on the scale, while the constants do not.
-/
namespace Erdos66.NearUniform
open Finset NearScalar
noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]

def heavy (b : ℝ) (w : U → V → ℝ) (i : U) (j : V) : ℝ := if b < w i j then w i j else 0

def nbr (w : U → V → ℝ) (i : U) : Finset V := univ.filter (fun j => w i j ≠ 0)

def nbrMass (q : V → ℝ) (w : U → V → ℝ) (i : U) : ℝ := ∑ j ∈ nbr w i, q j

theorem mean_mono {p : U → ℝ} {q : V → ℝ} {v w : U → V → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (h : ∀ i j, v i j ≤ w i j) :
    mean p q v ≤ mean p q w := by
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hp i) (hq j))

omit [Fintype U] in
theorem nbrMass_le {q : V → ℝ} {w : U → V → ℝ} (i : U) {d p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hq : ∀ j, q j ≤ p₀) (hd : ((nbr w i).card : ℝ) ≤ d) : nbrMass q w i ≤ d * p₀ := by
  calc
    _ ≤ ∑ _j ∈ nbr w i, p₀ := sum_le_sum fun j _ ↦ hq j
    _ = _ := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd hp₀

theorem heavy_le {b : ℝ} (hb : 0 ≤ b) {a w : ℝ} (ha : a ≤ w) :
    (if b < a then a else 0) ≤ (if b < w then w else 0) := by
  split_ifs <;> linarith

/-- Pointwise quantitative bound for the numerical exponent of a masked row. It is
uniform over thinning entries all the way to zero, not just fixed random two-cuts. -/
theorem exponent_mask {m : ℕ} {t b W δ s : ℝ} {p : U → ℝ} {q : V → ℝ} {v w : U → V → ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hp : ∀ u, 0 ≤ p u) (hq : ∀ j, 0 ≤ q j)
    (hv : ∀ i j, 0 ≤ v i j) (hvw : ∀ i j, v i j ≤ w i j) (hW : ∀ i j, w i j ≤ W)
    (hs : ∀ i, nbrMass q w i ≤ s)
    (hδ : s * Real.exp ((m : ℝ) * |t| * W) ≤ δ) (hδ₀ : 0 ≤ δ) :
    (∑ u, p u * (Real.exp (coef m t v q u) - 1)) - t * mean p q v ≤
      |t| * ((Real.exp ((m : ℝ) * |t| * b + δ) - 1) * mean p q w +
        Real.exp ((m : ℝ) * |t| * W + δ) * mean p q (heavy b w)) := by
  have hN (u : U) : nbr v u ⊆ nbr w u := by
    intro j hj
    simp only [nbr, mem_filter, mem_univ, true_and] at hj ⊢
    exact ne_of_gt ((lt_of_le_of_ne (hv u j) hj.symm).trans_le (hvw u j))
  have hs' (u : U) : nbrMass q v u ≤ s :=
    (sum_le_sum_of_subset_of_nonneg (hN u) fun j _ _ ↦ hq j).trans (hs u)
  have hcv (u : U) := abs_coef_le_of_rowMass u hm hq hv (fun i j ↦ (hvw i j).trans (hW i j)) (hs' u) hδ
  apply (centered_le hm hb hp hq hv (fun i j ↦ (hvw i j).trans (hW i j)) hcv).trans
  have h1 : 0 ≤ Real.exp ((m : ℝ) * |t| * b + δ) - 1 := by
    rw [sub_nonneg, Real.one_le_exp_iff]; positivity
  have h2 := mean_mono hp hq hvw
  have h3 := mean_mono hp hq (v := heavy b v) (w := heavy b w) fun i j ↦ heavy_le hb (hvw i j)
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 h1)
      (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _))) (abs_nonneg _)

/-- Choose constants depending only on the prescribed relative error, gate, upper linear
mean bound and the *light* weight cap. Heavy weights may grow without bound. -/
theorem exists_uniform {ε C b : ℝ} {m : ℕ} (hε : 0 < ε) (hC : 0 ≤ C) (hm : 0 < m) (hb : 0 ≤ b) :
    ∃ T > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ h > (0 : ℝ),
      ∀ {U V : Type*} [Fintype U] [Fintype V] {p : U → ℝ} {q : V → ℝ} {v w : U → V → ℝ}
        {L W s t : ℝ}, (∀ u, 0 ≤ p u) → (∀ j, 0 ≤ q j) → (∀ i j, 0 ≤ v i j) →
        (∀ i j, v i j ≤ w i j) → (∀ i j, w i j ≤ W) → (∀ i, nbrMass q w i ≤ s) →
        0 ≤ L → mean p q w ≤ C*L → s * Real.exp (((m : ℝ) * (4*T)) * W) ≤ δ →
        mean p q (heavy b w) * Real.exp (((m : ℝ) * (4*T)) * W) ≤ h*L →
        (t = T ∨ t = -T) →
        (∑ u, p u * (Real.exp (coef m (4*t) v q u) - 1)) - (4*t) * mean p q v ≤
          (1/2) * T * ε * L := by
  obtain ⟨T,hT,δ,hδ,c,_hc,h₁,hh₁,_,bound⟩ := exists_cut_params hε hC hm hb
  refine ⟨T,hT,δ,hδ,h₁/Real.exp δ,by positivity,?_⟩
  intro U V _ _ p q v w L W s t hp hq hv hvw hW hs hL hM hd hh ht
  have hT' : |4*t| = 4*T := by
    rcases ht with rfl | rfl <;> simp [abs_mul, abs_of_pos hT]
  have hD : s * Real.exp ((m : ℝ) * |4*t| * W) ≤ δ := by rwa [hT']
  have hH : mean p q (heavy b w) * Real.exp ((m : ℝ) * |4*t| * W + δ) ≤ h₁ * L := by
    rw [hT', Real.exp_add, ←mul_assoc]
    apply (le_div_iff₀ (Real.exp_pos δ)).mp
    simpa only [div_mul_eq_mul_div] using hh
  exact (exponent_mask hm hb hp hq hv hvw hW hs hD hδ.le).trans (bound hT' hL hM hH)

end
end Erdos66.NearUniform
