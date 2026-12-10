import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit thresholds for the §6 quotient estimates

This module contains only real arithmetic. `loss_le` adds the dense-mask
and pruning costs in units of `n * D`. `holes_le` and `degree_le` then give
the tolerances used by the near-design theorem. `card_window` locates the
quotient order at the off-dyadic host orders.
-/

namespace Erdos713.QuotScalar
noncomputable section

abbrev eps : ℝ := 1 / 10^110
abbrev theta : ℝ := 1 / 10^50
abbrev ell : ℝ := 1 / 10^40
abbrev rho : ℝ := 1 / 10^40
abbrev xi : ℝ := 1 / 10^20

/-- Numerical side conditions for the finite block-pruning theorem. -/
theorem supply_constants : 0 < ell ∧ ell ≤ 0.001 ∧ 0 ≤ eps ∧ eps ≤ ell / 1000 ∧
    0 ≤ theta ∧ theta ≤ min (ell / 1000) (1 / 10000000000) := by
  norm_num [ell, eps, theta, le_min_iff]

private theorem one_sub_eps_pos : 0 < 1 - eps := by norm_num [eps]

/-- The reciprocal lower block-size factor, including the coverage loss. -/
private abbrev cardFactor : ℝ := (1 + eps) / (1 - eps)

private theorem order_le {n M R : ℝ} (hcard : (1 - eps)*n ≤ M*(1 + eps)*R) :
    n ≤ cardFactor * (M*R) := by
  unfold cardFactor
  rw [div_mul_eq_mul_div₀, le_div_iff₀ one_sub_eps_pos]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hcard

/-- The cost of both restrictions together, in host-flag units. -/
theorem loss_le {n D R M lost : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hR : 0 < R) (hM : 0 ≤ M)
    (hcard : M * (1 - eps) * R ≤ n)
    (hloss : lost ≤ (2*eps*(1+eps) + eps/theta + (1+eps)*rho) * n * D +
      ((1+eps)*R)^2 * (2*M*(ell*D/R))) :
    lost ≤ 10 * ell * n * D := by
  let a := 2*eps*(1+eps) + eps/theta + (1+eps)*rho
  let p := 2*(1+eps)^2*ell
  have hp : 0 ≤ p := by norm_num [p, eps, ell]
  have hMR : M * R ≤ 2*n := calc
    M*R = 1*(M*R) := (one_mul _).symm
    _ ≤ (2*(1-eps))*(M*R) :=
      mul_le_mul_of_nonneg_right (by norm_num [eps]) (mul_nonneg hM hR.le)
    _ = 2*(M*(1-eps)*R) := by ring
    _ ≤ 2*n := by gcongr
  have hprune : ((1+eps)*R)^2 * (2*M*(ell*D/R)) = p*(M*R)*D := by
    dsimp only [p]
    field_simp [hR.ne']
  have hc : a + 2*p ≤ 10*ell := by norm_num [a, p, eps, theta, rho, ell]
  calc
    lost ≤ a*n*D + p*(M*R)*D := by rwa [← hprune]
    _ ≤ a*n*D + p*(2*n)*D := by gcongr
    _ = (a + 2*p)*n*D := by ring
    _ ≤ _ := by gcongr

/-- The lost flags, charged to wedges using `D² = Rn`, leave at most
`xi * M²` ordered holes. No lower bound on `lost` or `holes` is needed. -/
theorem holes_le {n D R M lost holes : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hR : 0 < R) (hM : 0 ≤ M)
    (hrel : D^2 = R*n) (hcard : (1-eps)*n ≤ M*(1+eps)*R)
    (hloss : lost ≤ 10 * ell * n * D)
    (hpair : ((1-eps)*R)^2 * holes ≤ eps*n^2 + 2*((1+eps)*D)*lost/((1-eps)*R)) :
    holes ≤ xi*M^2 := by
  let w := eps + 20*(1+eps)*ell/(1-eps)
  have hw : 0 ≤ w := by norm_num [w, eps, ell]
  have hC : 0 ≤ cardFactor := by norm_num [cardFactor, eps]
  have hden : 0 < (1-eps)*R := mul_pos one_sub_eps_pos hR
  have hcharge : eps*n^2 + 2*((1+eps)*D)*(10*ell*n*D)/((1-eps)*R) = w*n^2 := by
    rw [show 2*((1+eps)*D)*(10*ell*n*D) = (20*(1+eps)*ell*n)*D^2 by ring, hrel]
    dsimp only [w]
    field_simp [hR.ne', one_sub_eps_pos.ne']
  have hcoef : w * cardFactor^2 ≤ (1-eps)^2 * xi := by
    norm_num [w, cardFactor, eps, ell, xi]
  apply le_of_mul_le_mul_left (a := ((1-eps)*R)^2) _ (sq_pos_of_pos hden)
  calc
    _ ≤ eps*n^2 + 2*((1+eps)*D)*lost/((1-eps)*R) := hpair
    _ ≤ eps*n^2 + 2*((1+eps)*D)*(10*ell*n*D)/((1-eps)*R) := by gcongr
    _ = w*n^2 := hcharge
    _ ≤ w*(cardFactor*(M*R))^2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hn.le (by positivity)).mpr (order_le hcard)) hw
    _ = (w * cardFactor^2) * (M*R)^2 := by ring
    _ ≤ ((1-eps)^2 * xi) * (M*R)^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = _ := by ring

/-- Convert the dense-quotient degree cap to the near-design square-root scale. -/
theorem degree_le {n D R M deg : ℝ} (hD : 0 < D) (hR : 0 < R) (hM : 0 ≤ M)
    (hrel : D^2 = R*n) (hcard : (1-eps)*n ≤ M*(1+eps)*R)
    (hdeg : deg ≤ (1+eps)*D / ((1-theta)*((1-eps)*R))) :
    deg ≤ (1+xi)*Real.sqrt M := by
  let b := (1-theta)*(1-eps)
  have hb : 0 < b := by norm_num [b, theta, eps]
  have hcoef : (1+eps)^2 * cardFactor ≤ ((1+xi)*b)^2 := by
    norm_num [b, cardFactor, theta, eps, xi]
  have hsq : ((1+eps)*D)^2 ≤ ((1+xi)*Real.sqrt M*(b*R))^2 := calc
    _ = ((1+eps)^2 * R) * n := by rw [mul_pow, hrel]; ring
    _ ≤ ((1+eps)^2 * R) * (cardFactor*(M*R)) :=
      mul_le_mul_of_nonneg_left (order_le hcard) (by positivity)
    _ = ((1+eps)^2 * cardFactor) * (M*R^2) := by ring
    _ ≤ ((1+xi)*b)^2 * (M*R^2) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by simp only [mul_pow, Real.sq_sqrt hM]; ring
  apply hdeg.trans
  rw [← mul_assoc (1-theta) (1-eps) R]
  apply (div_le_iff₀ (mul_pos hb hR)).mpr
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

/-- Direct two-loss interface: `y` is the loss at the dense restriction and
`lost - y` is the additional cost of pruning. The pair estimate here is
written with the hole count first. -/
theorem nearDesign_bounds {n D R M y lost holes deg : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hR : 0 < R) (hM : 0 ≤ M)
    (hrel : D^2 = R*n)
    (hcard₁ : M*(1-eps)*R ≤ n) (hcard₂ : (1-eps)*n ≤ M*(1+eps)*R)
    (hmask : y ≤ (2*eps*(1+eps) + eps/theta + (1+eps)*rho)*n*D)
    (hprune : lost - y ≤ ((1+eps)*R)^2 * (2*M*(ell*D/R)))
    (hpair : holes*((1-eps)*R)^2 ≤ eps*n^2 + 2*(1+eps)*D*lost/((1-eps)*R))
    (hdeg : deg ≤ (1+eps)*D / ((1-theta)*((1-eps)*R))) :
    holes ≤ xi*M^2 ∧ deg ≤ (1+xi)*Real.sqrt M := by
  have hloss := loss_le hn hD hR hM hcard₁ (lost := lost) (by linarith only [hmask, hprune])
  refine ⟨holes_le hn hD hR hM hrel hcard₂ hloss ?_, degree_le hD hR hM hrel hcard₂ hdeg⟩
  rwa [mul_comm (((1-eps)*R)^2) holes, ← mul_assoc 2 (1+eps) D]

/-- At host order `2 * r * Q²`, the block count lies strictly between the
neighboring square dyadic scales when `Q` is a power of two. -/
theorem card_window {n R M r Q : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hcard₁ : M*(1-eps)*R ≤ n) (hcard₂ : (1-eps)*n ≤ M*(1+eps)*R)
    (hrR : r ≤ R) (hRr : R ≤ 1.001*r) (hn : n = 2*r*Q^2) :
    1.9*Q^2 ≤ M ∧ M ≤ 2.1*Q^2 := by
  have hr : 0 < r := by linarith only [hR, hRr]
  let c := 1.001*(1+eps)
  have hc : 0 < c := by norm_num [c, eps]
  constructor
  · apply le_of_mul_le_mul_left (a := c*r) _ (mul_pos hc hr)
    calc
      _ = (c*1.9)*(r*Q^2) := by ring
      _ ≤ (2*(1-eps))*(r*Q^2) := mul_le_mul_of_nonneg_right (by norm_num [c, eps]) (by positivity)
      _ = (1-eps)*n := by rw [hn]; ring
      _ ≤ M*(1+eps)*R := hcard₂
      _ ≤ M*(1+eps)*(1.001*r) := by gcongr
      _ = (c*r)*M := by dsimp only [c]; ring
  · apply le_of_mul_le_mul_left (a := (1-eps)*r) _ (mul_pos one_sub_eps_pos hr)
    calc
      _ = M*(1-eps)*r := by ring
      _ ≤ M*(1-eps)*R := mul_le_mul_of_nonneg_left hrR (mul_nonneg hM one_sub_eps_pos.le)
      _ ≤ n := hcard₁
      _ = 2*(r*Q^2) := by rw [hn]; ring
      _ ≤ ((1-eps)*2.1)*(r*Q^2) := mul_le_mul_of_nonneg_right (by norm_num [eps]) (by positivity)
      _ = _ := by ring

/-- The lower half of the window gives the near-design largeness threshold. -/
theorem large_of_window {M Q : ℝ} (hQ : (10:ℝ)^22 ≤ Q) (hlo : 1.9*Q^2 ≤ M) :
    (10:ℝ)^44 ≤ M := calc
  (10:ℝ)^44 = ((10:ℝ)^22)^2 := by norm_num
  _ ≤ Q^2 := by gcongr
  _ ≤ 1.9*Q^2 := by linarith only [sq_nonneg Q]
  _ ≤ M := hlo

end
end Erdos713.QuotScalar
