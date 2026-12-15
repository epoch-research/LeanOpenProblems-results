import Submission.Separate

/-! # Finite double dispersion estimate

Write `K` for the centered right-hand kernel. The sum of the split left
kernels may be `K` itself, or it may be a positive divisor weight `K + G₀`.
In the second case the bound also includes the pairing of `K` against `G₀`.
Neither the splitting nor the separation requires positivity of a kernel.
-/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

structure Piece where
  V : Rows
  A : Pair → ℝ
  hW : ∀ m ∈ V.M, 0 ≤ V.W m
  T : Finset ℕ
  L : ℕ → SplitLabel
  S : ∀ i ∈ T, Stage V (L i)

namespace Piece
variable (p : Piece)

/-- The initial bilinear sum with the extracted label and row coefficient. -/
def score := ∑ u ∈ p.V.domain, p.A u * p.V.W u.1 * p.V.right u

def energy := ∑ u ∈ p.V.domain, p.V.W u.1 * (p.A u)^2

def variance := ∑ u ∈ p.V.domain, p.V.W u.1 * (p.V.right u)^2

/-- The additive comparison term in the asymmetric variance expansion. -/
def pairing := ∑ u ∈ p.V.domain, p.V.W u.1 *
  ((∑ i ∈ p.T, p.V.left (p.L i) u) - p.V.right u) * p.V.right u

def remainder := |p.pairing| + ∑ i ∈ p.T.attach, (p.S i i.property).cost

def cost := Real.sqrt (p.energy * p.remainder)

lemma variance_identity :
    p.variance = (∑ i ∈ p.T, ∑ u ∈ p.V.domain,
      p.V.W u.1 * p.V.left (p.L i) u * p.V.right u) - p.pairing := by
  unfold variance pairing
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul,← mul_sum]
  ring

lemma variance_bound : p.variance ≤ p.remainder := by
  let f (i : ℕ) := ∑ u ∈ p.V.domain, p.V.W u.1 * p.V.left (p.L i) u * p.V.right u
  have h : p.variance = (∑ i ∈ p.T.attach, f i) - p.pairing := by
    rw [Finset.sum_attach]
    exact p.variance_identity
  rw [h,sub_eq_neg_add]
  exact add_le_add (neg_le_abs _) (sum_le_sum fun i _ =>
    (le_abs_self _).trans (p.S i i.property).estimate)

lemma score_sq : p.score ^ 2 ≤ p.energy * p.variance := by
  let r (u : Pair) := Real.sqrt (p.V.W u.1)
  have hr (u) (hu : u ∈ p.V.domain) : r u ^ 2 = p.V.W u.1 :=
    Real.sq_sqrt (p.hW u.1 (mem_product.mp hu).1)
  have he (a : Pair → ℝ) : (∑ u ∈ p.V.domain, (r u * a u)^2) =
      ∑ u ∈ p.V.domain, p.V.W u.1 * (a u)^2 := by
    exact sum_congr rfl fun u hu => by rw [mul_pow,hr u hu]
  have h := sum_mul_sq_le_sq_mul_sq p.V.domain (fun u => r u * p.A u)
    (fun u => r u * p.V.right u)
  rw [he,he] at h
  refine le_of_eq_of_le (congrArg (fun x : ℝ => x^2) ?_) h
  exact sum_congr rfl fun u hu => by rw [← hr u hu]; ring

/-- Both Cauchy inequalities, both diagonal removals, grouping by the
absorbed label and reduction to nonzero product shifts. -/
theorem estimate : |p.score| ≤ p.cost := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hp : 0 ≤ p.energy := sum_nonneg fun u hu =>
    mul_nonneg (p.hW _ (mem_product.mp hu).1) (sq_nonneg _)
  exact p.score_sq.trans (mul_le_mul_of_nonneg_left p.variance_bound hp)

end Piece

/-- An exact representation by pieces, up to a sum of model errors. -/
structure Expansion (x : ℝ) where
  T : Finset ℕ
  P : ℕ → Piece
  model : ℕ → ℝ
  eq : x = ∑ t ∈ T, (model t + (P t).score)

variable {x : ℝ} (r : Expansion x)

def Expansion.cost : ℝ := ∑ t ∈ r.T, (|r.model t| + (r.P t).cost)

theorem Expansion.estimate : |x| ≤ r.cost := by
  refine le_trans (le_of_eq (congrArg abs r.eq)) ?_
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ =>
    (abs_add_le ..).trans (add_le_add le_rfl (r.P t).estimate))

end
end Erdos1057.Dispersion
