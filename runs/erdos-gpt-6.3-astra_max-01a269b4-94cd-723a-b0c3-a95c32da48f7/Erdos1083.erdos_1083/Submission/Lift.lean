import Submission.Incidence
/-! # The projective lift of ordered pairs of points -/
noncomputable section
namespace Erdos1083.Dist
open Inc Module Finset
open scoped EuclideanGeometry

abbrev IX (d : ℕ) := Option (Fin d) ⊕ Option (Fin d)
abbrev Pt (d : ℕ) := (ℝ^d) × (ℝ^d)

variable {d : ℕ}

def lift (p : Pt d) : IX d → ℝ :=
  Sum.elim (fun i => Option.elim i 1 (fun j => p.1 j))
    (fun i => Option.elim i ((∑ j, p.1 j ^ 2) - ∑ j, p.2 j ^ 2) (fun j => p.2 j))

def mark (p : Pt d) : P (IX d) := Submodule.span ℝ {lift p}

def family (s : Finset (ℝ^d)) : Family (IX d) := (s ×ˢ s).image mark

def form (d : ℕ) : Form (IX d) :=
  LinearMap.mk₂ ℝ (fun (x y : IX d → ℝ) =>
    x (.inl none) * y (.inr none) + x (.inr none) * y (.inl none) -
      2 * ((∑ j, x (.inl (some j)) * y (.inl (some j))) -
        ∑ j, x (.inr (some j)) * y (.inr (some j))))
    (by intros; simp only [Pi.add_apply, add_mul, sum_add_distrib]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]; ring)
    (by intros; simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum]; ring)

lemma form_apply (x y : IX d → ℝ) : form d x y =
    x (.inl none) * y (.inr none) + x (.inr none) * y (.inl none) -
      2 * ((∑ j, x (.inl (some j)) * y (.inl (some j))) -
        ∑ j, x (.inr (some j)) * y (.inr (some j))) := rfl

/-- Polynomial parametrization up to degree two. -/
def Chart2 {I : Type} (j : ℕ) (f : (Fin j → ℝ) → I → ℝ) :=
  ∀ i, ∃ p : MvPolynomial (Fin j) ℝ, p.totalDegree ≤ 2 ∧ ∀ t, MvPolynomial.eval t p = f t i

end Erdos1083.Dist
