import Submission.Proof.Work.DiagonalRoots

/-! # Critical points of diagonally perturbed polynomial functions -/

open Function MvPolynomial
namespace Erdos1083.Partition

/-- Varying one real coordinate of the argument differentiates by the formal partial derivative. -/
theorem hasDerivAt_evalUpdate {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) (i : Fin d) : HasDerivAt (fun t : ℝ ↦ eval (update x i t) p)
      (eval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [pderiv_C] using (hasDerivAt_const (x i) c)
  | add f g hf hg => simpa using hf.fun_add hg
  | mul_X f j hf =>
    by_cases h : j = i
    · subst j
      simpa [pderiv_mul, add_comm, mul_comm] using hf.fun_mul (hasDerivAt_id (x i))
    · simpa [pderiv_mul, h, mul_comm] using hf.fun_mul (hasDerivAt_const (x i) (x j))

/-- First order necessary condition for a polynomial local maximum. -/
theorem eval_pderiv_eq_zero_of_localMax {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    {x : Fin d → ℝ} (hx : IsLocalMax (fun z ↦ eval z p) x) (i : Fin d) :
    eval x (pderiv i p) = 0 := by
  have h : IsLocalMax (fun z ↦ eval z p) (Function.update x i (x i)) := by simpa using hx
  exact (h.comp_continuous (g := Function.update x i)
    (continuousAt_const.update i continuousAt_id)).hasDerivAt_eq_zero (hasDerivAt_evalUpdate p x i)

/-- Formal differentiation does not raise the total degree (also at constants). -/
theorem totalDegree_pderiv_le {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ p.support := by
    refine mem_support_iff.mpr fun hz ↦ ?_
    exact (mem_support_iff.mp hm) (by simp [coeff_pderiv, hz])
  have h : (m + Finsupp.single i 1).degree ≤ p.totalDegree := le_totalDegree hm'
  change m.degree ≤ _
  simp only [map_add, Finsupp.degree_single] at h
  omega

/-- The diagonal perturbation of `p` by powers of degree `b+1`. -/
noncomputable def diagPerturb {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (b : ℕ) :
    MvPolynomial (Fin d) ℝ := p - C ((b : ℝ) + 1)⁻¹ * ∑ i : Fin d, X i ^ (b + 1)

@[simp] theorem eval_diagPerturb {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (b : ℕ)
    (x : Fin d → ℝ) : eval x (diagPerturb p b) =
      eval x p - ((b : ℝ) + 1)⁻¹ * ∑ i : Fin d, x i ^ (b + 1) := by
  simp [diagPerturb]

theorem pderiv_diagPerturb {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (b : ℕ) (i : Fin d) :
    pderiv i (diagPerturb p b) = pderiv i p - X i ^ b := by
  classical
  rw [diagPerturb, map_sub, pderiv_C_mul, map_sum]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [pderiv_pow]
    simp only [Nat.add_sub_cancel, pderiv_X_self, mul_one, Nat.cast_add, Nat.cast_one]
    have h : C (((b : ℝ) + 1)⁻¹) * ((b : MvPolynomial (Fin d) ℝ) + 1) = 1 := by
      rw [show (b : MvPolynomial (Fin d) ℝ) + 1 = C ((b : ℝ)+1) by simp]
      rw [← map_mul]
      simp [(by positivity : (b : ℝ)+1 ≠ 0)]
    rw [← mul_assoc, h, one_mul]
  · intro j _ hji
    simp [hji]
  · simp

/-- Every finite set of local maxima of a diagonal perturbation obeys the Bézout bound
when the perturbation dominates the degree of `p`. -/
theorem card_localMax_diagPerturb {d b : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree < b) (S : Finset (Fin d → ℝ))
    (hS : ∀ x ∈ S, IsLocalMax (fun z ↦ eval z (diagPerturb p b)) x) : S.card ≤ b ^ d := by
  apply card_diagonal_roots (fun i ↦ pderiv i p) (fun i ↦ (totalDegree_pderiv_le p i).trans_lt hp)
  intro x hx i
  have h := eval_pderiv_eq_zero_of_localMax (diagPerturb p b) (hS x hx) i
  simpa [pderiv_diagPerturb, sub_eq_zero, eq_comm (a := x i ^ b)] using h

end Erdos1083.Partition
