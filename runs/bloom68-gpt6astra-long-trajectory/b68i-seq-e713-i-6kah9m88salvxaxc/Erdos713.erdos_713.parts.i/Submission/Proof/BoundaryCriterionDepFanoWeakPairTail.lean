import Submission.Proof.BoundaryCriterionDepFanoWeakPairParameters

/-! Quantitative high-degree isolation: pointwise tail charging against the
actual degree variance. No maximum-degree hypothesis is assumed. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def high (q τ : ℝ) : Finset V := Finset.univ.filter (fun v => (1+τ)*q < (G.degree v : ℝ))

lemma mem_high (q τ : ℝ) (v : V) : v ∈ high G q τ ↔ (1+τ)*q < (G.degree v : ℝ) := by
  simp only [high,Finset.mem_filter,Finset.mem_univ,true_and]

lemma variance_on_high_le (q τ : ℝ) :
    (∑ v ∈ high G q τ, ((G.degree v : ℝ)-q)^2) ≤ variance G q := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)

/-- The three moment tail bounds in W, on the original vertex set. -/
theorem high_tail_bounds (p : Parameters (Fintype.card V))
    (hvar : variance G p.q ≤ p.τ^3*p.q^4) :
    ((high G p.q p.τ).card : ℝ) ≤ p.τ*p.q^2 ∧
    (∑ v ∈ high G p.q p.τ, (G.degree v : ℝ)) ≤ (1+p.τ)*p.τ*p.q^3 ∧
    (∑ v ∈ high G p.q p.τ, (G.degree v : ℝ)^2) ≤ (1+p.τ)^2*p.τ*p.q^4 := by
  let X := high G p.q p.τ
  have hlocal (v : V) (hv : v ∈ X) :
      p.τ^2*p.q^2 ≤ ((G.degree v : ℝ)-p.q)^2 ∧
      p.τ^2*p.q*(G.degree v : ℝ) ≤ (1+p.τ)*((G.degree v : ℝ)-p.q)^2 ∧
      p.τ^2*(G.degree v : ℝ)^2 ≤ (1+p.τ)^2*((G.degree v : ℝ)-p.q)^2 := by
    have hd := ((mem_high G p.q p.τ v).mp hv).le
    have hq := p.q_pos.le
    have ht := p.tau_nonneg
    have hd0 : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
    have hr : 0 ≤ (G.degree v : ℝ)-p.q := by nlinarith [mul_nonneg ht hq]
    constructor
    · have h := mul_self_le_mul_self (mul_nonneg ht hq)
        (show p.τ*p.q ≤ (G.degree v : ℝ)-p.q by linarith)
      nlinarith
    constructor
    · have h₁ : 0 ≤ (G.degree v : ℝ)-(1+p.τ)*p.q := by linarith
      have h₂ : 0 ≤ (1+p.τ)*(G.degree v : ℝ)-p.q := by nlinarith [mul_nonneg ht hd0]
      nlinarith [mul_nonneg h₁ h₂]
    · have hl : p.τ*(G.degree v : ℝ) ≤ (1+p.τ)*((G.degree v : ℝ)-p.q) := by nlinarith
      have hs := mul_self_le_mul_self (mul_nonneg ht hd0) hl
      nlinarith
  have hV : (∑ v ∈ X, ((G.degree v : ℝ)-p.q)^2) ≤ p.τ^3*p.q^4 :=
    (variance_on_high_le G p.q p.τ).trans hvar
  have h₁ := Finset.sum_le_sum (fun v hv => (hlocal v hv).1)
  have h₂ := Finset.sum_le_sum (fun v hv => (hlocal v hv).2.1)
  have h₃ := Finset.sum_le_sum (fun v hv => (hlocal v hv).2.2)
  simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at h₁ h₂ h₃
  have h₁' : (p.τ^2*p.q^2) * (X.card : ℝ) ≤
      (p.τ^2*p.q^2) * (p.τ*p.q^2) := by nlinarith [hV]
  have h₂' : (p.τ^2*p.q) * (∑ v ∈ X, (G.degree v : ℝ)) ≤
      (p.τ^2*p.q) * ((1+p.τ)*p.τ*p.q^3) := by
    have h := mul_le_mul_of_nonneg_left hV (show 0 ≤ 1+p.τ by linarith [p.tau_nonneg])
    nlinarith
  have h₃' : p.τ^2 * (∑ v ∈ X, (G.degree v : ℝ)^2) ≤
      p.τ^2 * ((1+p.τ)^2*p.τ*p.q^4) := by
    have h := mul_le_mul_of_nonneg_left hV (sq_nonneg (1+p.τ))
    nlinarith
  exact ⟨le_of_mul_le_mul_left h₁' (mul_pos (pow_pos p.tau_pos 2) (pow_pos p.q_pos 2)),
    le_of_mul_le_mul_left h₂' (mul_pos (pow_pos p.tau_pos 2) p.q_pos),
    le_of_mul_le_mul_left h₃' (pow_pos p.tau_pos 2)⟩

end BoundaryCriterionDepFanoWeakPair
