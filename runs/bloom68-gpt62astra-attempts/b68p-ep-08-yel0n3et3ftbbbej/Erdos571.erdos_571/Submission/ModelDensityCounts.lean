import Submission.AlgebraicModel

/-!
# Coefficient counts for the bipartite algebraic model

Candidate edges are ordered pairs: the first endpoint is always in the left part.
Randomness here means counting *all* assignments to the model's coefficient slots.
-/

noncomputable section
open scoped Classical
open Finset

namespace Erdos571.ModelDensity
open Model

abbrev Assignment (a b d : ℕ) (K : Type) := Fin (Ncoeff a b d) → K
abbrev Candidate (b : ℕ) (K : Type) := Point b K × Point b K

variable {a b d : ℕ} {K : Type} [Field K]

def present (c : Assignment a b d K) (e : Candidate b K) : Prop := zeroAt c e.1 e.2

def indicator (e : Candidate b K) (c : Assignment a b d K) : ℝ := if present c e then 1 else 0

variable [Fintype K]

/-- Clearing denominators in the joint probability that all the candidate edges in
`S` are present. Distinct edges are distinct affine nodes even if they share an endpoint. -/
theorem count_present (S : Finset (Candidate b K)) (hS : S.card - 1 ≤ d) :
    (univ.filter (fun c : Assignment a b d K => ∀ e ∈ S, present c e)).card *
        (Fintype.card K) ^ (a * S.card) = Fintype.card (Assignment a b d K) := by
  classical
  let x (j : ↥S) := Sum.elim j.val.1 j.val.2
  have hx : Function.Injective x := by
    intro i j h
    exact Subtype.ext (Prod.ext (funext fun u => congrFun h (.inl u))
      (funext fun u => congrFun h (.inr u)))
  let r (j : ↥S) (m : Mono b d) := row j.val.1 j.val.2 m
  have hr : LinearIndependent K r := BukhConlonCore.evaluation_rows_independent x hx d
    (by simpa only [Fintype.card_coe] using hS)
  let A : Matrix (Fin a × ↥S) (Coeff a b d) K := fun ij im =>
    if ij.1 = im.1 then r ij.2 im.2 else 0
  have hA : LinearIndependent K A.row := BukhConlonCore.independent_blocks r hr
  have hrow (v : Coeff a b d → K) (i : Fin a) (j : ↥S) :
      A.mulVec v (i, j) = ∑ m : Mono b d, row j.val.1 j.val.2 m * v (i, m) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, A, r, ite_mul, sum_ite_irrel]
  let reindex : Assignment a b d K ≃ (Coeff a b d → K) :=
    Equiv.arrowCongr (Fintype.equivFin (Coeff a b d)).symm (Equiv.refl K)
  let P (c : Assignment a b d K) := ∀ e ∈ S, present c e
  have he (c : Assignment a b d K) : P c ↔ A.mulVec (reindex c) = 0 := by
    constructor
    · intro h
      funext ⟨i, j⟩
      rw [hrow]
      exact h j.val j.property i
    · intro h e he i
      exact (hrow (reindex c) i ⟨e, he⟩).symm.trans (congrFun h (i, ⟨e, he⟩))
  have hcard := Nat.card_congr (Equiv.subtypeEquiv (p := P)
    (q := fun v => A.mulVec v = 0) reindex he)
  have hcount := BukhConlonCore.count_zero_assignments A hA
  rw [← hcard] at hcount
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, Fintype.card_fun, filter_mem_eq_inter, univ_inter,
    Ncoeff, Assignment, P] using hcount

/-- Real-valued joint indicator sum; for one and two edges this gives exactly
`|Ω| p` and `|Ω| p²`, respectively. -/
theorem sum_joint (S : Finset (Candidate b K)) (hS : S.card - 1 ≤ d) :
    (∑ c : Assignment a b d K, if ∀ e ∈ S, present c e then (1 : ℝ) else 0) =
      Fintype.card (Assignment a b d K) * (((Fintype.card K : ℝ) ^ a)⁻¹) ^ S.card := by
  classical
  rw [sum_boole, inv_pow, ← div_eq_mul_inv, ← pow_mul]
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast count_present (a := a) S hS

theorem sum_indicator (e : Candidate b K) :
    ∑ c : Assignment a b d K, indicator e c =
      Fintype.card (Assignment a b d K) * ((Fintype.card K : ℝ) ^ a)⁻¹ := by
  simpa [indicator] using sum_joint (a := a) (d := d) {e} (by simp)

theorem sum_indicator_mul (hd : 0 < d) (e f : Candidate b K) :
    ∑ c : Assignment a b d K, indicator e c * indicator f c =
      Fintype.card (Assignment a b d K) *
        (if e = f then ((Fintype.card K : ℝ) ^ a)⁻¹ else (((Fintype.card K : ℝ) ^ a)⁻¹)^2) := by
  classical
  by_cases hef : e = f
  · subst f
    have hid (c : Assignment a b d K) : indicator e c * indicator e c = indicator e c := by
      by_cases h : present c e <;> simp [indicator, h]
    simpa only [hid, if_true, eq_self] using sum_indicator (a := a) (d := d) e
  · have hprod (c : Assignment a b d K) : indicator e c * indicator f c =
        if present c e ∧ present c f then 1 else 0 := by
      by_cases h : present c e <;> by_cases h' : present c f <;> simp [indicator, h, h']
    simpa [hprod, hef] using sum_joint (a := a) (d := d) {e, f} (by simp [hef]; omega)

end Erdos571.ModelDensity
