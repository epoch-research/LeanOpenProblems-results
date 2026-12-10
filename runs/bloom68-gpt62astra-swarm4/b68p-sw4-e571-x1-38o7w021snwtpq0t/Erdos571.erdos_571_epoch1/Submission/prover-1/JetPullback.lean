import Submission.Hermite
import Submission.ZeroBound

/-!
# Regular zeros under coordinate substitution

Each coordinate of an equation can read an unknown or a fixed scalar. Pulling the equation
back to the unknowns preserves the degree bound and pulls its directional derivative back
along the corresponding motion. In particular, different coordinates may read the same unknown.
-/

namespace Erdos571

open MvPolynomial

variable {V J K : Type*}

/-- The point read by an equation: unknowns take their assigned values, constants stay fixed. -/
def jetPoint (s : J → V ⊕ K) (x : V → K) : J → K :=
  Sum.elim x id ∘ s

/-- The induced motion of the coordinates: unknowns move with `h`, constants do not move. -/
def jetMotion [Zero K] (s : J → V ⊕ K) (h : V → K) : J → K :=
  Sum.elim h (fun _ => 0) ∘ s

section Pullback

variable [CommSemiring K]

/-- Substitute `X v` at a variable position and `C a` at a fixed position. -/
noncomputable def jetPullback (s : J → V ⊕ K) : MvPolynomial J K →ₐ[K] MvPolynomial V K :=
  aeval (Sum.elim X C ∘ s)

@[simp] theorem jetPullback_C (s : J → V ⊕ K) (a : K) :
    jetPullback s (C a) = C a := aeval_C _ _

@[simp] theorem jetPullback_X (s : J → V ⊕ K) (j : J) :
    jetPullback s (X j) = Sum.elim X C (s j) := aeval_X _ _

/-- Evaluating a pullback amounts to evaluating at the substituted point. -/
@[simp] theorem eval_jetPullback (s : J → V ⊕ K) (x : V → K) (p : MvPolynomial J K) :
    eval x (jetPullback s p) = eval (jetPoint s x) p := by
  change aeval x (aeval _ p) = aeval (jetPoint s x) p
  rw [comp_aeval_apply]
  apply congrArg (fun y : J → K => aeval y p)
  funext j
  cases e : s j <;> simp [jetPoint, e]

/-- Each substituted coordinate has degree at most one, so the image of each monomial
has degree at most its original exponent sum. -/
theorem totalDegree_jetPullback_le [Nontrivial K] (s : J → V ⊕ K) (p : MvPolynomial J K) :
    (jetPullback s p).totalDegree ≤ p.totalDegree := by
  classical
  have hc (j : J) : (Sum.elim X C (s j) : MvPolynomial V K).totalDegree ≤ 1 := by
    cases s j <;> simp
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [jetPullback, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hd)
  apply Finset.sum_le_sum
  intro j _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d j) (hc j))

end Pullback

variable [Field K] [Fintype V]

/-- The directional derivative is homogeneous in its direction. -/
@[simp] theorem directionalEval_smul_dir (x h : V → K) (a : K) (p : MvPolynomial V K) :
    directionalEval x (a • h) p = a * directionalEval x h p := by
  simp only [directionalEval, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

variable [Fintype J]

/-- Chain rule for a coordinate pullback. The product rule counts every occurrence,
even when multiple coordinates are replaced by the same unknown. -/
@[simp] theorem directionalEval_jetPullback (s : J → V ⊕ K) (x h : V → K)
    (p : MvPolynomial J K) :
    directionalEval x h (jetPullback s p) = directionalEval (jetPoint s x) (jetMotion s h) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, directionalEval_add, hp, hq]
  | mul_X p j hp =>
    have hj : directionalEval x h (jetPullback s (X j)) = jetMotion s h j := by
      rw [jetPullback_X]
      cases e : s j <;> simp [jetMotion, e]
    simp only [map_mul, directionalEval_mul, hp, eval_jetPullback, eval_X, hj, directionalEval_X]

/-- The square Jacobian has nonzero determinant exactly when the directional equations
have trivial common kernel. -/
theorem directionalEval_regular_iff_det_ne_zero [DecidableEq V]
    (P : V → MvPolynomial V K) (x : V → K) :
    (∀ h : V → K, (∀ i, directionalEval x h (P i) = 0) → h = 0) ↔
      Matrix.det (fun i j => eval x (pderiv j (P i))) ≠ 0 := by
  let A : Matrix V V K := fun i j => eval x (pderiv j (P i))
  have hrow (h : V → K) (i : V) : A.mulVec h i = directionalEval x h (P i) :=
    Finset.sum_congr rfl fun j _ => mul_comm (A i j) (h j)
  change _ ↔ A.det ≠ 0
  constructor
  · intro hreg hdet
    obtain ⟨h, hn, hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := A)).2 hdet
    exact hn (hreg h (fun i => (hrow h i).symm.trans (congrFun hz i)))
  · intro hdet h hh
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := A) (v := h) hdet
    funext i
    exact (hrow h i).trans (hh i)

/-- A uniform bound for regular good solutions of a coordinate-substituted square system.
The finite-field case needs no assumption on the field size; in fact the bound holds over
any field. -/
theorem card_regular_good_solutions_le (s : V → J → V ⊕ K) (Q : V → MvPolynomial J K)
    (D : ℕ) (hD : ∀ i, (Q i).totalDegree ≤ D) :
    Nat.card {x : V → K // (∀ i, eval (jetPoint (s i) x) (Q i) = 0) ∧
      ∀ h : V → K, (∀ i, directionalEval (jetPoint (s i) x) (jetMotion (s i) h) (Q i) = 0) →
        h = 0} ≤ (1 + Fintype.card V * D) ^ Fintype.card V := by
  classical
  simpa only [← directionalEval_regular_iff_det_ne_zero, eval_jetPullback,
    directionalEval_jetPullback] using card_nonsingular_zeros_le
      (fun i => jetPullback (s i) (Q i)) D (fun i => (totalDegree_jetPullback_le ..).trans (hD i))

end Erdos571
