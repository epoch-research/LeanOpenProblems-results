import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Plane partition: PolarTurn -/
noncomputable section
namespace Erdos104.Polar
local notation "Pt" => Fin 2 → ℝ
local notation "Poly" => MvPolynomial (Fin 2) ℝ
private theorem denom_pos (t : ℝ) : 0 < 1 + t * t := by nlinarith [sq_nonneg t]
def scale (t : ℝ) : ℝ := (Real.sqrt (1 + t * t))⁻¹
theorem scale_pos (t : ℝ) : 0 < scale t := inv_pos.mpr (Real.sqrt_pos.2 (denom_pos t))
@[simp] theorem scale_neg (t : ℝ) : scale (-t) = scale t := by simp [scale]
theorem scale_sq_mul (t : ℝ) : scale t ^ 2 * (1 + t * t) = 1 := by
  rw [scale, inv_pow, Real.sq_sqrt (denom_pos t).le, inv_mul_cancel₀ (denom_pos t).ne']
private def coords {A : Type*} [CommRing A] (s t : A) (x : Fin 2 → A) : Fin 2 → A :=
  ![s * (x 0 + t * x 1), s * (x 1 - t * x 0)]
private theorem coords_left_inv (t : ℝ) (x : Pt) :
    coords (scale (-t)) (-t) (coords (scale t) t x) = x := by
  funext i
  fin_cases i <;> simp [coords]
  · linear_combination x 0 * scale_sq_mul t
  · linear_combination x 1 * scale_sq_mul t
def rot (t : ℝ) : Pt ≃ₗ[ℝ] Pt where
  toFun := coords (scale t) t
  invFun := coords (scale (-t)) (-t)
  left_inv := coords_left_inv t
  right_inv := fun x => by simpa only [neg_neg] using coords_left_inv (-t) x
  map_add' x y := by
    funext i
    fin_cases i <;> simp [coords] <;> ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [coords] <;> ring
@[simp] theorem rot_apply_zero (t : ℝ) (x : Pt) : rot t x 0 = scale t * (x 0 + t * x 1) := rfl
@[simp] theorem rot_apply_one (t : ℝ) (x : Pt) : rot t x 1 = scale t * (x 1 - t * x 0) := rfl
theorem rot_symm (t : ℝ) : (rot t).symm = rot (-t) := LinearEquiv.ext fun _ => rfl
def normSq (x : Pt) : ℝ := x 0 ^ 2 + x 1 ^ 2
def distSq (x y : Pt) : ℝ := normSq (x - y)
@[simp] theorem normSq_rot (t : ℝ) (x : Pt) : normSq (rot t x) = normSq x := by
  simp only [normSq, rot_apply_zero, rot_apply_one]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * scale_sq_mul t
@[simp] theorem distSq_rot (t : ℝ) (x y : Pt) : distSq (rot t x) (rot t y) = distSq x y := by
  simp only [distSq, ← map_sub, normSq_rot]
@[simp] theorem normSq_rot_symm (t : ℝ) (x : Pt) : normSq ((rot t).symm x) = normSq x := by
  rw [rot_symm, normSq_rot]
@[simp] theorem distSq_rot_symm (t : ℝ) (x y : Pt) :
    distSq ((rot t).symm x) ((rot t).symm y) = distSq x y := by rw [rot_symm, distSq_rot]
def frameFinset (t : ℝ) (S : Finset Pt) : Finset Pt := S.map (rot t).symm.toEquiv.toEmbedding
@[simp] theorem mem_frameFinset {t : ℝ} {S : Finset Pt} {x : Pt} :
    x ∈ frameFinset t S ↔ rot t x ∈ S := Finset.mem_map_equiv
@[simp] theorem card_frameFinset (t : ℝ) (S : Finset Pt) : (frameFinset t S).card = S.card :=
  Finset.card_map _
open MvPolynomial
private def subst (t : ℝ) : Poly →ₐ[ℝ] Poly := aeval (coords (C (scale t)) (C t) X)
private theorem eval_subst (t : ℝ) (x : Pt) (f : Poly) :
    eval x (subst t f) = eval (rot t x) f := by
  change aeval x (aeval (coords (C (scale t)) (C t) X) f) = aeval (rot t x) f
  rw [comp_aeval_apply]
  apply congrArg (fun y : Pt => aeval y f)
  funext i
  fin_cases i <;> simp [coords]
private theorem subst_comp_neg (t : ℝ) : (subst t).comp (subst (-t)) = AlgHom.id ℝ Poly := by
  apply AlgHom.ext
  intro f
  apply MvPolynomial.funext
  intro x
  change eval x (subst t (subst (-t) f)) = eval x f
  rw [eval_subst, eval_subst, ← rot_symm t, LinearEquiv.symm_apply_apply]
def turn (t : ℝ) : Poly ≃ₐ[ℝ] Poly :=
  AlgEquiv.ofAlgHom (subst t) (subst (-t)) (subst_comp_neg t)
    (by simpa only [neg_neg] using subst_comp_neg (-t))
theorem turn_symm (t : ℝ) : (turn t).symm = turn (-t) := AlgEquiv.ext fun _ => rfl
@[simp] theorem turn_C (t a : ℝ) : turn t (C a) = C a := (turn t).commutes a
@[simp] theorem turn_X_zero (t : ℝ) : turn t (X 0) = C (scale t) * (X 0 + C t * X 1) :=
  aeval_X _ _
@[simp] theorem turn_X_one (t : ℝ) : turn t (X 1) = C (scale t) * (X 1 - C t * X 0) :=
  aeval_X _ _
@[simp] theorem eval_turn (t : ℝ) (x : Pt) (f : Poly) : eval x (turn t f) = eval (rot t x) f :=
  eval_subst t x f
@[simp] theorem eval_turn_rot_symm (t : ℝ) (x : Pt) (f : Poly) :
    eval ((rot t).symm x) (turn t f) = eval x f := by rw [eval_turn, LinearEquiv.apply_symm_apply]
theorem eval_turn_eq_zero_iff (t : ℝ) (x : Pt) (f : Poly) :
    eval x (turn t f) = 0 ↔ eval (rot t x) f = 0 := by rw [eval_turn]
private theorem totalDegree_turn_X_le (t : ℝ) (i : Fin 2) : (turn t (X i)).totalDegree ≤ 1 := by
  have cMul (r : ℝ) (p : Poly) : (C r * p).totalDegree ≤ p.totalDegree := by
    simpa only [totalDegree_C, zero_add] using totalDegree_mul (C r) p
  have h (j : Fin 2) : (C t * (X j : Poly)).totalDegree ≤ 1 :=
    (cMul ..).trans (totalDegree_X _).le
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [turn_X_zero]
    exact (cMul ..).trans <| (totalDegree_add ..).trans <| max_le (totalDegree_X _).le (h _)
  · rw [turn_X_one]
    exact (cMul ..).trans <| (totalDegree_sub ..).trans <| max_le (totalDegree_X _).le (h _)
theorem totalDegree_turn_le (t : ℝ) (f : Poly) : (turn t f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  simp only [monomial_eq, map_mul, turn_C, Finsupp.prod, map_prod, map_pow]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (le_totalDegree hm)
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left _ (totalDegree_turn_X_le t i)).trans_eq (Nat.mul_one _))
@[simp] theorem totalDegree_turn (t : ℝ) (f : Poly) : (turn t f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_turn_le t f) ?_
  simpa only [← turn_symm t, AlgEquiv.symm_apply_apply] using totalDegree_turn_le (-t) (turn t f)
private theorem pderiv_one_turn_X (t : ℝ) (i : Fin 2) :
    pderiv 1 (turn t (X i)) = C (scale t) * turn t (C t * pderiv 0 (X i) + pderiv 1 (X i)) := by
  fin_cases i <;> simp
theorem pderiv_one_turn (t : ℝ) (f : Poly) :
    pderiv 1 (turn t f) = C (scale t) * turn t (C t * pderiv 0 f + pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, map_mul, hf, hg, turn_C]; ring
  | mul_X f i hf => simp only [map_mul, pderiv_mul, hf, pderiv_one_turn_X, map_add, turn_C]; ring
theorem eval_pderiv_one_turn_eq_zero_iff (t : ℝ) (x : Pt) (f : Poly) :
    eval x (pderiv 1 (turn t f)) = 0 ↔ eval (rot t x) (C t * pderiv 0 f + pderiv 1 f) = 0 := by
  rw [pderiv_one_turn, map_mul, eval_C, eval_turn, mul_eq_zero, or_iff_right (scale_pos t).ne']
end Erdos104.Polar
