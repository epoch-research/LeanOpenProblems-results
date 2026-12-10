import Submission.TreeBasic
import Submission.Encoding

/-!
# Determinant and order of the tree Laplacian quotient

The downward matrix is recursively block triangular, with determinant `2^m`.
Its response to the root vector halves at each edge.  The leaf pairing of that
response is `mass / 2`, so the rank-one determinant identity gives the exact
Laplacian determinant.  All statements include the empty tree.

The quotient statements use the raw quotient type, definitionally the
`CodeGroup` of `Submission.TreeKernel`, avoiding a dependency on that module.
-/

namespace Erdos1.TreeCodes

open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The recursive Kraft mass is nonnegative, including for the empty tree. -/
theorem mass_nonneg (t : Tree) : 0 ≤ mass t := by
  induction t with
  | empty => norm_num [mass]
  | leaf => norm_num [mass]
  | node l r hl hr => exact div_nonneg (add_nonneg hl hr) (by norm_num)

/-- The recursive Kraft mass is at most one, even when children are missing. -/
theorem mass_le_one (t : Tree) : mass t ≤ 1 := by
  induction t with
  | empty => norm_num [mass]
  | leaf => norm_num [mass]
  | node l r hl hr =>
    change (mass l + mass r) / 2 ≤ 1
    linarith

namespace DetAux

lemma downward_node (l r : Tree) :
    downward (.node l r) =
      Matrix.fromBlocks (fun (_ _ : Unit) => (2 : ℤ)) 0
        (fun (i : Vertex l ⊕ Vertex r) (_ : Unit) =>
          Sum.elim (fun x => -rootVector l x) (fun x => -rootVector r x) i)
        (Matrix.fromBlocks (downward l) 0 0 (downward r)) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl

end DetAux

/-- Removing leaf-to-root feedback leaves determinant two per retained vertex. -/
theorem downward_det (t : Tree) :
    (downward t).det = (2 : ℤ) ^ Fintype.card (Vertex t) := by
  induction t with
  | empty =>
    let : IsEmpty (Vertex .empty) := inferInstanceAs (IsEmpty Empty)
    rw [Matrix.det_isEmpty, Fintype.card_eq_zero, pow_zero]
  | leaf =>
    let : Unique (Vertex .leaf) := inferInstanceAs (Unique Unit)
    rw [Matrix.det_unique, Fintype.card_unique, pow_one]
    rfl
  | node l r hl hr =>
    have hd : vertexDecidableEq (.node l r) =
        (inferInstance : DecidableEq (Unit ⊕ (Vertex l ⊕ Vertex r))) := Subsingleton.elim _ _
    rw [DetAux.downward_node, hd, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, hl, hr]
    simp only [Vertex, Fintype.card_sum, Fintype.card_unique, pow_add, pow_one]

namespace DetAux

/-- The downward response to a unit source at the root: `2^(-depth-1)`. -/
def rootResponse : (t : Tree) → Vertex t → ℝ
  | .empty, x => nomatch x
  | .leaf, _ => 1 / 2
  | .node _ _, .inl _ => 1 / 2
  | .node l _, .inr (.inl x) => rootResponse l x / 2
  | .node _ r, .inr (.inr x) => rootResponse r x / 2

lemma sum_node (l r : Tree) (f : Vertex (.node l r) → ℝ) :
    ∑ x, f x = f (.inl ()) + (∑ x : Vertex l, f (.inr (.inl x))) +
      ∑ x : Vertex r, f (.inr (.inr x)) := by
  change Unit ⊕ (Vertex l ⊕ Vertex r) → ℝ at f
  change (∑ x : Unit ⊕ (Vertex l ⊕ Vertex r), f x) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  ring

lemma downward_mulVec_rootResponse (t : Tree) :
    ((downward t).map (fun z : ℤ => (z : ℝ))).mulVec (rootResponse t) =
      fun x => (rootVector t x : ℝ) := by
  induction t with
  | empty => ext x; exact nomatch x
  | leaf =>
    ext x
    change (∑ j : Unit, ((2 : ℤ) : ℝ) * (1 / 2)) = ((1 : ℤ) : ℝ)
    norm_num
  | node l r hl hr =>
    ext x
    rcases x with x | (x | x)
    · change (∑ j : Vertex (.node l r),
        (downward (.node l r) (.inl x) j : ℝ) * rootResponse (.node l r) j) = ((1 : ℤ) : ℝ)
      rw [sum_node]
      norm_num [downward, rootResponse]
    · have hx := congrFun hl x
      change (∑ j : Vertex l, (downward l x j : ℝ) * rootResponse l j) =
        (rootVector l x : ℝ) at hx
      change (∑ j : Vertex (.node l r),
        (downward (.node l r) (.inr (.inl x)) j : ℝ) * rootResponse (.node l r) j) = ((0 : ℤ) : ℝ)
      rw [sum_node]
      simp only [downward, rootResponse, Int.cast_neg, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, hx]
      ring
    · have hx := congrFun hr x
      change (∑ j : Vertex r, (downward r x j : ℝ) * rootResponse r j) =
        (rootVector r x : ℝ) at hx
      change (∑ j : Vertex (.node l r),
        (downward (.node l r) (.inr (.inr x)) j : ℝ) * rootResponse (.node l r) j) = ((0 : ℤ) : ℝ)
      rw [sum_node]
      simp only [downward, rootResponse, Int.cast_neg, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, hx]
      ring

lemma leafVector_dot_rootResponse (t : Tree) :
    (fun x => (leafVector t x : ℝ)) ⬝ᵥ rootResponse t = mass t / 2 := by
  induction t with
  | empty =>
    change (∑ x : Empty, _) = (0 : ℝ) / 2
    simp
  | leaf =>
    change (∑ x : Unit, ((1 : ℤ) : ℝ) * (1 / 2)) = 1 / 2
    simp
  | node l r hl hr =>
    change (∑ x : Vertex (.node l r),
      (leafVector (.node l r) x : ℝ) * rootResponse (.node l r) x) = _
    rw [sum_node]
    simp only [leafVector, rootResponse, Int.cast_zero, zero_mul, zero_add]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← Finset.sum_div]
    change ((fun x => (leafVector l x : ℝ)) ⬝ᵥ rootResponse l) / 2 +
      ((fun x => (leafVector r x : ℝ)) ⬝ᵥ rootResponse r) / 2 = _
    rw [hl, hr]
    simp only [mass]
    ring

lemma laplacian_factorization (t : Tree) :
    (laplacian t).map (fun z : ℤ => (z : ℝ)) =
      (downward t).map (fun z : ℤ => (z : ℝ)) *
        (1 - Matrix.vecMulVec (rootResponse t) (fun x => (leafVector t x : ℝ))) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, downward_mulVec_rootResponse]
  ext i j
  simp [laplacian, Matrix.vecMulVec]

lemma det_one_sub_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) :
    (1 - Matrix.vecMulVec u v).det = 1 - v ⬝ᵥ u := by
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_sub_mul_comm, Matrix.det_unique]
  simp

end DetAux

/-- Exact real-valued determinant formula for every retained binary tree. -/
theorem laplacian_det_real (t : Tree) :
    ((laplacian t).det : ℝ) =
      (2 : ℝ) ^ Fintype.card (Vertex t) * (1 - mass t / 2) := by
  rw [Int.cast_det, DetAux.laplacian_factorization, Matrix.det_mul,
    DetAux.det_one_sub_vecMulVec, DetAux.leafVector_dot_rootResponse,
    ← Int.cast_det, downward_det]
  simp only [Int.cast_pow, Int.cast_ofNat]

/-- The integer Laplacian determinant is strictly positive. -/
theorem laplacian_det_pos (t : Tree) : 0 < (laplacian t).det := by
  have h : (0 : ℝ) < ((laplacian t).det : ℝ) := by
    rw [laplacian_det_real]
    exact mul_pos (by positivity) (by linarith [mass_le_one t])
  exact_mod_cast h

/-- In particular, the tree Laplacian is nonsingular. -/
theorem laplacian_det_ne_zero (t : Tree) : (laplacian t).det ≠ 0 :=
  ne_of_gt (laplacian_det_pos t)

/-- The Laplacian has no nonzero integer kernel vector. -/
theorem laplacian_mulVec_injective (t : Tree) : Function.Injective (laplacian t).mulVec :=
  Matrix.mulVec_injective_of_det_ne_zero (laplacian_det_ne_zero t)

/-- The raw quotient is definitionally the `CodeGroup` in `TreeKernel`. -/
instance laplacianQuotientFinite (t : Tree) :
    Finite ((Vertex t → ℤ) ⧸ LinearMap.range (laplacian t).mulVecLin) :=
  Erdos1.Encoding.finite_quotient_range_mulVec (laplacian t) (laplacian_det_ne_zero t)

/-- Exact natural cardinality of the Laplacian quotient. -/
theorem laplacian_quotient_card (t : Tree) :
    Nat.card ((Vertex t → ℤ) ⧸ LinearMap.range (laplacian t).mulVecLin) =
      (laplacian t).det.natAbs :=
  Erdos1.Encoding.card_quotient_range_mulVec (laplacian t) (laplacian_det_ne_zero t)

/-- The quotient order, in the real-valued form used by the encoding bridge. -/
theorem laplacian_quotient_card_real (t : Tree) :
    (Nat.card ((Vertex t → ℤ) ⧸ LinearMap.range (laplacian t).mulVecLin) : ℝ) =
      (2 : ℝ) ^ Fintype.card (Vertex t) * (1 - mass t / 2) := by
  rw [laplacian_quotient_card, Nat.cast_natAbs, abs_of_pos (laplacian_det_pos t),
    laplacian_det_real]

/-- Exact code order relative to the full binary-input cube. -/
theorem laplacian_quotient_card_ratio (t : Tree) :
    (Nat.card ((Vertex t → ℤ) ⧸ LinearMap.range (laplacian t).mulVecLin) : ℝ) /
        (2 : ℝ) ^ Fintype.card (Vertex t) = 1 - mass t / 2 := by
  rw [laplacian_quotient_card_real]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))

/-- The normalized order including the extra physical-lift bit. -/
theorem laplacian_quotient_card_ratio_succ (t : Tree) :
    (Nat.card ((Vertex t → ℤ) ⧸ LinearMap.range (laplacian t).mulVecLin) : ℝ) /
        (2 : ℝ) ^ (Fintype.card (Vertex t) + 1) = (1 - mass t / 2) / 2 := by
  rw [laplacian_quotient_card_real, pow_succ]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))

end

end Erdos1.TreeCodes
