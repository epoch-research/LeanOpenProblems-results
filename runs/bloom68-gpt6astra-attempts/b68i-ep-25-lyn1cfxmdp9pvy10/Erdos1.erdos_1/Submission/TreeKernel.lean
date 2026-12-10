import Submission.TreeBasic
import Submission.Encoding

/-!
# The integer tree-output code and its ternary kernel

The quotient is by the reduced column Laplacian.  An exact integer correction
proves factorization through the output map.  The bounded-flow proof includes
empty subtrees, which account for all missing-child boundary terms.
-/

namespace Erdos1.TreeCodes

open scoped BigOperators

noncomputable section

namespace Kernel

@[simp] lemma leafSum_empty (e : Vertex .empty → ℤ) : leafSum .empty e = 0 := by
  unfold leafSum
  exact Finset.sum_eq_zero (fun x _ => nomatch x)

@[simp] lemma leafSum_leaf (e : Vertex .leaf → ℤ) : leafSum .leaf e = e () := by
  unfold leafSum
  change (∑ x : Unit, e ()) = e ()
  exact Fintype.sum_unique _

lemma leafSum_node (l r : Tree) (e : Vertex (.node l r) → ℤ) :
    leafSum (.node l r) e =
      leafSum l (fun x => e (.inr (.inl x))) +
      leafSum r (fun x => e (.inr (.inr x))) := by
  unfold leafSum
  change (∑ x : Leaf l ⊕ Leaf r, e (leafEmbed (.node l r) x)) = _
  rw [Fintype.sum_sum_type]
  rfl

lemma leafSum_add (t : Tree) (e f : Vertex t → ℤ) :
    leafSum t (e + f) = leafSum t e + leafSum t f := by
  simp [leafSum, Finset.sum_add_distrib]

lemma leafSum_smul (t : Tree) (a : ℤ) (e : Vertex t → ℤ) :
    leafSum t (a • e) = a * leafSum t e := by
  simp [leafSum, Finset.mul_sum]

lemma leafSum_neg (t : Tree) (e : Vertex t → ℤ) :
    leafSum t (-e) = -leafSum t e := by
  simp [leafSum]

lemma output_add (t : Tree) (e f : Vertex t → ℤ) :
    output t (e + f) = output t e + output t f := by
  induction t with
  | empty => ext x; exact nomatch x
  | leaf => ext x; exact nomatch x
  | node l r hl hr =>
    funext x
    rcases x with u | (x | x)
    · cases u
      change (e (.inl ()) + f (.inl ())) +
        leafSum l ((fun x => e (.inr (.inl x))) + (fun x => f (.inr (.inl x)))) -
        leafSum r ((fun x => e (.inr (.inr x))) + (fun x => f (.inr (.inr x)))) =
        (e (.inl ()) + leafSum l (fun x => e (.inr (.inl x))) -
          leafSum r (fun x => e (.inr (.inr x)))) +
        (f (.inl ()) + leafSum l (fun x => f (.inr (.inl x))) -
          leafSum r (fun x => f (.inr (.inr x))))
      rw [leafSum_add, leafSum_add]
      ring
    · exact congrFun (hl _ _) x
    · exact congrFun (hr _ _) x

lemma output_smul (t : Tree) (a : ℤ) (e : Vertex t → ℤ) :
    output t (a • e) = a • output t e := by
  induction t with
  | empty => ext x; exact nomatch x
  | leaf => ext x; exact nomatch x
  | node l r hl hr =>
    funext x
    rcases x with u | (x | x)
    · cases u
      change a * e (.inl ()) +
        leafSum l (a • (fun x => e (.inr (.inl x)))) -
        leafSum r (a • (fun x => e (.inr (.inr x)))) =
        a * (e (.inl ()) + leafSum l (fun x => e (.inr (.inl x))) -
          leafSum r (fun x => e (.inr (.inr x))))
      rw [leafSum_smul, leafSum_smul]
      ring
    · exact congrFun (hl _) x
    · exact congrFun (hr _) x

lemma sum_node (l r : Tree) (f : Vertex (.node l r) → ℤ) :
    ∑ x, f x = f (.inl ()) + (∑ x : Vertex l, f (.inr (.inl x))) +
      ∑ x : Vertex r, f (.inr (.inr x)) := by
  change Unit ⊕ (Vertex l ⊕ Vertex r) → ℤ at f
  change (∑ x : Unit ⊕ (Vertex l ⊕ Vertex r), f x) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  ring

lemma downward_leaf (k : Vertex .leaf → ℤ) :
    (downward .leaf).mulVec k () = 2 * k () := by
  change (∑ x : Unit, 2 * k x) = 2 * k ()
  exact Fintype.sum_unique _

lemma theta_leaf (e : Vertex .leaf → ℤ) :
    (theta .leaf).mulVec e () = e () := by
  change Unit → ℤ at e
  change (∑ x : Unit, 1 * e x) = e ()
  simp only [Fintype.sum_unique, one_mul]

lemma downward_root (l r : Tree) (k : Vertex (.node l r) → ℤ) :
    (downward (.node l r)).mulVec k (.inl ()) = 2 * k (.inl ()) := by
  change (∑ j, downward (.node l r) (.inl ()) j * k j) = _
  rw [sum_node]
  simp [downward]

lemma downward_left (l r : Tree) (k : Vertex (.node l r) → ℤ) (x : Vertex l) :
    (downward (.node l r)).mulVec k (.inr (.inl x)) =
      (downward l).mulVec (fun y => k (.inr (.inl y))) x - rootVector l x * k (.inl ()) := by
  change (∑ j, downward (.node l r) (.inr (.inl x)) j * k j) = _
  rw [sum_node]
  simp only [downward, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [Matrix.mulVec, dotProduct]
  ring

lemma downward_right (l r : Tree) (k : Vertex (.node l r) → ℤ) (x : Vertex r) :
    (downward (.node l r)).mulVec k (.inr (.inr x)) =
      (downward r).mulVec (fun y => k (.inr (.inr y))) x - rootVector r x * k (.inl ()) := by
  change (∑ j, downward (.node l r) (.inr (.inr x)) j * k j) = _
  rw [sum_node]
  simp only [downward, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [Matrix.mulVec, dotProduct]
  ring

lemma theta_root (l r : Tree) (e : Vertex (.node l r) → ℤ) :
    (theta (.node l r)).mulVec e (.inl ()) = e (.inl ()) := by
  change (∑ j, theta (.node l r) (.inl ()) j * e j) = _
  rw [sum_node]
  simp [theta]

lemma theta_left (l r : Tree) (e : Vertex (.node l r) → ℤ) (x : Vertex l) :
    (theta (.node l r)).mulVec e (.inr (.inl x)) =
      (theta l).mulVec (fun y => e (.inr (.inl y))) x - rootVector l x * e (.inl ()) := by
  change (∑ j, theta (.node l r) (.inr (.inl x)) j * e j) = _
  rw [sum_node]
  simp only [theta, zero_mul, Finset.sum_const_zero, add_zero]
  simp only [Matrix.mulVec, dotProduct]
  ring

lemma theta_right (l r : Tree) (e : Vertex (.node l r) → ℤ) (x : Vertex r) :
    (theta (.node l r)).mulVec e (.inr (.inr x)) =
      (theta r).mulVec (fun y => e (.inr (.inr y))) x := by
  change (∑ j, theta (.node l r) (.inr (.inr x)) j * e j) = _
  rw [sum_node]
  simp only [theta, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

lemma leafVector_dot (t : Tree) (e : Vertex t → ℤ) :
    (∑ x, leafVector t x * e x) = leafSum t e := by
  induction t with
  | empty =>
    rw [leafSum_empty]
    exact Finset.sum_eq_zero (fun x _ => nomatch x)
  | leaf =>
    rw [leafSum_leaf]
    change Unit → ℤ at e
    change (∑ x : Unit, 1 * e x) = e ()
    simp only [Fintype.sum_unique, one_mul]
  | node l r hl hr =>
    rw [sum_node, leafSum_node]
    simp only [leafVector, zero_mul, zero_add]
    rw [hl, hr]

lemma laplacian_apply (t : Tree) (k : Vertex t → ℤ) (x : Vertex t) :
    (laplacian t).mulVec k x =
      (downward t).mulVec k x - rootVector t x * leafSum t k := by
  change (∑ j, (downward t x j - rootVector t x * leafVector t j) * k j) =
    (∑ j, downward t x j * k j) - rootVector t x * leafSum t k
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ j, rootVector t x * leafVector t j * k j) =
    rootVector t x * ∑ j, leafVector t j * k j by
      simp only [Finset.mul_sum, mul_assoc]]
  rw [leafVector_dot]

/-- Insert the internal output coordinates, with zero at terminal vertices. -/
def internalLift : (t : Tree) → (Internal t → ℤ) → Vertex t → ℤ
  | .empty, _, v => nomatch v
  | .leaf, _, _ => 0
  | .node _ _, z, .inl _ => z (.inl ())
  | .node l _, z, .inr (.inl v) => internalLift l (fun i => z (.inr (.inl i))) v
  | .node _ r, z, .inr (.inr v) => internalLift r (fun i => z (.inr (.inr i))) v

lemma internalLift_add (t : Tree) (z w : Internal t → ℤ) :
    internalLift t (z + w) = internalLift t z + internalLift t w := by
  induction t with
  | empty => ext v; exact nomatch v
  | leaf => ext v; rfl
  | node l r hl hr =>
    funext v
    rcases v with u | (v | v)
    · cases u; rfl
    · exact congrFun (hl _ _) v
    · exact congrFun (hr _ _) v

lemma internalLift_smul (t : Tree) (a : ℤ) (z : Internal t → ℤ) :
    internalLift t (a • z) = a • internalLift t z := by
  induction t with
  | empty => ext v; exact nomatch v
  | leaf => ext v; change (0 : ℤ) = a * 0; simp
  | node l r hl hr =>
    funext v
    rcases v with u | (v | v)
    · cases u; rfl
    · exact congrFun (hl _) v
    · exact congrFun (hr _) v

def internalLiftLin (t : Tree) : (Internal t → ℤ) →ₗ[ℤ] (Vertex t → ℤ) where
  toFun := internalLift t
  map_add' := internalLift_add t
  map_smul' := internalLift_smul t

/-- The integer telescoping witness: negative terminal input at a leaf,
and negative right-subtree terminal sum at each internal vertex. -/
def correction : (t : Tree) → (Vertex t → ℤ) → Vertex t → ℤ
  | .empty, _, v => nomatch v
  | .leaf, e, _ => -e ()
  | .node _ r, e, .inl _ => -leafSum r (fun v => e (.inr (.inr v)))
  | .node l _, e, .inr (.inl v) => correction l (fun x => e (.inr (.inl x))) v
  | .node _ r, e, .inr (.inr v) => correction r (fun x => e (.inr (.inr x))) v

lemma leafSum_correction (t : Tree) (e : Vertex t → ℤ) :
    leafSum t (correction t e) = -leafSum t e := by
  induction t with
  | empty => simp only [leafSum_empty, neg_zero]
  | leaf => rw [leafSum_leaf, leafSum_leaf]; rfl
  | node l r hl hr =>
    rw [leafSum_node, leafSum_node]
    change leafSum l (correction l (fun x => e (.inr (.inl x)))) +
      leafSum r (correction r (fun x => e (.inr (.inr x)))) = _
    rw [hl, hr]
    ring

set_option backward.isDefEq.respectTransparency false in
/-- Exact integral leaf telescoping, before passing to the quotient. -/
lemma factorization (t : Tree) (e : Vertex t → ℤ) :
    (theta t).mulVec (internalLift t (output t e)) - (theta t).mulVec e =
      (laplacian t).mulVec (correction t e) := by
  induction t with
  | empty => ext v; exact nomatch v
  | leaf =>
    funext v
    cases v
    change (theta .leaf).mulVec (internalLift .leaf (output .leaf e)) () -
      (theta .leaf).mulVec e () = (laplacian .leaf).mulVec (correction .leaf e) ()
    rw [theta_leaf, theta_leaf, laplacian_apply, downward_leaf, leafSum_correction,
      leafSum_leaf]
    change 0 - e () = 2 * (-e ()) - 1 * (-e ())
    ring
  | node l r hl hr =>
    funext v
    rcases v with u | (v | v)
    · cases u
      change (theta (.node l r)).mulVec (internalLift (.node l r) (output (.node l r) e))
        (.inl ()) - (theta (.node l r)).mulVec e (.inl ()) = _
      rw [theta_root, theta_root, laplacian_apply, downward_root, leafSum_correction,
        leafSum_node]
      change (e (.inl ()) + leafSum l (fun x => e (.inr (.inl x))) -
        leafSum r (fun x => e (.inr (.inr x)))) - e (.inl ()) =
        2 * (-leafSum r (fun x => e (.inr (.inr x)))) - 1 *
          (-(leafSum l (fun x => e (.inr (.inl x))) +
            leafSum r (fun x => e (.inr (.inr x)))))
      ring
    · change (theta (.node l r)).mulVec (internalLift (.node l r) (output (.node l r) e))
        (.inr (.inl v)) - (theta (.node l r)).mulVec e (.inr (.inl v)) = _
      rw [theta_left, theta_left, laplacian_apply, downward_left]
      simp only [rootVector, zero_mul, sub_zero]
      change ((theta l).mulVec (internalLift l (output l (fun x => e (.inr (.inl x))))) v -
        rootVector l v * (e (.inl ()) + leafSum l (fun x => e (.inr (.inl x))) -
          leafSum r (fun x => e (.inr (.inr x))))) -
        ((theta l).mulVec (fun x => e (.inr (.inl x))) v - rootVector l v * e (.inl ())) =
        (downward l).mulVec (correction l (fun x => e (.inr (.inl x)))) v -
          rootVector l v * (-leafSum r (fun x => e (.inr (.inr x))))
      have h := congrFun (hl (fun x => e (.inr (.inl x)))) v
      change (theta l).mulVec (internalLift l (output l (fun x => e (.inr (.inl x))))) v -
        (theta l).mulVec (fun x => e (.inr (.inl x))) v = _ at h
      rw [laplacian_apply, leafSum_correction] at h
      linear_combination h
    · change (theta (.node l r)).mulVec (internalLift (.node l r) (output (.node l r) e))
        (.inr (.inr v)) - (theta (.node l r)).mulVec e (.inr (.inr v)) = _
      rw [theta_right, theta_right, laplacian_apply, downward_right]
      simp only [rootVector, zero_mul, sub_zero]
      change (theta r).mulVec (internalLift r (output r (fun x => e (.inr (.inr x))))) v -
        (theta r).mulVec (fun x => e (.inr (.inr x))) v =
        (downward r).mulVec (correction r (fun x => e (.inr (.inr x)))) v -
          rootVector r v * (-leafSum r (fun x => e (.inr (.inr x))))
      have h := congrFun (hr (fun x => e (.inr (.inr x)))) v
      change (theta r).mulVec (internalLift r (output r (fun x => e (.inr (.inr x))))) v -
        (theta r).mulVec (fun x => e (.inr (.inr x))) v = _ at h
      rw [laplacian_apply, leafSum_correction] at h
      exact h

lemma output_neg (t : Tree) (e : Vertex t → ℤ) :
    output t (-e) = -output t e := by
  simpa only [neg_one_smul] using output_smul t (-1) e

set_option backward.isDefEq.respectTransparency false in
/-- A nonnegative incoming flow bounds the sum of terminal `k` values.
Equality eliminates both terminal slack and every missing-child flow.
For an empty subtree the inequality is `0 ≤ H`, and equality forces `H = 0`.
Thus missing children are included, not silently discarded. -/
lemma bounded_flow (t : Tree) (e k : Vertex t → ℤ) (H : ℤ)
    (hH : 0 ≤ H) (he : ∀ v, |e v| ≤ 1)
    (hflow : ∀ v, (downward t).mulVec k v =
      (theta t).mulVec e v + rootVector t v * H) :
    leafSum t k ≤ H ∧
      (leafSum t k = H → leafSum t e = H ∧ output t e = 0) := by
  induction t generalizing H with
  | empty =>
    rw [leafSum_empty, leafSum_empty]
    refine ⟨hH, fun h => ⟨h, ?_⟩⟩
    funext v
    exact nomatch v
  | leaf =>
    have hf := hflow ()
    rw [downward_leaf, theta_leaf] at hf
    change 2 * k () = e () + 1 * H at hf
    have hb := abs_le.mp (he ())
    rw [leafSum_leaf, leafSum_leaf]
    refine ⟨by omega, fun h => ⟨by omega, ?_⟩⟩
    funext v
    exact nomatch v
  | node l r hl hr =>
    have hroot := hflow (.inl ())
    rw [downward_root, theta_root] at hroot
    change 2 * k (.inl ()) = e (.inl ()) + 1 * H at hroot
    have hb := abs_le.mp (he (.inl ()))
    have hleft0 : 0 ≤ k (.inl ()) - e (.inl ()) := by omega
    have hright0 : 0 ≤ k (.inl ()) := by omega
    have hleft : ∀ v : Vertex l,
        (downward l).mulVec (fun x => k (.inr (.inl x))) v =
          (theta l).mulVec (fun x => e (.inr (.inl x))) v +
            rootVector l v * (k (.inl ()) - e (.inl ())) := by
      intro v
      have h := hflow (.inr (.inl v))
      rw [downward_left, theta_left] at h
      simp only [rootVector, zero_mul, add_zero] at h ⊢
      linear_combination h
    have hright : ∀ v : Vertex r,
        (downward r).mulVec (fun x => k (.inr (.inr x))) v =
          (theta r).mulVec (fun x => e (.inr (.inr x))) v +
            rootVector r v * k (.inl ()) := by
      intro v
      have h := hflow (.inr (.inr v))
      rw [downward_right, theta_right] at h
      simp only [rootVector, zero_mul, add_zero] at h ⊢
      linear_combination h
    obtain ⟨hkl, hle⟩ := hl (fun x => e (.inr (.inl x)))
      (fun x => k (.inr (.inl x))) (k (.inl ()) - e (.inl ())) hleft0
      (fun x => he (.inr (.inl x))) hleft
    obtain ⟨hkr, hre⟩ := hr (fun x => e (.inr (.inr x)))
      (fun x => k (.inr (.inr x))) (k (.inl ())) hright0
      (fun x => he (.inr (.inr x))) hright
    constructor
    · rw [leafSum_node]
      omega
    · intro hsum
      rw [leafSum_node] at hsum
      have heql : leafSum l (fun x => k (.inr (.inl x))) =
          k (.inl ()) - e (.inl ()) := by omega
      have heqr : leafSum r (fun x => k (.inr (.inr x))) = k (.inl ()) := by omega
      obtain ⟨hel, hol⟩ := hle heql
      obtain ⟨her, hor⟩ := hre heqr
      constructor
      · rw [leafSum_node, hel, her]
        omega
      · funext v
        rcases v with u | (v | v)
        · cases u
          change e (.inl ()) + leafSum l (fun x => e (.inr (.inl x))) -
            leafSum r (fun x => e (.inr (.inr x))) = 0
          rw [hel, her]
          ring
        · exact congrFun hol v
        · exact congrFun hor v

lemma laplacian_kernel_nonneg (t : Tree) (e k : Vertex t → ℤ)
    (he : ∀ v, |e v| ≤ 1)
    (hk : (laplacian t).mulVec k = (theta t).mulVec e)
    (hH : 0 ≤ leafSum t k) : output t e = 0 := by
  have hf : ∀ v, (downward t).mulVec k v =
      (theta t).mulVec e v + rootVector t v * leafSum t k := by
    intro v
    have h := congrFun hk v
    rw [laplacian_apply] at h
    linear_combination h
  exact ((bounded_flow t e k (leafSum t k) hH he hf).2 rfl).2

/-- The full bounded ternary implication; sign reversal also covers negative
root feedback.  No hypothesis excluding empty or childless trees is needed. -/
lemma laplacian_kernel (t : Tree) (e k : Vertex t → ℤ)
    (he : ∀ v, |e v| ≤ 1)
    (hk : (laplacian t).mulVec k = (theta t).mulVec e) : output t e = 0 := by
  by_cases hH : 0 ≤ leafSum t k
  · exact laplacian_kernel_nonneg t e k he hk hH
  · have hneg : (laplacian t).mulVec (-k) = (theta t).mulVec (-e) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_neg, hk]
    have he' : ∀ v, |(-e) v| ≤ 1 := fun v => by
      simpa only [Pi.neg_apply, abs_neg] using he v
    have hH' : 0 ≤ leafSum t (-k) := by
      rw [leafSum_neg]
      omega
    have h := laplacian_kernel_nonneg t (-e) (-k) he' hneg hH'
    rw [output_neg] at h
    exact neg_eq_zero.mp h

end Kernel

/-- The prescribed integer tree output as a linear map. -/
def outputLin (t : Tree) : (Vertex t → ℤ) →ₗ[ℤ] (Internal t → ℤ) where
  toFun := output t
  map_add' := Kernel.output_add t
  map_smul' := Kernel.output_smul t

/-- The integer matrix of the prescribed tree output. -/
def outputMatrix (t : Tree) : Matrix (Internal t) (Vertex t) ℤ :=
  LinearMap.toMatrix' (outputLin t)

@[simp] theorem outputMatrix_mulVec (t : Tree) (e : Vertex t → ℤ) :
    (outputMatrix t).mulVec e = output t e := by
  exact LinearMap.toMatrix'_mulVec (outputLin t) e

/-- The reduced-Laplacian quotient, as an additive group. -/
abbrev CodeGroup (t : Tree) :=
  (Vertex t → ℤ) ⧸ LinearMap.range (laplacian t).mulVecLin

/-- Quotient projection for graph-chip vectors. -/
def codeMk (t : Tree) : (Vertex t → ℤ) →ₗ[ℤ] CodeGroup t :=
  (LinearMap.range (laplacian t).mulVecLin).mkQ

/-- The graph code on integer output coordinates. -/
def codeHom (t : Tree) : (Internal t → ℤ) →+ CodeGroup t :=
  ((codeMk t).comp ((theta t).mulVecLin.comp (Kernel.internalLiftLin t))).toAddMonoidHom

/-- Coherent linear factorization through the output map. -/
theorem codeHom_output (t : Tree) (e : Vertex t → ℤ) :
    codeHom t (output t e) = codeMk t ((theta t).mulVec e) := by
  change codeMk t ((theta t).mulVec (Kernel.internalLift t (output t e))) = _
  apply sub_eq_zero.mp
  rw [← map_sub, Kernel.factorization]
  change (LinearMap.range (laplacian t).mulVecLin).mkQ
    ((laplacian t).mulVec (Kernel.correction t e)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨Kernel.correction t e, rfl⟩

@[simp] theorem codeHom_outputMatrix (t : Tree) (e : Vertex t → ℤ) :
    codeHom t ((outputMatrix t).mulVec e) = codeMk t ((theta t).mulVec e) := by
  rw [outputMatrix_mulVec, codeHom_output]

/-- Membership in the graph lattice is precisely zero in the quotient. -/
theorem codeMk_eq_zero_iff (t : Tree) (v : Vertex t → ℤ) :
    codeMk t v = 0 ↔ ∃ k, (laplacian t).mulVec k = v := by
  change (LinearMap.range (laplacian t).mulVecLin).mkQ v = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The graph code has no additional ternary output relations. -/
theorem codeHom_kernel (t : Tree) (e : Vertex t → ℤ)
    (he : ∀ v, |e v| ≤ 1)
    (h : codeHom t ((outputMatrix t).mulVec e) = 0) :
    (outputMatrix t).mulVec e = 0 := by
  rw [codeHom_outputMatrix, codeMk_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [outputMatrix_mulVec]
  exact Kernel.laplacian_kernel t e k he hk

/-- Exact equality of the ternary kernels, not an unrestricted lattice-kernel assertion. -/
theorem codeHom_kernel_iff (t : Tree) (e : Vertex t → ℤ)
    (he : ∀ v, |e v| ≤ 1) :
    codeHom t ((outputMatrix t).mulVec e) = 0 ↔ (outputMatrix t).mulVec e = 0 := by
  constructor
  · exact codeHom_kernel t e he
  · intro h
    rw [h, map_zero]

/-- Binary-output injectivity in the interface required by the encoding bridge. -/
theorem codeHom_output_injective (t : Tree) :
    ∀ x y : Vertex t → ℤ,
      (∀ v, Erdos1.Encoding.IsBit (x v)) → (∀ v, Erdos1.Encoding.IsBit (y v)) →
      codeHom t ((outputMatrix t).mulVec x) = codeHom t ((outputMatrix t).mulVec y) →
      (outputMatrix t).mulVec x = (outputMatrix t).mulVec y :=
  Erdos1.Encoding.output_injective_of_ternary_kernel (outputMatrix t) (codeHom t)
    (codeHom_kernel t)

/-- Equivalent graph-lattice formulation of the bounded ternary theorem. -/
theorem theta_mem_range_iff (t : Tree) (e : Vertex t → ℤ) (he : ∀ v, |e v| ≤ 1) :
    (theta t).mulVec e ∈ LinearMap.range (laplacian t).mulVecLin ↔ output t e = 0 := by
  have h := codeHom_kernel_iff t e he
  rw [codeHom_outputMatrix, codeMk_eq_zero_iff, outputMatrix_mulVec] at h
  exact h

end

end Erdos1.TreeCodes
