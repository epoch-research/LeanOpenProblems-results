import FormalConjecturesUtil
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Exclusion of order six for finite projective planes

This independent development uses the `Configuration.ProjectivePlane` notion of
`Submission/Spec.lean` but does not import that file or assume its conjecture.

The `eᵢ - e₀` basis of the zero-sum space has Gram matrix `I + J`, with
determinant `43 ≡ 1` over `ZMod 3`. A totally isotropic half-dimensional
subspace would instead force its nonzero determinant to be minus a square,
impossible in `ZMod 3`. An order-six incidence matrix induces a 42-dimensional mod-9
matrix with `Bᵀ * G * B = 6 • G`. Its mod-3 image and kernel are both totally
isotropic, but their dimensions must sum to 42; the upper bound of 20 on each
gives the contradiction. No external nonexistence theorem is assumed.
-/

open Matrix Finset Module LinearMap

set_option maxRecDepth 512
set_option maxHeartbeats 800000

namespace OrderSix

abbrev K := ZMod 3
abbrev I := Fin 21
abbrev T := I ⊕ I

noncomputable def gram : Matrix T T K := 1 + Matrix.of (fun _ _ => 1)

lemma gram_det : gram.det = 1 := by
  classical
  let u : T → K := fun _ => 1
  let v : T → K := fun _ => 1
  have hj : Matrix.replicateCol Unit u * Matrix.replicateRow Unit v =
      Matrix.of (fun (_ : T) (_ : T) => (1 : K)) := by
    ext i j
    simp [Matrix.mul_apply, u, v, Matrix.replicateCol, Matrix.replicateRow]
  rw [gram, ← hj, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, u, v, Fintype.card_sum]
  decide

def flip : Equiv.Perm T := Equiv.sumComm I I

lemma flip_sq : flip ^ 2 = 1 := by
  ext x
  cases x <;> simp [flip, pow_two, Equiv.Perm.mul_apply]

lemma flip_no_fixed : IsEmpty (Function.fixedPoints flip) := by
  constructor
  intro x
  obtain ⟨x, hx⟩ := x
  cases x <;> simp [Function.IsFixedPt, flip] at hx

lemma flip_sign : Equiv.Perm.sign flip = -1 := by
  have : IsEmpty (Function.fixedPoints flip) := flip_no_fixed
  have h := Equiv.Perm.sign_of_pow_two_eq_one flip_sq
  norm_num [Fintype.card_sum] at h ⊢
  exact h

lemma det_isotropic_block (B D : Matrix I I K) :
    (Matrix.fromBlocks 0 B Bᵀ D).det = -(B.det * B.det) := by
  classical
  let M : Matrix T T K := Matrix.fromBlocks 0 B Bᵀ D
  have hs : M.submatrix flip _root_.id = Matrix.fromBlocks Bᵀ D 0 B := by
    ext i j
    cases i <;> cases j <;> simp [M, flip]
  have hd := Matrix.det_permute flip M
  rw [hs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, flip_sign] at hd
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hd
  apply neg_injective
  simpa using hd.symm

noncomputable def form : LinearMap.BilinForm K (T → K) := Matrix.toBilin' gram

lemma form_symmetric : form.IsSymm := by
  apply Matrix.isSymm_toBilin'_iff_isSymm.mpr
  unfold Matrix.IsSymm gram
  ext i j
  simp [Matrix.one_apply, eq_comm]

lemma form_nondegenerate : form.Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  rw [gram_det]
  exact one_ne_zero

lemma total_finrank : Module.finrank K (T → K) = 42 := by
  simp [Fintype.card_sum]

lemma nonsquare_comparison (x y : K) (hx : x ≠ 0) : x * x ≠ -(y * y) := by
  have h : ∀ x y : K, x ≠ 0 → x * x ≠ -(y * y) := by decide
  exact h x y hx


lemma det_basis_isotropic_block (b : Module.Basis T K (T → K))
    (hb : ∀ i j : I, form (b (Sum.inl i)) (b (Sum.inl j)) = 0) :
    ∃ B : Matrix I I K,
      (LinearMap.BilinForm.toMatrix b form).det = -(B.det * B.det) := by
  classical
  let Q : Matrix T T K := LinearMap.BilinForm.toMatrix b form
  let B : Matrix I I K := Q.toBlocks₁₂
  let D : Matrix I I K := Q.toBlocks₂₂
  have hQ : Q = Matrix.fromBlocks 0 B Bᵀ D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Q, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply,
          LinearMap.BilinForm.toMatrix_apply]
        exact hb i j
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change Q (Sum.inr i) (Sum.inl j) = Q (Sum.inl j) (Sum.inr i)
        simp only [Q, LinearMap.BilinForm.toMatrix_apply]
        exact form_symmetric.eq _ _
      | inr j => rfl
  exact ⟨B, by change Q.det = _; rw [hQ, det_isotropic_block]⟩

/-- Every totally isotropic subspace in the 42-dimensional Gram space has dimension at most 20. -/
theorem isotropic_dim_le_twenty (W : Submodule K (T → K))
    (hiso : ∀ x ∈ W, ∀ y ∈ W, form x y = 0) : Module.finrank K W ≤ 20 := by
  classical
  have hle : W ≤ form.orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    exact hiso y hy x hx
  have hdim := Submodule.finrank_mono hle
  have hortho := LinearMap.BilinForm.finrank_orthogonal form_nondegenerate W
  rw [hortho, total_finrank] at hdim
  have hbound : Module.finrank K W ≤ 21 := by omega
  have hneq : Module.finrank K W ≠ 21 := by
    intro hW
    have hq : Module.finrank K ((T → K) ⧸ W) = 21 := by
      have hh := Submodule.finrank_quotient_add_finrank W
      rw [total_finrank, hW] at hh
      omega
    let bW : Module.Basis I K W := Module.finBasisOfFinrankEq K W hW
    let bQ : Module.Basis I K ((T → K) ⧸ W) :=
      Module.finBasisOfFinrankEq K ((T → K) ⧸ W) hq
    let b : Module.Basis T K (T → K) := bW.sumQuot bQ
    let b0 := Pi.basisFun K T
    let C := b0.toMatrix b
    let Q := LinearMap.BilinForm.toMatrix b form
    have hb : ∀ i j : I, form (b (Sum.inl i)) (b (Sum.inl j)) = 0 := by
      intro i j
      rw [show b (Sum.inl i) = (bW i : T → K) from Module.Basis.sumQuot_inl bW bQ i]
      rw [show b (Sum.inl j) = (bW j : T → K) from Module.Basis.sumQuot_inl bW bQ j]
      exact hiso _ (bW i).2 _ (bW j).2
    obtain ⟨B, hB⟩ := det_basis_isotropic_block b hb
    have hC_ne : C.det ≠ 0 := by
      have hu := b0.isUnit_det b
      rw [Module.Basis.det_apply] at hu
      exact hu.ne_zero
    have hchange : Cᵀ * gram * C = Q := by
      have hgram : LinearMap.BilinForm.toMatrix b0 form = gram := by
        simp [b0, form, LinearMap.BilinForm.toMatrix_basisFun]
      rw [← hgram]
      exact LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b0 b form
    have hdet : C.det * C.det = -(B.det * B.det) := by
      have hh := congrArg Matrix.det hchange
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gram_det, mul_one,
        hB] at hh
      exact hh
    exact nonsquare_comparison _ _ hC_ne hdet
  omega


abbrev K9 := ZMod 9

def reduce : K9 →+* K := ZMod.castHom (by decide : 3 ∣ 9) K

noncomputable def gram9 : Matrix T T K9 := 1 + Matrix.of (fun _ _ => 1)

lemma reduce_gram : gram9.map reduce = gram := by
  classical
  ext i j
  simp [gram9, gram, Matrix.one_apply]

lemma reduce_six : reduce (6 : K9) = 0 := by decide

lemma reduce_product_zero (a b : K9) (ha : reduce a = 0) (hb : reduce b = 0) : a * b = 0 := by
  have h : ∀ a b : K9, reduce a = 0 → reduce b = 0 → a * b = 0 := by decide
  exact h a b ha hb

lemma reduce_of_six_mul_zero (a : K9) (ha : (6 : K9) * a = 0) : reduce a = 0 := by
  have h : ∀ a : K9, (6 : K9) * a = 0 → reduce a = 0 := by decide
  exact h a ha

lemma form_reduce (x y : T → K9) :
    reduce (Matrix.toBilin' gram9 x y) = form (reduce ∘ x) (reduce ∘ y) := by
  rw [Matrix.toBilin'_apply', RingHom.map_dotProduct]
  change (reduce ∘ x) ⬝ᵥ (reduce ∘ (gram9 *ᵥ y)) = _
  have hh : reduce ∘ (gram9 *ᵥ y) = gram *ᵥ (reduce ∘ y) := by
    funext i
    simpa only [Function.comp_apply, reduce_gram] using RingHom.map_mulVec reduce gram9 y i
  rw [hh, form, Matrix.toBilin'_apply']

/-- A pair of vectors vanishing mod 3 has Gram inner product zero mod 9. -/
lemma gram9_orthogonal_of_reductions (x y : T → K9)
    (hx : ∀ i, reduce (x i) = 0) (hy : ∀ i, reduce (y i) = 0) :
    Matrix.toBilin' gram9 x y = 0 := by
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hzero := reduce_product_zero (x i) (y j) (hx i) (hy j)
  calc
    x i * gram9 i j * y j = (x i * y j) * gram9 i j := by ring
    _ = 0 := by rw [hzero, zero_mul]

/-- Abstract mod-9 obstruction: a six-similitude of the zero-sum Gram lattice cannot exist. -/
theorem no_mod9_six_similitude (A : Matrix T T K9)
    (hA : Aᵀ * gram9 * A = (6 : K9) • gram9) : False := by
  classical
  let A3 : Matrix T T K := A.map reduce
  let f : (T → K) →ₗ[K] (T → K) := Matrix.toLin' A3
  have hzero : ((6 : K9) • gram9).map reduce = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      reduce_six, zero_mul, Matrix.zero_apply]
  have hA3 : A3ᵀ * gram * A3 = 0 := by
    have h := congrArg (fun M : Matrix T T K9 => M.map reduce) hA
    simpa only [Matrix.map_mul, Matrix.transpose_map, reduce_gram, hzero, A3] using h
  have hform3 : form.comp f f = 0 := by
    have hh := Matrix.toBilin'_comp gram A3 A3
    rw [hA3, map_zero] at hh
    exact hh
  have hrange : ∀ x ∈ LinearMap.range f, ∀ y ∈ LinearMap.range f, form x y = 0 := by
    intro x hx y hy
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    have hh := congrArg (fun Q : LinearMap.BilinForm K (T → K) => Q x' y') hform3
    simpa only [LinearMap.BilinForm.comp_apply, LinearMap.zero_apply] using hh
  have hker : ∀ x ∈ LinearMap.ker f, ∀ y ∈ LinearMap.ker f, form x y = 0 := by
    intro x hx y hy
    have hsurj : Function.Surjective reduce := ZMod.castHom_surjective (by decide : 3 ∣ 9)
    choose X hX using fun i : T => hsurj (x i)
    choose Y hY using fun i : T => hsurj (y i)
    have hX' : reduce ∘ X = x := funext hX
    have hY' : reduce ∘ Y = y := funext hY
    have hAX : ∀ i, reduce ((A *ᵥ X) i) = 0 := by
      intro i
      have hh := RingHom.map_mulVec reduce A X i
      rw [hX'] at hh
      have hx' : f x = 0 := LinearMap.mem_ker.mp hx
      have hx'' := congrFun hx' i
      simpa only [f, Matrix.toLin'_apply, A3, Pi.zero_apply] using hh.trans hx''
    have hAY : ∀ i, reduce ((A *ᵥ Y) i) = 0 := by
      intro i
      have hh := RingHom.map_mulVec reduce A Y i
      rw [hY'] at hh
      have hy' : f y = 0 := LinearMap.mem_ker.mp hy
      have hy'' := congrFun hy' i
      simpa only [f, Matrix.toLin'_apply, A3, Pi.zero_apply] using hh.trans hy''
    have hpair := gram9_orthogonal_of_reductions (A *ᵥ X) (A *ᵥ Y) hAX hAY
    have hcomp := Matrix.toBilin'_comp gram9 A A
    rw [hA, map_smul] at hcomp
    have hsim := congrArg (fun Q : LinearMap.BilinForm K9 (T → K9) => Q X Y) hcomp
    simp only [LinearMap.BilinForm.comp_apply, Matrix.toLin'_apply,
      LinearMap.smul_apply, smul_eq_mul] at hsim
    have hsix : (6 : K9) * Matrix.toBilin' gram9 X Y = 0 := hsim.symm.trans hpair
    have hred := reduce_of_six_mul_zero _ hsix
    rw [form_reduce, hX', hY'] at hred
    exact hred
  have h1 := isotropic_dim_le_twenty (LinearMap.range f) hrange
  have h2 := isotropic_dim_le_twenty (LinearMap.ker f) hker
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [total_finrank] at hdim
  omega


abbrev O := Option T

/-- Columns are `e_i - e_none`; these form the zero-sum lattice basis. -/
noncomputable def delta : Matrix O T K9 := fun i j =>
  match i with
  | none => -1
  | some k => if k = j then 1 else 0

noncomputable def allones : Matrix O O K9 := Matrix.of fun _ _ => 1

lemma delta_gram : deltaᵀ * delta = gram9 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, delta]
  simp [gram9, Matrix.one_apply, eq_comm, add_comm]

lemma delta_allones : deltaᵀ * allones = 0 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option,
    delta, allones, Matrix.of_apply, Matrix.zero_apply]
  simp

/-- Removing the final coordinate of `N * delta` gives its matrix on the zero-sum lattice. -/
noncomputable def induced (N : Matrix O O K9) : Matrix T T K9 :=
  fun i j => N (some i) (some j) - N (some i) none

lemma delta_induced (N : Matrix O O K9) (c : K9)
    (hcol : ∀ j : O, ∑ i : O, N i j = c) :
    N * delta = delta * induced N := by
  classical
  ext i j
  cases i with
  | some i =>
    simp [Matrix.mul_apply, Fintype.sum_option, delta, induced, sub_eq_add_neg, add_comm]
  | none =>
    have hs : N none (some j) + ∑ k : T, N (some k) (some j) =
        N none none + ∑ k : T, N (some k) none := by
      simpa only [Fintype.sum_option] using (hcol (some j)).trans (hcol none).symm
    simp only [Matrix.mul_apply, Fintype.sum_option, delta, induced]
    simp only [mul_neg_one, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, one_mul,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    linear_combination hs

/-- Constant column sums and the projective-plane Gram identity descend to `H`. -/
theorem no_plane_matrix (N : Matrix O O K9) (c : K9)
    (hcol : ∀ j : O, ∑ i : O, N i j = c)
    (hgram : Nᵀ * N = (6 : K9) • (1 : Matrix O O K9) + allones) : False := by
  classical
  let B := induced N
  have hDB : N * delta = delta * B := delta_induced N c hcol
  have hB : Bᵀ * gram9 * B = (6 : K9) • gram9 := by
    calc
      Bᵀ * gram9 * B = (delta * B)ᵀ * (delta * B) := by
        rw [Matrix.transpose_mul, ← delta_gram]
        simp only [Matrix.mul_assoc]
      _ = (N * delta)ᵀ * (N * delta) := by rw [hDB]
      _ = deltaᵀ * (Nᵀ * N) * delta := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = deltaᵀ * ((6 : K9) • (1 : Matrix O O K9) + allones) * delta := by rw [hgram]
      _ = (6 : K9) • gram9 := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
          delta_allones, Matrix.zero_mul, add_zero, Matrix.smul_mul, delta_gram]
  exact no_mod9_six_similitude B hB


section Plane
open Configuration

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]

noncomputable def incidence : Matrix P L K9 := by
  classical
  exact fun p l => if p ∈ l then 1 else 0

open Classical in
lemma points_on_line (l : L) :
    (Finset.univ.filter fun p : P => p ∈ l).card = ProjectivePlane.order P L + 1 := by
  classical
  have h := ProjectivePlane.pointCount_eq P l
  simpa only [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

open Classical in
omit [Fintype L] in
lemma common_points (l m : L) (hlm : l ≠ m) :
    (Finset.univ.filter fun p : P => p ∈ l ∧ p ∈ m).card = 1 := by
  classical
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    HasPoints.existsUnique_point P L l m hlm

lemma incidence_col_sum (l : L) :
    (∑ p : P, incidence (P := P) (L := L) p l) =
      (ProjectivePlane.order P L : K9) + 1 := by
  classical
  simp [incidence, points_on_line, Nat.cast_add]

open Classical in
lemma incidence_gram (l m : L) :
    ((incidence (P := P) (L := L))ᵀ * (incidence (P := P) (L := L))) l m =
      if l = m then (ProjectivePlane.order P L : K9) + 1 else 1 := by
  classical
  have hm (p : P) : incidence p l * incidence p m =
      if p ∈ l ∧ p ∈ m then 1 else 0 := by
    simp only [incidence]
    split_ifs <;> simp_all
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hm, Finset.sum_boole]
  by_cases hlm : l = m
  · subst m
    simp only [and_self, if_true, points_on_line, Nat.cast_add, Nat.cast_one]
  · simp [hlm, common_points l m hlm]

/-- There is no finite projective plane of order six, for the exact incidence structure in the spec. -/
theorem order_ne_six (horder : ProjectivePlane.order P L = 6) : False := by
  classical
  have hcP : Fintype.card P = Fintype.card O := by
    rw [ProjectivePlane.card_points P L, horder]
    norm_num [O, T, I, Fintype.card_option, Fintype.card_sum]
  have hcL : Fintype.card L = Fintype.card O := by
    rw [ProjectivePlane.card_lines P L, horder]
    norm_num [O, T, I, Fintype.card_option, Fintype.card_sum]
  let ep : O ≃ P := Fintype.equivOfCardEq hcP.symm
  let el : O ≃ L := Fintype.equivOfCardEq hcL.symm
  let N : Matrix O O K9 := (incidence (P := P) (L := L)).submatrix ep el
  have hcol : ∀ j : O, ∑ i : O, N i j = 7 := by
    intro j
    have hs : (∑ i : O, N i j) = ∑ p : P, incidence p (el j) := by
      simpa [N, Matrix.submatrix_apply] using ep.sum_comp (fun p : P => incidence p (el j))
    rw [hs, incidence_col_sum, horder]
    norm_num
  have hprod : Nᵀ * N =
      ((incidence (P := P) (L := L))ᵀ * (incidence (P := P) (L := L))).submatrix el el := by
    simpa only [N, Matrix.transpose_submatrix] using
      (Matrix.submatrix_mul_equiv (incidence (P := P) (L := L))ᵀ (incidence (P := P) (L := L)) el ep el)
  have hgram : Nᵀ * N = (6 : K9) • (1 : Matrix O O K9) + allones := by
    ext i j
    rw [hprod]
    have hh := incidence_gram (P := P) (L := L) (el i) (el j)
    rw [horder] at hh
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, allones, Matrix.of_apply]
    by_cases h : i = j
    · subst j
      simp only [if_true, Matrix.one_apply_eq, mul_one] at hh ⊢
      exact hh
    · have hel : el i ≠ el j := fun he => h (el.injective he)
      simp [h, hel] at hh ⊢
      exact hh
  exact no_plane_matrix N 7 hcol hgram

end Plane

open Configuration

/-- No projective plane with the incidence and finiteness assumptions of the specification
has order six. This formulation takes the plane as an explicit argument. -/
theorem projective_plane_order_ne_six {P L : Type} [Membership P L]
    [Fintype P] [Fintype L] (pp : ProjectivePlane P L) : pp.order ≠ 6 := by
  intro h
  let : ProjectivePlane P L := pp
  exact order_ne_six h

/-- The prime-power assertion holds for every finite plane of order less than ten. -/
theorem small_order_prime_power {P L : Type} [Membership P L]
    [Fintype P] [Fintype L] (pp : ProjectivePlane P L)
    (hsmall : pp.order < 10) : IsPrimePow pp.order := by
  have hlo : 2 ≤ pp.order := by
    let : ProjectivePlane P L := pp
    exact ProjectivePlane.one_lt_order P L
  have hne := projective_plane_order_ne_six pp
  have hcases : pp.order = 2 ∨ pp.order = 3 ∨ pp.order = 4 ∨ pp.order = 5 ∨
      pp.order = 7 ∨ pp.order = 8 ∨ pp.order = 9 := by omega
  rcases hcases with h | h | h | h | h | h | h
  all_goals
    rw [h]
    first
    | decide
    | exact (isPrimePow_nat_iff 9).mpr ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
    | exact Nat.Prime.isPrimePow (by norm_num)

/-- Any counterexample to the prime-power conjecture has order at least ten. -/
theorem counterexample_order_at_least_ten {P L : Type} [Membership P L]
    [Fintype P] [Fintype L] (pp : ProjectivePlane P L)
    (hbad : ¬ IsPrimePow pp.order) : 10 ≤ pp.order := by
  by_contra h
  exact hbad (small_order_prime_power pp (by omega))

/-- Any counterexample has at least 111 points and at least 111 lines. -/
theorem counterexample_card_at_least_111 {P L : Type} [Membership P L]
    [Fintype P] [Fintype L] (pp : ProjectivePlane P L)
    (hbad : ¬ IsPrimePow pp.order) : 111 ≤ Fintype.card P ∧ 111 ≤ Fintype.card L := by
  let : ProjectivePlane P L := pp
  have h := counterexample_order_at_least_ten pp hbad
  constructor
  · rw [ProjectivePlane.card_points P L]
    nlinarith
  · rw [ProjectivePlane.card_lines P L]
    nlinarith

/-- Order-six nonexistence with the same explicit binders as `Spec.lean`. -/
theorem no_order_six_spec_interface :
    ∀ {P L : Type} (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ pp : ProjectivePlane P L, pp.order ≠ 6 := by
  intro P L mem fp fl pp
  let : Membership P L := mem
  let : Fintype P := fp
  let : Fintype L := fl
  exact projective_plane_order_ne_six pp

/-- The statement in `Spec.lean`, restricted to orders less than ten. -/
theorem erdos_723_below_ten :
    ∀ {P L : Type} (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ pp : ProjectivePlane P L, pp.order < 10 → IsPrimePow pp.order := by
  intro P L mem fp fl pp h
  let : Membership P L := mem
  let : Fintype P := fp
  let : Fintype L := fl
  exact small_order_prime_power pp h

end OrderSix
