import Submission.PrimeLocal

/-! First-adic-valuation subcase of the Bruck--Ryser obstruction for arbitrary primes. -/
open Matrix Finset Module LinearMap
set_option maxRecDepth 512
set_option maxHeartbeats 1000000
namespace JointLattice
open Local
abbrev I (m : ℕ) := Fin m
abbrev T (m : ℕ) := I m ⊕ I m
abbrev O (m : ℕ) := Option (T m)
variable (p : ℕ) [Fact p.Prime]
variable {m : ℕ}
noncomputable def gram (m : ℕ) : Matrix (T m) (T m) (K p) :=
  1 + Matrix.of (fun _ _ => 1)

lemma gram_det (hm : p ∣ m) : (gram p m).det = 1 := by
  classical
  let u : T m → (K p) := fun _ => 1
  let v : T m → (K p) := fun _ => 1
  have hj : Matrix.replicateCol Unit u * Matrix.replicateRow Unit v =
      Matrix.of (fun (_ : T m) (_ : T m) => (1 : (K p))) := by
    ext i j
    simp [Matrix.mul_apply, u, v, Matrix.replicateCol, Matrix.replicateRow]
  have hm0 : (m : (K p)) = 0 := (ZMod.natCast_eq_zero_iff m p).2 hm
  rw [gram, ← hj, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, u, v, Fintype.card_sum, hm0]

def flip (m : ℕ) : Equiv.Perm (T m) := Equiv.sumComm (I m) (I m)

lemma flip_sq (m : ℕ) : flip m ^ 2 = 1 := by
  ext x
  cases x <;> simp [flip, pow_two, Equiv.Perm.mul_apply]

lemma flip_no_fixed (m : ℕ) : IsEmpty (Function.fixedPoints (flip m)) := by
  constructor
  intro x
  obtain ⟨x, hx⟩ := x
  cases x <;> simp [Function.IsFixedPt, flip] at hx

lemma flip_sign (hm : Odd m) : Equiv.Perm.sign (flip m) = -1 := by
  have : IsEmpty (Function.fixedPoints (flip m)) := flip_no_fixed m
  have h := Equiv.Perm.sign_of_pow_two_eq_one (flip_sq m)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_of_isEmpty,
    Nat.sub_zero] at h
  have he : (m + m) / 2 = m := by omega
  rw [he, hm.neg_one_pow] at h
  exact h

lemma det_isotropic_block (hm : Odd m) (B D : Matrix (I m) (I m) (K p)) :
    (Matrix.fromBlocks 0 B Bᵀ D).det = -(B.det * B.det) := by
  classical
  let M : Matrix (T m) (T m) (K p) := Matrix.fromBlocks 0 B Bᵀ D
  have hs : M.submatrix (flip m) _root_.id = Matrix.fromBlocks Bᵀ D 0 B := by
    ext i j
    cases i <;> cases j <;> simp [M, flip]
  have hd := Matrix.det_permute (flip m) M
  rw [hs, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, flip_sign hm] at hd
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hd
  apply neg_injective
  simpa using hd.symm

noncomputable def form (m : ℕ) : LinearMap.BilinForm (K p) (T m → (K p)) :=
  Matrix.toBilin' (gram p m)

lemma form_symmetric (m : ℕ) : (form p m).IsSymm := by
  apply Matrix.isSymm_toBilin'_iff_isSymm.mpr
  unfold Matrix.IsSymm gram
  ext i j
  simp [Matrix.one_apply, eq_comm]

lemma form_nondegenerate (hm : p ∣ m) : (form p m).Nondegenerate := by
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  rw [gram_det p hm]
  exact one_ne_zero

lemma total_finrank (m : ℕ) : Module.finrank (K p) (T m → (K p)) = m + m := by
  simp [T, I, Fintype.card_sum]

lemma det_basis_isotropic_block (hm : Odd m) (b : Module.Basis (T m) (K p) (T m → (K p)))
    (hb : ∀ i j : I m, form p m (b (Sum.inl i)) (b (Sum.inl j)) = 0) :
    ∃ B : Matrix (I m) (I m) (K p),
      (LinearMap.BilinForm.toMatrix b (form p m)).det = -(B.det * B.det) := by
  classical
  let Q : Matrix (T m) (T m) (K p) := LinearMap.BilinForm.toMatrix b (form p m)
  let B : Matrix (I m) (I m) (K p) := Q.toBlocks₁₂
  let D : Matrix (I m) (I m) (K p) := Q.toBlocks₂₂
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
        exact (form_symmetric p m).eq _ _
      | inr j => rfl
  exact ⟨B, by change Q.det = _; rw [hQ, det_isotropic_block p hm]⟩

/-- An isotropic subspace has strictly less than half the full dimension. -/
theorem isotropic_dim_lt (hp4 : p % 4 = 3) (hm3 : p ∣ m) (hmodd : Odd m) (W : Submodule (K p) (T m → (K p)))
    (hiso : ∀ x ∈ W, ∀ y ∈ W, form p m x y = 0) : Module.finrank (K p) W < m := by
  classical
  have hle : W ≤ (form p m).orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    exact hiso y hy x hx
  have hdim := Submodule.finrank_mono hle
  have hortho := LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate p hm3) W
  rw [hortho, total_finrank p] at hdim
  have hbound : Module.finrank (K p) W ≤ m := by omega
  have hneq : Module.finrank (K p) W ≠ m := by
    intro hW
    have hq : Module.finrank (K p) ((T m → (K p)) ⧸ W) = m := by
      have hh := Submodule.finrank_quotient_add_finrank W
      rw [total_finrank p, hW] at hh
      omega
    let bW : Module.Basis (I m) (K p) W := Module.finBasisOfFinrankEq (K p) W hW
    let bQ : Module.Basis (I m) (K p) ((T m → (K p)) ⧸ W) :=
      Module.finBasisOfFinrankEq (K p) ((T m → (K p)) ⧸ W) hq
    let b : Module.Basis (T m) (K p) (T m → (K p)) := bW.sumQuot bQ
    let b0 := Pi.basisFun (K p) (T m)
    let C := b0.toMatrix b
    let Q := LinearMap.BilinForm.toMatrix b (form p m)
    have hb : ∀ i j : I m, form p m (b (Sum.inl i)) (b (Sum.inl j)) = 0 := by
      intro i j
      rw [show b (Sum.inl i) = (bW i : T m → (K p)) from Module.Basis.sumQuot_inl bW bQ i]
      rw [show b (Sum.inl j) = (bW j : T m → (K p)) from Module.Basis.sumQuot_inl bW bQ j]
      exact hiso _ (bW i).2 _ (bW j).2
    obtain ⟨B, hB⟩ := det_basis_isotropic_block p hmodd b hb
    have hC_ne : C.det ≠ 0 := by
      have hu := b0.isUnit_det b
      rw [Module.Basis.det_apply] at hu
      exact hu.ne_zero
    have hchange : Cᵀ * gram p m * C = Q := by
      have hgram : LinearMap.BilinForm.toMatrix b0 (form p m) = gram p m := by
        simp [b0, form, LinearMap.BilinForm.toMatrix_basisFun]
      rw [← hgram]
      exact LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b0 b (form p m)
    have hdet : C.det * C.det = -(B.det * B.det) := by
      have hh := congrArg Matrix.det hchange
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, gram_det p hm3, mul_one,
        hB] at hh
      exact hh
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hC_ne (by simpa only [pow_two] using hdet)) hp4
  omega

noncomputable def gram2 (m : ℕ) : Matrix (T m) (T m) (R p) :=
  1 + Matrix.of (fun _ _ => 1)

lemma reduce_gram (m : ℕ) : (gram2 p m).map (Local.red p) = gram p m := by
  classical
  ext i j
  simp [gram2, gram, Matrix.one_apply]

lemma form_reduce (x y : T m → (R p)) :
    (Local.red p) (Matrix.toBilin' (gram2 p m) x y) = form p m ((Local.red p) ∘ x) ((Local.red p) ∘ y) := by
  rw [Matrix.toBilin'_apply', RingHom.map_dotProduct]
  change ((Local.red p) ∘ x) ⬝ᵥ ((Local.red p) ∘ (gram2 p m *ᵥ y)) = _
  have hh : (Local.red p) ∘ (gram2 p m *ᵥ y) = gram p m *ᵥ ((Local.red p) ∘ y) := by
    funext i
    simpa only [Function.comp_apply, reduce_gram p] using RingHom.map_mulVec (Local.red p) (gram2 p m) y i
  rw [hh, form, Matrix.toBilin'_apply']

/-- A pair of vectors vanishing mod p has Gram inner product zero mod p squared. -/
lemma gram2_orthogonal_of_reductions (x y : T m → (R p))
    (hx : ∀ i, (Local.red p) (x i) = 0) (hy : ∀ i, (Local.red p) (y i) = 0) :
    Matrix.toBilin' (gram2 p m) x y = 0 := by
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hzero := Local.red_product_zero p (x i) (y j) (hx i) (hy j)
  calc
    x i * gram2 p m i j * y j = (x i * y j) * gram2 p m i j := by ring
    _ = 0 := by rw [hzero, zero_mul]

/-- The mod-p² zero-sum Gram similitude obstruction in every admissible dimension. -/
theorem no_mod_sq_similitude (hp4 : p % 4 = 3) (hm3 : p ∣ m) (hmodd : Odd m)
    (a : (R p)) (ha : (Local.red p) a = 0) (han : a ≠ 0) (A : Matrix (T m) (T m) (R p))
    (hA : Aᵀ * gram2 p m * A = a • gram2 p m) : False := by
  classical
  let A3 : Matrix (T m) (T m) (K p) := A.map (Local.red p)
  let f : (T m → (K p)) →ₗ[(K p)] (T m → (K p)) := Matrix.toLin' A3
  have hzero : (a • gram2 p m).map (Local.red p) = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      ha, zero_mul, Matrix.zero_apply]
  have hA3 : A3ᵀ * gram p m * A3 = 0 := by
    have h := congrArg (fun M : Matrix (T m) (T m) (R p) => M.map (Local.red p)) hA
    simpa only [Matrix.map_mul, Matrix.transpose_map, reduce_gram p, hzero, A3] using h
  have hform3 : (form p m).comp f f = 0 := by
    have hh := Matrix.toBilin'_comp (gram p m) A3 A3
    rw [hA3, map_zero] at hh
    exact hh
  have hrange : ∀ x ∈ LinearMap.range f, ∀ y ∈ LinearMap.range f, form p m x y = 0 := by
    intro x hx y hy
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    have hh := congrArg (fun Q : LinearMap.BilinForm (K p) (T m → (K p)) => Q x' y') hform3
    simpa only [LinearMap.BilinForm.comp_apply, LinearMap.zero_apply] using hh
  have hker : ∀ x ∈ LinearMap.ker f, ∀ y ∈ LinearMap.ker f, form p m x y = 0 := by
    intro x hx y hy
    have hsurj : Function.Surjective (Local.red p) := ZMod.castHom_surjective (by exact dvd_pow_self p (by decide : 2 ≠ 0))
    choose X hX using fun i : T m => hsurj (x i)
    choose Y hY using fun i : T m => hsurj (y i)
    have hX' : (Local.red p) ∘ X = x := funext hX
    have hY' : (Local.red p) ∘ Y = y := funext hY
    have hAX : ∀ i, (Local.red p) ((A *ᵥ X) i) = 0 := by
      intro i
      have hh := RingHom.map_mulVec (Local.red p) A X i
      rw [hX'] at hh
      have hx' : f x = 0 := LinearMap.mem_ker.mp hx
      have hx'' := congrFun hx' i
      simpa only [f, Matrix.toLin'_apply, A3, Pi.zero_apply] using hh.trans hx''
    have hAY : ∀ i, (Local.red p) ((A *ᵥ Y) i) = 0 := by
      intro i
      have hh := RingHom.map_mulVec (Local.red p) A Y i
      rw [hY'] at hh
      have hy' : f y = 0 := LinearMap.mem_ker.mp hy
      have hy'' := congrFun hy' i
      simpa only [f, Matrix.toLin'_apply, A3, Pi.zero_apply] using hh.trans hy''
    have hpair := gram2_orthogonal_of_reductions p (A *ᵥ X) (A *ᵥ Y) hAX hAY
    have hcomp := Matrix.toBilin'_comp (gram2 p m) A A
    rw [hA, map_smul] at hcomp
    have hsim := congrArg (fun Q : LinearMap.BilinForm (R p) (T m → (R p)) => Q X Y) hcomp
    simp only [LinearMap.BilinForm.comp_apply, Matrix.toLin'_apply,
      LinearMap.smul_apply, smul_eq_mul] at hsim
    have hab : a * Matrix.toBilin' (gram2 p m) X Y = 0 := hsim.symm.trans hpair
    have hred := Local.red_of_mul_zero p a _ ha han hab
    rw [form_reduce p, hX', hY'] at hred
    exact hred
  have h1 := isotropic_dim_lt p hp4 hm3 hmodd (LinearMap.range f) hrange
  have h2 := isotropic_dim_lt p hp4 hm3 hmodd (LinearMap.ker f) hker
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [total_finrank p] at hdim
  omega

/-- Columns `eᵢ - e_none`, the integral zero-sum lattice basis modulo p squared. -/
noncomputable def delta (m : ℕ) : Matrix (O m) (T m) (R p) := fun i j =>
  match i with
  | none => -1
  | some k => if k = j then 1 else 0

noncomputable def allones (m : ℕ) : Matrix (O m) (O m) (R p) := Matrix.of fun _ _ => 1

omit [Fact p.Prime] in
lemma delta_gram (m : ℕ) : (delta p m)ᵀ * delta p m = gram2 p m := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option, delta]
  simp [gram2, Matrix.one_apply, eq_comm, add_comm]

omit [Fact p.Prime] in
lemma delta_allones (m : ℕ) : (delta p m)ᵀ * allones p m = 0 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option,
    delta, allones, Matrix.of_apply, Matrix.zero_apply]
  simp

noncomputable def induced (N : Matrix (O m) (O m) (R p)) : Matrix (T m) (T m) (R p) :=
  fun i j => N (some i) (some j) - N (some i) none

omit [Fact p.Prime] in
lemma delta_induced (N : Matrix (O m) (O m) (R p)) (c : (R p))
    (hcol : ∀ j : O m, ∑ i : O m, N i j = c) :
    N * delta p m = delta p m * induced p N := by
  classical
  ext i j
  cases i with
  | some i =>
    simp [Matrix.mul_apply, Fintype.sum_option, delta, induced, sub_eq_add_neg, add_comm]
  | none =>
    have hs : N none (some j) + ∑ k : T m, N (some k) (some j) =
        N none none + ∑ k : T m, N (some k) none := by
      simpa only [Fintype.sum_option] using (hcol (some j)).trans (hcol none).symm
    simp only [Matrix.mul_apply, Fintype.sum_option, delta, induced]
    simp only [mul_neg_one, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, one_mul,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    linear_combination hs

/-- A constant-column-sum factor of `a I + J` cannot exist in these dimensions. -/
theorem no_plane_matrix (hp4 : p % 4 = 3) (hm3 : p ∣ m) (hmodd : Odd m) (a : (R p))
    (ha : (Local.red p) a = 0) (han : a ≠ 0) (N : Matrix (O m) (O m) (R p)) (c : (R p))
    (hcol : ∀ j : O m, ∑ i : O m, N i j = c)
    (hgram : Nᵀ * N = a • (1 : Matrix (O m) (O m) (R p)) + allones p m) : False := by
  classical
  let B := induced p N
  have hDB : N * delta p m = delta p m * B := delta_induced p N c hcol
  have hB : Bᵀ * gram2 p m * B = a • gram2 p m := by
    calc
      Bᵀ * gram2 p m * B = (delta p m * B)ᵀ * (delta p m * B) := by
        rw [Matrix.transpose_mul, ← delta_gram p]
        simp only [Matrix.mul_assoc]
      _ = (N * delta p m)ᵀ * (N * delta p m) := by rw [hDB]
      _ = (delta p m)ᵀ * (Nᵀ * N) * delta p m := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = (delta p m)ᵀ * (a • (1 : Matrix (O m) (O m) (R p)) + allones p m) * delta p m := by rw [hgram]
      _ = a • gram2 p m := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
          delta_allones p, Matrix.zero_mul, add_zero, Matrix.smul_mul, delta_gram p]
  exact no_mod_sq_similitude p hp4 hm3 hmodd a ha han B hB


end JointLattice
