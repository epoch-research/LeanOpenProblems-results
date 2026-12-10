import FormalConjecturesUtil

/-! Algebraic, analytic, and combinatorial lemmas for the distinct-subset-sums construction. -/


/-
# Small, independent index and integer-matrix helpers for the Erdős 1 audit

This file deliberately does not import `Submission.Spec`. No result of that file is used.
All the results here are unconditional general lemmas, not a claimed disproof.
-/

open Matrix Module

namespace Erdos1Disproof

/-- Exact full-subgroup pullback cost; no geometric lattice API is involved. -/
theorem index_height_pullback {G A : Type*} [AddGroup G] [AddGroup A]
    (H : AddSubgroup G) (h : H →+ A) (hh : Function.Surjective h)
    (L : AddSubgroup A) :
    ((L.comap h).map H.subtype).index = L.index * H.index := by
  rw [AddSubgroup.index_map_subtype, L.index_comap_of_surjective hh]

/-- Useful when the ambient group and the target are products of coordinate groups. -/
theorem index_product_scaffold {G A I : Type*} [AddGroup G] [AddGroup A] [Fintype I]
    (K : AddSubgroup G)
    (h : (AddSubgroup.pi Set.univ (fun _ : I => K)) →+ A)
    (hh : Function.Surjective h) (L : AddSubgroup A) :
    ((L.comap h).map (AddSubgroup.pi Set.univ (fun _ : I => K)).subtype).index =
      L.index * K.index ^ Fintype.card I := by
  rw [index_height_pullback _ _ hh, AddSubgroup.index_pi]
  simp

/-- The product-index identity for varying ambient groups; the existing
`AddSubgroup.index_pi` is stated only for a constant family of ambient groups. -/
theorem index_pi_dependent {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, AddGroup (G i)] (H : ∀ i, AddSubgroup (G i)) :
    (AddSubgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp_rw [AddSubgroup.index, ← Nat.card_pi]
  refine Nat.card_congr
    ((Quotient.congrRight (fun x y => ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientAddGroup.leftRel_pi]

/-- Finite, equal index plus inclusion determines the entire subgroup. -/
theorem eq_of_le_of_index_eq {G : Type*} [AddGroup G]
    {H K : AddSubgroup G} (hHK : H ≤ K) (hidx : H.index = K.index)
    (hK : K.index ≠ 0) : H = K := by
  apply le_antisymm hHK
  apply AddSubgroup.relIndex_eq_one.mp
  have hm := AddSubgroup.relIndex_mul_index hHK
  rw [hidx] at hm
  exact (mul_eq_right₀ hK).mp hm

/-- A full-rank integer matrix has image index equal to its absolute determinant. -/
theorem index_matrix_range {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (hM : M.det ≠ 0) :
    (Matrix.toLin' M).range.toAddSubgroup.index = M.det.natAbs := by
  let f := Matrix.toLin' M
  let e : (I → ℤ) ≃ₗ[ℤ] f.range :=
    LinearEquiv.ofInjective f (Matrix.mulVec_injective_of_det_ne_zero hM)
  have hc : f.range.subtype ∘ₗ e.toLinearMap = f := by
    ext x i
    rfl
  have hd := Submodule.natAbs_det_equiv f.range e.toAddEquiv
  change (LinearMap.det (f.range.subtype ∘ₗ e.toLinearMap)).natAbs = _ at hd
  rw [hc, ← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin'] at hd
  exact hd.symm

/-- The image of a character surjecting onto `ZMod q` has exactly index `q`. -/
theorem index_character_ker {G : Type*} [AddGroup G] (q : ℕ)
    (f : G →+ ZMod q) (hf : Function.Surjective f) : f.ker.index = q := by
  rw [← AddMonoidHom.comap_bot, AddSubgroup.index_comap_of_surjective _ hf,
    AddSubgroup.index_bot, Nat.card_zmod]

/-- Inclusion and surjectivity certify the *exact* character kernel, not a sublattice. -/
theorem matrix_range_eq_character_ker {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (hM : M.det ≠ 0) (q : ℕ)
    (hq : M.det.natAbs = q) (f : (I → ℤ) →+ ZMod q)
    (hf : Function.Surjective f)
    (hMf : ∀ w, f (M *ᵥ w) = 0) :
    (Matrix.toLin' M).range.toAddSubgroup = f.ker := by
  apply eq_of_le_of_index_eq
  · rintro x ⟨w, rfl⟩
    exact hMf w
  · rw [index_matrix_range M hM, index_character_ker q f hf, hq]
  · rw [index_character_ker q f hf, ← hq]
    exact Int.natAbs_ne_zero.mpr hM

/-- The adjugate gives the needed integral row identity over the whole image. -/
theorem adjugate_character_identity {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (z w : I → ℤ) :
    (M.adjugate.transpose *ᵥ z) ⬝ᵥ (M *ᵥ w) = M.det * (z ⬝ᵥ w) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

end Erdos1Disproof




/-
# A finite-index subgroup supplies all diagonal presentation data needed by transfer

No HNF algorithm, geometric lattice structure, or imported conjecture is used.
The coefficients need not be in divisibility order and need not be positive.
-/

open Module Matrix

namespace Erdos1Disproof

/-- Exact diagonal data in an integral ambient basis. The ambient basis is a
unimodular change of coordinates, not an arbitrary rational change of coordinates. -/
theorem exists_diagonal_presentation {I : Type*} [Fintype I] [DecidableEq I]
    (L : AddSubgroup (I → ℤ)) (hL : L.index ≠ 0) :
    ∃ (b : Basis I ℤ (I → ℤ)) (a : I → ℤ) (bL : Basis I ℤ L),
      (∀ i, (bL i : I → ℤ) = a i • b i) ∧
      (∀ i, a i ≠ 0) ∧ L.index = ∏ i, (a i).natAbs := by
  let : L.FiniteIndex := ⟨hL⟩
  have hr : finrank ℤ L.toIntSubmodule = finrank ℤ (I → ℤ) :=
    L.finrank_eq_of_finiteIndex
  let b₀ := Pi.basisFun ℤ I
  refine ⟨L.toIntSubmodule.smithNormalFormTopBasis b₀ hr,
    L.toIntSubmodule.smithNormalFormCoeffs b₀ hr,
    L.toIntSubmodule.smithNormalFormBotBasis b₀ hr, ?_, ?_, ?_⟩
  · exact L.toIntSubmodule.smithNormalFormBotBasis_def b₀ hr
  · exact L.toIntSubmodule.smithNormalFormCoeffs_ne_zero b₀ hr
  · change Nat.card ((I → ℤ) ⧸ L.toIntSubmodule) = _
    rw [Nat.card_congr (L.toIntSubmodule.quotientEquivPiZMod b₀ hr).toEquiv,
      Nat.card_pi]
    simp only [Nat.card_zmod]

/-- The chosen integral ambient basis yields integer coordinate matrices which are
mutual inverses. This is enough to conjugate a bidiagonal perturbation back to
physical coordinates without changing its index. -/
theorem basis_coordinate_matrices {I : Type*} [Fintype I] [DecidableEq I]
    (b : Basis I ℤ (I → ℤ)) :
    ∃ U V : Matrix I I ℤ, U * V = 1 ∧ V * U = 1 ∧
      (∀ x, U *ᵥ x = b.equivFun.symm x) ∧
      (∀ x, V *ᵥ x = b.equivFun x) := by
  let U := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
  let V := LinearMap.toMatrix' b.equivFun.toLinearMap
  have hU (x) : U *ᵥ x = b.equivFun.symm x := by
    change (Matrix.toLin' U) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hV (x) : V *ᵥ x = b.equivFun x := by
    change (Matrix.toLin' V) x = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  refine ⟨U, V, ?_, ?_, hU, hV⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (U * V) *ᵥ x = (1 : Matrix I I ℤ) *ᵥ x
    rw [← Matrix.mulVec_mulVec, hV, hU, LinearEquiv.symm_apply_apply, Matrix.one_mulVec]
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    change (V * U) *ᵥ x = (1 : Matrix I I ℤ) *ᵥ x
    rw [← Matrix.mulVec_mulVec, hU, hV, LinearEquiv.apply_symm_apply, Matrix.one_mulVec]

end Erdos1Disproof



/-
# Elementary transfer algebra: superdiagonal cofactor and primitive characters

This is not the norm/rounding part of the transfer theorem. These lemmas isolate
its exact algebraic obligations without a cyclic-group classification or CRT.
-/

open Matrix

namespace Erdos1Disproof

/-- A nilpotent superdiagonal shift, indexed to keep the last coordinate available. -/
def shiftMatrix (R : Type*) [Zero R] [One R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j => if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Only one cofactor in the last adjugate column survives modulo the progression. -/
theorem shift_adjugate_last {R : Type*} [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    (shiftMatrix R n).adjugate i (Fin.last n) =
      if i = 0 then (-1 : R) ^ n else 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  by_cases hi : i = 0
  · subst i
    have hm : (shiftMatrix R n).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove = 1 := by
      ext j k
      simp [shiftMatrix, Matrix.submatrix, Matrix.one_apply, Fin.ext_iff]
    rw [hm, Matrix.det_one]
    simp
  · cases n with
    | zero =>
      have hz : i = 0 := Fin.ext (by omega)
      exact False.elim (hi hz)
    | succ n =>
      have hc : ∀ j, ((shiftMatrix R (n + 1)).submatrix (Fin.last (n + 1)).succAbove i.succAbove) j 0 = 0 := by
        intro j
        simp [Matrix.submatrix, Fin.succAbove_ne_zero_zero hi, shiftMatrix]
      rw [Matrix.det_eq_zero_of_column_eq_zero 0 hc, mul_zero, if_neg hi]

/-- The surviving cofactor acts on the first coordinate of the perturbation vector. -/
theorem shift_adjugate_last_mulVec {R : Type*} [CommRing R] (n : ℕ) (z : Fin (n + 1) → R) :
    ((shiftMatrix R n).adjugate.transpose *ᵥ z) (Fin.last n) = (-1 : R) ^ n * z 0 := by
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, shift_adjugate_last]

/-- Exact determinant for the diagonal-plus-superdiagonal matrix; no normal form is used. -/
theorem det_diagonal_add_shift {R : Type*} [CommRing R] (n : ℕ) (a : Fin (n + 1) → R) :
    (Matrix.diagonal a + shiftMatrix R n).det = ∏ i, a i := by
  have hu : (Matrix.diagonal a + shiftMatrix R n).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hne : i ≠ j := ne_of_gt hji
    have hs : ¬ (i : ℕ) + 1 = (j : ℕ) := by
      have hlt : (j : ℕ) < (i : ℕ) := hji
      omega
    simp [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, shiftMatrix, hs]
  rw [Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_congr rfl
  intro i _
  simp [Matrix.add_apply, shiftMatrix]

/-- Casting commutes with the adjugate construction, so the shift cofactor gives
an explicit sign in the last row coefficient. -/
theorem adjugate_character_mod {n L : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (z : Fin (n + 1) → ℤ)
    (hM : M.map ((↑) : ℤ → ZMod L) = shiftMatrix (ZMod L) n)
    (hz : (z 0 : ZMod L) = 1) :
    (((M.adjugate.transpose *ᵥ z) (Fin.last n) : ℤ) : ZMod L) = (-1 : ZMod L) ^ n := by
  let f : ℤ →+* ZMod L := Int.castRingHom (ZMod L)
  have hA : M.adjugate.map ((↑) : ℤ → ZMod L) = (shiftMatrix (ZMod L) n).adjugate := by
    change f.mapMatrix M.adjugate = _
    rw [f.map_adjugate]
    change (M.map ((↑) : ℤ → ZMod L)).adjugate = _
    rw [hM]
  calc
    _ = ((M.adjugate.map ((↑) : ℤ → ZMod L)).transpose *ᵥ
        (fun i => (z i : ZMod L))) (Fin.last n) := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    _ = ((shiftMatrix (ZMod L) n).adjugate.transpose *ᵥ
        (fun i => (z i : ZMod L))) (Fin.last n) := by rw [hA]
    _ = (-1 : ZMod L) ^ n := by rw [shift_adjugate_last_mulVec, hz, mul_one]


/-- A congruence to a sign proves primitivity; passing to any divisor of a power
of the progression avoids reasoning about prime factors altogether. -/
theorem coprime_of_sign_mod {b L q : ℤ} (n e : ℕ)
    (hb : L ∣ b - (-1) ^ n) (hq : q ∣ L ^ e) : IsCoprime b q := by
  obtain ⟨w, hw⟩ := hb
  have hrep : b = (-1) ^ n + L * w := by linarith
  have hone : IsCoprime (-1 : ℤ) L := ⟨-1, 0, by ring⟩
  have hc : IsCoprime ((-1 : ℤ) ^ n) L := hone.pow_left
  rw [hrep]
  exact (hc.add_mul_left_left w).pow_right.of_isCoprime_of_dvd_right hq


/-- A single progression modulus controls *all* prime divisors of the determinant.
This exact divisibility replaces an appeal to prime factorization or CRT. -/
theorem transfer_modulus_dvd_power (h K t : ℤ) (d : ℕ) :
    (h ^ 2 * K * t) ^ d * K ∣ (h * K * t) ^ (2 * d + 1) := by
  refine ⟨h * t * (K * t) ^ d, ?_⟩
  rw [pow_add, pow_mul, pow_one]
  have hs : (h * K * t) ^ 2 = (h ^ 2 * K * t) * (K * t) := by ring
  rw [hs, mul_pow]
  ring

/-- Under the progression congruences, the last adjugate character coefficient is
coprime to any divisor of a power of that progression modulus. -/
theorem adjugate_character_coprime {n L q : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (z : Fin (n + 1) → ℤ)
    (hM : M.map ((↑) : ℤ → ZMod L) = shiftMatrix (ZMod L) n)
    (hz : (z 0 : ZMod L) = 1) (e : ℕ) (hq : (q : ℤ) ∣ (L : ℤ) ^ e) :
    IsCoprime ((M.adjugate.transpose *ᵥ z) (Fin.last n)) (q : ℤ) := by
  apply coprime_of_sign_mod n e ?_ hq
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp
  have hc := adjugate_character_mod M z hM hz
  push_cast
  rw [hc, sub_self]

/-- A primitive integer coefficient gives an onto modular row character. -/
def rowCharacter {I : Type*} [Fintype I] (q : ℕ) (b : I → ℤ) :
    (I → ℤ) →+ ZMod q where
  toFun x := (b ⬝ᵥ x : ℤ)
  map_zero' := by simp
  map_add' x y := by simp [dotProduct_add]

theorem rowCharacter_surjective {I : Type*} [Fintype I] [DecidableEq I]
    (q : ℕ) (b : I → ℤ) (j : I) (hj : IsCoprime (b j) (q : ℤ)) :
    Function.Surjective (rowCharacter q b) := by
  obtain ⟨s, t, hst⟩ := hj
  have hc : (s : ZMod q) * (b j : ZMod q) = 1 := by
    have := congrArg (fun a : ℤ => (a : ZMod q)) hst
    simpa using this
  intro y
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective y
  refine ⟨Pi.single j (s * k), ?_⟩
  change ((b ⬝ᵥ Pi.single j (s * k) : ℤ) : ZMod q) = y
  rw [dotProduct_single]
  push_cast
  calc
    (b j : ZMod q) * ((s : ZMod q) * (k : ZMod q)) =
        ((s : ZMod q) * (b j : ZMod q)) * (k : ZMod q) := by ring
    _ = y := by rw [hc, one_mul, hk]

end Erdos1Disproof






/-
# Uniform perturbation estimate for the elementary integer transfer

This avoids geometric lattice admissibility APIs and avoids a Neumann series.
The fixed matrices only have to supply the two error bounds in the hypothesis.
-/

namespace Erdos1Disproof

/-- A fixed-size graph perturbation loses only an additive constant in scale.
In application `v = H w`, `a = alpha dot v`, and `e,f` are the matrix/rounding errors. -/
theorem slab_perturbation_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v e : E) (a f Q C : ℝ) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (he : ‖e‖ ≤ C * ‖v‖) (hf : |f| ≤ C * ‖v‖) :
    (Q - C) * max ‖v‖ |a| ≤ max ‖Q • v + e‖ |Q * a + f| := by
  have hv : Q * ‖v‖ ≤ ‖Q • v + e‖ + ‖e‖ := by
    calc
      _ = ‖Q • v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hQ]
      _ = ‖(Q • v + e) - e‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have ha : Q * |a| ≤ |Q * a + f| + |f| := by
    calc
      _ = |Q * a| := by rw [abs_mul, abs_of_nonneg hQ]
      _ = |(Q * a + f) - f| := by rw [add_sub_cancel_right]
      _ ≤ _ := by simpa using abs_sub_le (Q * a + f) 0 f
  by_cases h : ‖v‖ ≤ |a|
  · rw [max_eq_right h]
    have herr := mul_le_mul_of_nonneg_left h hC
    have hout := le_max_right ‖Q • v + e‖ |Q * a + f|
    nlinarith
  · rw [max_eq_left (le_of_not_ge h)]
    have hout := le_max_left ‖Q • v + e‖ |Q * a + f|
    nlinarith

/-- Strict slack then excludes the *whole* coefficient box, uniformly over all w. -/
theorem coefficient_box_excluded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v e : E) (a f Q C rho R : ℝ) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (he : ‖e‖ ≤ C * ‖v‖) (hf : |f| ≤ C * ‖v‖)
    (hQC : 0 ≤ Q - C) (hslack : rho ≤ max ‖v‖ |a|)
    (hscale : R < (Q - C) * rho) :
    ¬ (‖Q • v + e‖ ≤ R ∧ |Q * a + f| ≤ R) := by
  intro hbox
  have hl := slab_perturbation_lower_bound v e a f Q C hQ hC he hf
  have hm := mul_le_mul_of_nonneg_left hslack hQC
  have hr : max ‖Q • v + e‖ |Q * a + f| ≤ R := max_le hbox.1 hbox.2
  linarith

/-- The elementary numerical replacement for a Neumann-series argument.
One obtains the hypothesis by applying the fixed inverse matrix to the error equation. -/
theorem error_bound_of_inverse_equation {x beta gamma Q : ℝ}
    (hx : 0 ≤ x) (hg : 0 ≤ gamma)
    (hQ : 2 * gamma < Q) (he : Q * x ≤ beta + gamma * x) :
    x ≤ 2 * beta / Q := by
  have hQ0 : 0 < Q := by linarith
  apply (le_div_iff₀ hQ0).mpr
  nlinarith

end Erdos1Disproof



/-
# Short-vector and binary-digit lemmas used in the global architecture audit

These results do not import or use `Submission.Spec` or an Erdős conjecture.
-/

open scoped BigOperators
open Filter Matrix

namespace Erdos1Disproof

def Ternary {I : Type*} (z : I → ℤ) : Prop := ∀ i, |z i| ≤ 1

/-- Pure charge doubles under the full height pullback. No realization hypothesis
is needed for this exclusion statement. -/
theorem pure_charge_pullback {I J : Type*} [Fintype I] [Fintype J]
    (K : AddSubgroup (J → ℤ)) (h : K →+ ℤ)
    (hshort : ∀ u : K, Ternary (u : J → ℤ) → |h u| ≤ 1 ∧ (h u = 0 → (u : J → ℤ) = 0))
    (hcharge : ∀ u : K, (∑ j, (u : J → ℤ) j) = 2 * h u)
    (L : AddSubgroup (I → ℤ)) (g : ℤ)
    (hpure : ∀ v ∈ L, Ternary v → v ≠ 0 → |∑ i, v i| = g)
    (u : I → K) (hu : ∀ i, Ternary (u i : J → ℤ))
    (hL : (fun i => h (u i)) ∈ L) (hne : (fun i => (u i : J → ℤ)) ≠ 0) :
    |∑ i, ∑ j, (u i : J → ℤ) j| = 2 * g := by
  have ht : Ternary (fun i => h (u i)) := fun i => (hshort (u i) (hu i)).1
  have hn : (fun i => h (u i)) ≠ 0 := by
    intro hz
    apply hne
    funext i
    exact (hshort (u i) (hu i)).2 (congrFun hz i)
  have hp := hpure _ hL ht hn
  simp_rw [hcharge, ← Finset.mul_sum, abs_mul]
  norm_num [hp]

/-- A signed binary sum with ternary digits vanishes only when every digit vanishes.
The proof uses the first digit modulo two rather than a maximum-index argument. -/
theorem ternary_binary_sum_eq_zero {k : ℕ} (e : Fin k → ℤ)
    (he : Ternary e) (hz : (∑ j, e j * (2 : ℤ) ^ (j : ℕ)) = 0) : e = 0 := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    let f : Fin k → ℤ := fun j => e j.succ
    have hf : Ternary f := fun j => he j.succ
    have hs : (∑ j, e j * (2 : ℤ) ^ (j : ℕ)) =
        e 0 + 2 * (∑ j, f j * (2 : ℤ) ^ (j : ℕ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring
    have h0 := abs_le.mp (he 0)
    have he0 : e 0 = 0 := by omega
    have hfs : (∑ j, f j * (2 : ℤ) ^ (j : ℕ)) = 0 := by omega
    have hfeq := ih f hf hfs
    funext j
    refine Fin.cases he0 (fun j => ?_) j
    exact congrFun hfeq j

/-- The whole coefficient box of a binary expansion has radius `2^k - 1`. -/
theorem abs_ternary_binary_sum_le {k : ℕ} (e : Fin k → ℤ)
    (he : Ternary e) : |∑ j, e j * (2 : ℤ) ^ (j : ℕ)| ≤ 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htail := ih (fun j => e j.succ) (fun j => he j.succ)
    have hs : (∑ j, e j * (2 : ℤ) ^ (j : ℕ)) =
        e 0 + 2 * (∑ j : Fin k, e j.succ * (2 : ℤ) ^ (j : ℕ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    calc
      _ ≤ |e 0| + |2 * (∑ j : Fin k, e j.succ * (2 : ℤ) ^ (j : ℕ))| := abs_add_le _ _
      _ = |e 0| + 2 * |∑ j : Fin k, e j.succ * (2 : ℤ) ^ (j : ℕ)| := by
        rw [abs_mul]
        norm_num
      _ ≤ 2 ^ (k + 1) - 1 := by
        have h0 := he 0
        rw [pow_succ]
        linarith

/-- A nonzero sum of distinct positive dyadic gap levels has absolute charge at least two. -/
theorem dyadic_charge_gap {k : ℕ} (e : Fin k → ℤ) (he : Ternary e) (hne : e ≠ 0) :
    2 ≤ |∑ j, e j * (2 : ℤ) ^ ((j : ℕ) + 1)| := by
  have hn : (∑ j, e j * (2 : ℤ) ^ (j : ℕ)) ≠ 0 := by
    intro hz
    exact hne (ternary_binary_sum_eq_zero e he hz)
  have hh : 1 ≤ |∑ j, e j * (2 : ℤ) ^ (j : ℕ)| := by
    have := abs_nonneg (∑ j, e j * (2 : ℤ) ^ (j : ℕ))
    have := abs_ne_zero.mpr hn
    omega
  have hs : (∑ j, e j * (2 : ℤ) ^ ((j : ℕ) + 1)) =
      2 * (∑ j, e j * (2 : ℤ) ^ (j : ℕ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [hs, abs_mul]
  norm_num
  omega

/-- An existential block choice keeps any strict normalized-index budget. -/
theorem exists_preserving_budget {a : ℕ → ℝ}
    (ha : Tendsto a atTop (nhds 1)) (n : ℕ) {D B : ℝ} (hDB : D < B) (r₀ : ℕ) :
    ∃ r, r₀ ≤ r ∧ (a r) ^ n * D < B := by
  have hh : Tendsto (fun r => (a r) ^ n * D) atTop (nhds D) := by
    simpa using (ha.pow n).mul_const D
  have hev := (hh.eventually_lt_const hDB).and (eventually_ge_atTop r₀)
  obtain ⟨r, hr, hr₀⟩ := hev.exists
  exact ⟨r, hr₀, hr⟩

/-- A relation-free integer coefficient box yields a relation-free binary-expanded
family, including relations that would identify two indexed elements. -/
theorem binary_expansion_no_relation {I : Type*} [Fintype I] (k : ℕ) (b : I → ℤ)
    (hbox : ∀ c : I → ℤ, (∀ i, |c i| ≤ (2 : ℤ) ^ k - 1) →
      (∑ i, c i * b i) = 0 → c = 0)
    (e : I × Fin k → ℤ) (he : Ternary e)
    (hz : (∑ p, e p * ((2 : ℤ) ^ (p.2 : ℕ) * b p.1)) = 0) : e = 0 := by
  let c : I → ℤ := fun i => ∑ j : Fin k, e (i, j) * (2 : ℤ) ^ (j : ℕ)
  have hc : ∀ i, |c i| ≤ (2 : ℤ) ^ k - 1 := by
    intro i
    exact abs_ternary_binary_sum_le (fun j => e (i, j)) (fun j => he (i, j))
  have hcz : (∑ i, c i * b i) = 0 := by
    dsimp [c]
    simp_rw [Finset.sum_mul]
    rw [Fintype.sum_prod_type] at hz
    simpa only [mul_assoc] using hz
  have hc0 := hbox c hc hcz
  funext p
  have hp := ternary_binary_sum_eq_zero (fun j => e (p.1, j))
    (fun j => he (p.1, j)) (congrFun hc0 p.1)
  exact congrFun hp p.2

/-- Hence the binary-expanded family really has the claimed cardinality after
turning it into a finset image. This prevents silently losing repeated entries. -/
theorem injective_of_no_ternary_relation {I : Type*} [Fintype I] (a : I → ℤ)
    (h : ∀ e : I → ℤ, Ternary e → (∑ i, e i * a i) = 0 → e = 0) :
    Function.Injective a := by
  classical
  intro i j hij
  by_contra hne
  let e : I → ℤ := Pi.single i 1 - Pi.single j 1
  have he : Ternary e := by
    intro l
    dsimp [e]
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  have hz : (∑ l, e l * a l) = 0 := by
    change e ⬝ᵥ a = 0
    simp [e, sub_dotProduct, single_dotProduct, hij]
  have hh := congrFun (h e he hz) i
  simp [e, hne] at hh

end Erdos1Disproof




/-
# Specification-shaped tail, independent of the original theorem

`SumDistinct` below is definitionally the same conjunction used in the user's
specification. The file does not import or mention the original theorem.
The final lemma is conditional on obtaining arbitrarily small positive-integer
examples; it does not assert that the missing construction has been formalized.
-/

namespace Erdos1Disproof

abbrev SumDistinct (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (S : A.powerset) => S.val.sum id).Injective

/-- Mathlib's dissociation predicate requires an additive group, so it is used
on the integer-cast image, not directly on a set of naturals. -/
theorem sumDistinct_of_addDissociated {A : Finset ℕ} {N : ℕ}
    (hsub : A ⊆ Finset.Icc 1 N)
    (hdis : AddDissociated (A.image (fun n : ℕ => (n : ℤ)) : Set ℤ)) :
    SumDistinct A N := by
  refine ⟨hsub, ?_⟩
  intro S T hST
  apply Subtype.ext
  apply Finset.image_injective (f := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have hs : (S.val.image (fun n : ℕ => (n : ℤ)) : Set ℤ) ⊆
      (A.image (fun n : ℕ => (n : ℤ)) : Set ℤ) :=
    Finset.coe_subset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp S.property))
  have ht : (T.val.image (fun n : ℕ => (n : ℤ)) : Set ℤ) ⊆
      (A.image (fun n : ℕ => (n : ℤ)) : Set ℤ) :=
    Finset.coe_subset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp T.property))
  apply hdis hs ht
  change (S.val.image (fun n : ℕ => (n : ℤ))).sum id =
    (T.val.image (fun n : ℕ => (n : ℤ))).sum id
  rw [Finset.sum_image (Nat.cast_injective (R := ℤ)).injOn,
    Finset.sum_image (Nat.cast_injective (R := ℤ)).injOn]
  change S.val.sum id = T.val.sum id at hST
  simpa only [Nat.cast_sum, id_eq] using congrArg (fun n : ℕ => (n : ℤ)) hST

/-- The logical final step uses only the quantified lower-bound hypothesis,
never the original theorem value. -/
theorem negate_bound_of_small_examples
    (hsmall : ∀ eps : ℝ, 0 < eps → ∃ (N : ℕ) (A : Finset ℕ),
      SumDistinct A N ∧ N ≠ 0 ∧ (N : ℝ) < eps * 2 ^ A.card) :
    ¬ (∃ C > (0 : ℝ), ∀ (N : ℕ) (A : Finset ℕ),
      SumDistinct A N → N ≠ 0 → C * 2 ^ A.card < N) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨N, A, hA, hN, hlt⟩ := hsmall C hC
  exact (hbound N A hA hN).not_gt hlt

end Erdos1Disproof



namespace Erdos1Disproof

/-- Complete algebraic transfer certificate: a single progression congruence,
together with determinant divisibility, gives the exact whole integer kernel.
No finite-group cyclicity theorem or CRT is used. -/
theorem exact_adjugate_kernel_of_progression {n L : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hdet : M.det ≠ 0)
    (z : Fin (n + 1) → ℤ)
    (hM : M.map ((↑) : ℤ → ZMod L) = shiftMatrix (ZMod L) n)
    (hz : (z 0 : ZMod L) = 1) (e : ℕ)
    (hq : (M.det.natAbs : ℤ) ∣ (L : ℤ) ^ e) :
    (Matrix.toLin' M).range.toAddSubgroup =
      (rowCharacter M.det.natAbs (M.adjugate.transpose *ᵥ z)).ker := by
  apply matrix_range_eq_character_ker M hdet M.det.natAbs rfl
  · exact rowCharacter_surjective _ _ (Fin.last n)
      (adjugate_character_coprime M z hM hz e hq)
  · intro w
    change (((M.adjugate.transpose *ᵥ z) ⬝ᵥ (M *ᵥ w) : ℤ) : ZMod M.det.natAbs) = 0
    rw [adjugate_character_identity]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (dvd_refl M.det.natAbs)) _

end Erdos1Disproof

