import Submission.BCFunction
import Submission.BCDependence
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Eliminating polynomial-evaluation constraints

Fixing a separating projection leaves one block of coefficients determined by
Vandermonde interpolation. Use the determinant as a common denominator, so the
resulting polynomial relation holds over every extension field.
-/

namespace Erdos571.Lower

open MvPolynomial

private abbrev ParamIdx (I A : Type) {K : Type} (t : K) (m : ℕ) :=
  I ⊕ (A × {s : K // s ≠ t} × Fin m)

/-- Cramer's numerator specializes to the solution coordinate times the determinant. -/
private theorem cramer_specialize {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {m : ℕ} (φ : R →ₐ[K] S)
    (M : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (v : Fin m → S)
    (h : (φ.mapMatrix M).mulVec v = φ ∘ b) (j : Fin m) :
    v j * φ M.det = φ (M.cramer b j) := by
  have hm : φ (M.cramer b j) = (φ.mapMatrix M).cramer (φ ∘ b) j := by
    simp only [Matrix.cramer_apply, AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map_updateCol]
  rw [hm, ← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, φ.map_det, mul_comm]

/-- On the chart indexed by `t`, the parameters are the input coordinates and
all coefficient blocks other than `t`. -/
private theorem chart_parametrization {K A I : Type} [Field K] [Fintype K] {m d p : ℕ}
    (xi : Fin m → Fin d → MvPolynomial I K) (eta : Fin m → A → MvPolynomial I K)
    (obs : Fin p → MvPolynomial I K) (t : K) :
    ∃ (N : CoeffIdx A K m ⊕ Fin p → MvPolynomial (ParamIdx I A t m) K)
      (D : MvPolynomial (ParamIdx I A t m) K),
      ∀ (L : Type) [Field L] [Algebra K L] (x : I → L) (c : CoeffIdx A K m → L),
        Function.Injective (fun e ↦ code t (fun k ↦ aeval x (xi e k))) →
        (∀ e i, polyOut c (fun k ↦ aeval x (xi e k)) i = aeval x (eta e i)) →
        ∃ u : ParamIdx I A t m → L, aeval u D ≠ 0 ∧
          ∀ w, Sum.elim c (fun j ↦ aeval x (obs j)) w * aeval u D = aeval u (N w) := by
  classical
  let R := MvPolynomial (ParamIdx I A t m) K
  let z (s : K) (e : Fin m) : R := rename Sum.inl (∑ k, xi e k * C (s ^ (k : ℕ)))
  let M := Matrix.vandermonde (z t)
  let b (a : A) (e : Fin m) : R := rename Sum.inl (eta e a) -
    ∑ s : {s : K // s ≠ t}, ∑ j : Fin m, X (.inr (a, s, j)) * z s.1 e ^ (j : ℕ)
  let N : CoeffIdx A K m ⊕ Fin p → R := Sum.elim
    (fun ⟨a, s, j⟩ ↦ if h : s = t then M.cramer (b a) j else X (.inr (a, ⟨s, h⟩, j)) * M.det)
    (fun j ↦ rename Sum.inl (obs j) * M.det)
  refine ⟨N, M.det, ?_⟩
  intro L _ _ x c ht hout
  let u : ParamIdx I A t m → L := Sum.elim x (fun q ↦ c (q.1, q.2.1.val, q.2.2))
  let φ : R →ₐ[K] L := aeval u
  have hren (f : MvPolynomial I K) : φ (rename Sum.inl f) = aeval x f :=
    aeval_rename Sum.inl u f
  have hX (a : A) (s : {s : K // s ≠ t}) (j : Fin m) :
      φ (X (.inr (a, s, j))) = c (a, s.1, j) := aeval_X u _
  have hz (s : K) (e : Fin m) : φ (z s e) = code s (fun k ↦ aeval x (xi e k)) := by
    change φ (rename Sum.inl _) = _
    rw [hren]
    simp [code]
  have hM : φ.mapMatrix M = Matrix.vandermonde (fun e ↦ code t (fun k ↦ aeval x (xi e k))) := by
    ext e j
    change φ (z t e ^ (j : ℕ)) = code t (fun k ↦ aeval x (xi e k)) ^ (j : ℕ)
    rw [map_pow, hz]
  have hsys (a : A) : (φ.mapMatrix M).mulVec (fun j ↦ c (a, t, j)) = φ ∘ b a := by
    funext e
    change _ = φ (b a e)
    rw [hM, Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.vandermonde_apply, b, map_sub, hren, map_sum, map_mul, hX, map_pow, hz]
    apply eq_sub_of_add_eq
    have he := hout e a
    rw [polyOut, Fintype.sum_eq_add_sum_subtype_ne _ t] at he
    simpa only [mul_comm] using he
  refine ⟨u, ?_, ?_⟩
  · change φ M.det ≠ 0
    rwa [φ.map_det, hM, Matrix.det_vandermonde_ne_zero_iff]
  · rintro (⟨a, s, j⟩ | j)
    · by_cases h : s = t
      · subst s
        change c (a, t, j) * φ M.det = φ (if h : t = t then _ else _)
        rw [dif_pos rfl]
        exact cramer_specialize φ M (b a) (fun k ↦ c (a, t, k)) (hsys a) j
      · change c (a, s, j) * φ M.det = φ (if h : s = t then _ else _)
        rw [dif_neg h, map_mul, hX]
    · change aeval x (obs j) * φ M.det = φ (rename Sum.inl (obs j) * M.det)
      rw [map_mul, hren]

/-- Fewer input parameters than independent constraints and observations force
one nonzero relation on the observable data, uniformly over all extensions. -/
theorem exists_constraint_relation {K A I : Type} [Field K] [Fintype K] [Fintype A] [Fintype I]
    {m d p : ℕ} (hc : m*m*d < Fintype.card K) (hn : Fintype.card I < Fintype.card A * m + p)
    (xi : Fin m → Fin d → MvPolynomial I K) (eta : Fin m → A → MvPolynomial I K)
    (obs : Fin p → MvPolynomial I K) :
    ∃ P : MvPolynomial (CoeffIdx A K m ⊕ Fin p) K, P ≠ 0 ∧
      ∀ (L : Type) [Field L] [Algebra K L] (x : I → L) (c : CoeffIdx A K m → L),
        Function.Injective (fun e i => aeval x (xi e i)) →
        (∀ e i, polyOut c (fun k => aeval x (xi e k)) i = aeval x (eta e i)) →
        aeval (Sum.elim c (fun j => aeval x (obs j))) P = 0 := by
  classical
  have hcount (t : K) :
      Fintype.card (ParamIdx I A t m) < Fintype.card (CoeffIdx A K m ⊕ Fin p) := by
    have hk : Fintype.card K = Fintype.card {s : K // s ≠ t} + 1 := by
      rw [Fintype.card_subtype_compl (fun s : K ↦ s = t), Fintype.card_subtype_eq]
      have := Fintype.card_pos (α := K)
      omega
    simp only [ParamIdx, CoeffIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hk, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega
  choose N D hpar using chart_parametrization xi eta obs
  choose P hP hvanish using
    fun t : K ↦ exists_polynomial_relation (hcount t) (N t) (D t)
  refine ⟨∏ t, P t, Finset.prod_ne_zero_iff.mpr (fun t _ ↦ hP t), ?_⟩
  intro L _ _ x c hx hout
  obtain ⟨t, ht⟩ := exists_code_injective (fun e k ↦ aeval x (xi e k)) hx hc
  obtain ⟨u, hu, hN⟩ := hpar t L x c ht hout
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (hvanish t L u _ hu hN)

end Erdos571.Lower
