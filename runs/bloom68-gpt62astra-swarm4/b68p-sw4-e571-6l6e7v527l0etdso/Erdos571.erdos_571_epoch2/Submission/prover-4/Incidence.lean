import Submission.Hash

/-!
The coefficient count.  Each distinct edge of a specified incidence pattern
saves as many parameters as there are output coordinates.  Solving a single
Vandermonde system requires only one extra parameter (inverse determinant).
-/

open MvPolynomial Matrix
open scoped BigOperators

namespace Erdos571.Lower
noncomputable section

abbrev Coeff (F I A : Type) (e : ℕ) := (I → F) × A × Fin e

variable {F I A W S : Type} [Field F] [Fintype F] [Fintype I] [Fintype A]
  [Fintype W] [Fintype S] {e : ℕ}

def output {R : Type} [CommSemiring R] [Algebra F R]
    (c : Coeff F I A e → R) (z : I → R) (a : A) : R := by
  classical
  exact ∑ w : I → F, ∑ j : Fin e, (key w z) ^ j.val * c (w,a,j)

private theorem cramer_hom {n R B : Type} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing B] (f : R →+* B) (M : Matrix n n R) (v : n → R) (j : n) :
    f (M.cramer v j) = (M.map f).cramer (f ∘ v) j := by
  simp [Matrix.cramer_apply, RingHom.map_det, Matrix.map_updateCol]

private theorem cramer_mulVec_self {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (v : n → R) : M.cramer (M *ᵥ v) = M.det • v := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

private theorem relation_at_key
    (src : Fin e → I → W) (dst : Fin e → A → W) (read : S → W) (w : I → F)
    (hd : Fintype.card W + 1 < Fintype.card S + Fintype.card A * e) :
    ∃ P : MvPolynomial (S ⊕ Coeff F I A e) F, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (g : W → K) (c : Coeff F I A e → K),
        Function.Injective (fun k ↦ key w (g ∘ src k)) →
        (∀ k a, g (dst k a) = output c (g ∘ src k) a) →
        aeval (Sum.elim (g ∘ read) c) P = 0 := by
  classical
  let Free := {w' : I → F // w' ≠ w} × A × Fin e
  let U := W ⊕ Unit ⊕ Free
  let V := MvPolynomial U F
  let vx (u : W) : V := X (Sum.inl u)
  let vi : V := X (Sum.inr (Sum.inl ()))
  let vc (i : Free) : V := X (Sum.inr (Sum.inr i))
  let M : Matrix (Fin e) (Fin e) V := vandermonde fun k ↦ key w (vx ∘ src k)
  let rhs (a : A) (k : Fin e) : V := vx (dst k a) -
    ∑ w' : {u : I → F // u ≠ w}, ∑ j : Fin e,
      (key w'.val (vx ∘ src k)) ^ j.val * vc (w',a,j)
  let out (i : Coeff F I A e) : V :=
    if h : i.1 = w then vi * M.cramer (rhs i.2.1) i.2.2 else vc (⟨i.1,h⟩,i.2)
  have hcard : Fintype.card U < Fintype.card (S ⊕ Coeff F I A e) := by
    have he : Fintype.card {v : I → F // v ≠ w} + 1 = Fintype.card (I → F) := by
      rw [Fintype.card_subtype_compl (fun x ↦ x = w)]
      have : Fintype.card {v : I → F // v = w} = 1 := Fintype.card_unique
      rw [this]; have := Fintype.card_pos (α := I → F); omega
    simp only [U,Free,Coeff,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]
    rw [← he, add_mul]; simp only [one_mul]; omega
  obtain ⟨P,hP,hrel⟩ := polynomial_relation hcard (Sum.elim (vx ∘ read) out)
  refine ⟨P,hP,?_⟩
  intro K _ _ g c hinj heq
  let N := vandermonde fun k ↦ key w (g ∘ src k)
  have hN : N.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hinj
  let val : U → K := Sum.elim g (Sum.elim (fun _ ↦ N.det⁻¹)
    (fun i : Free ↦ c (i.1.val,i.2)))
  let φ : V →ₐ[F] K := aeval val
  have hvx (u : W) : φ (vx u) = g u := MvPolynomial.aeval_X val (.inl u)
  have hvi : φ vi = N.det⁻¹ := MvPolynomial.aeval_X val (.inr (.inl ()))
  have hvc (i : Free) : φ (vc i) = c (i.1.val,i.2) := MvPolynomial.aeval_X val (.inr (.inr i))
  have hk (v : I → F) (k : Fin e) : φ (key v (vx ∘ src k)) = key v (g ∘ src k) := by
    simp [key,hvx]
  have hM : M.map φ.toRingHom = N := by ext i j; simp [M,N,hk]
  have hr (a : A) : φ.toRingHom ∘ rhs a = N *ᵥ (fun j ↦ c (w,a,j)) := by
    funext k
    simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change φ (rhs a k) = _
    simp only [rhs,map_sub,hvx,map_sum,map_mul,map_pow,hk,hvc,heq]
    rw [output,Fintype.sum_eq_add_sum_subtype_ne _ w, add_sub_cancel_right]
    rfl
  have ho (i : Coeff F I A e) : φ (out i) = c i := by
    rcases i with ⟨u,a,j⟩
    by_cases h : u = w
    · subst u
      simp only [out,dif_pos rfl,map_mul,hvi]
      change N.det⁻¹ * φ.toRingHom (M.cramer (rhs a) j) = _
      rw [cramer_hom, hM, hr, cramer_mulVec_self, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hN]
    · simpa only [out,dif_neg h] using hvc (⟨u,h⟩,a,j)
  have H := congrArg φ hrel
  rw [comp_aeval_apply, map_zero] at H
  convert H using 2
  congr 1
  funext i; cases i <;> simp [hvx,ho]

/-- The same relation can be imposed for any of the finitely many labelled
incidence shapes having the indicated numbers of parameters. -/
theorem incidence_relation
    (hF : e*e < Fintype.card F)
    (hd : Fintype.card W + 1 < Fintype.card S + Fintype.card A * e) :
    ∃ P : MvPolynomial (S ⊕ Coeff F I A e) F, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (src : Fin e → I → W) (dst : Fin e → A → W)
        (read : S → W) (g : W → K) (c : Coeff F I A e → K),
        Function.Injective (fun k ↦ g ∘ src k) →
        (∀ k a, g (dst k a) = output c (g ∘ src k) a) →
        aeval (Sum.elim (g ∘ read) c) P = 0 := by
  classical
  let J := (Fin e → I → W) × (Fin e → A → W) × (S → W) × (I → F)
  have H (i : J) := relation_at_key i.1 i.2.1 i.2.2.1 i.2.2.2 hd
  choose Q hQ h using H
  refine ⟨∏ i, Q i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hQ i), ?_⟩
  intro K _ _ src dst read g c hi he
  obtain ⟨w,hw⟩ := exists_injective_key (fun k ↦ g ∘ src k) hi (by simpa using hF)
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (α := J) (src,dst,read,w)) <|
    h (src,dst,read,w) K g c hw he

end
end Erdos571.Lower
