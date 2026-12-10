import FormalConjecturesUtil

/-! A split unit circle through two independent input factors has a free center, even
when one input is only a nonconstant curve, not a freely varying point of the plane. -/
namespace Erdos104.MixedLens

open Polynomial

variable {k A L : Type*} [Field k] [Field A] [Field L] [Algebra k A] [Algebra k L] [Algebra A L]
    [IsScalarTower k A L]

/-- A generic point of the plane cannot lie on a unit conic over any algebraic extension
of its coefficient field. Consequently a lens with one constant and one free input has
one free scalar parameter over that coefficient field. -/
theorem fst_transcendental (a b : A) (x y u v : L)
    (hu : AlgebraicIndependent A ![u,v])
    (ha : (x - algebraMap A L a) * (y - algebraMap A L b) = 1)
    (hinc : (u-x)*(v-y)=1) : Transcendental A x := by
  intro hx
  let E := algebraicClosure A L
  have hxE : x ∈ E := mem_algebraicClosure_iff.mpr hx
  have ey : y = algebraMap A L b + (x-algebraMap A L a)⁻¹ := by
    have hxx : x-algebraMap A L a ≠ 0 := by rintro h; simp [h] at ha
    field_simp [hxx]; linear_combination ha
  have hyE : y ∈ E := ey ▸ E.add_mem (E.algebraMap_mem b) (E.inv_mem (E.sub_mem hxE (E.algebraMap_mem a)))
  let X' : E := ⟨x,hxE⟩
  let Y' : E := ⟨y,hyE⟩
  let P : MvPolynomial (Fin 2) E :=
    (MvPolynomial.X 0 - MvPolynomial.C X') * (MvPolynomial.X 1 - MvPolynomial.C Y') - 1
  have hP : MvPolynomial.aeval ![u,v] P = 0 := by
    simp only [P,map_sub,map_mul,map_one,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
      Matrix.cons_val_zero,Matrix.cons_val_one, sub_eq_zero]; exact hinc
  have hz := algebraicIndependent_iff.mp hu.algebraicClosure P hP
  have hbad := congrArg (MvPolynomial.eval ![X',Y']) hz
  simp [P] at hbad

/-- Bivariate polynomial version of the simple pole fiber test. The polynomial in the
free coordinate is identically zero only if its top `w`-coefficient vanishes at `a`. -/
theorem fiber_top_coeff (a b : A) (x y : L) (hx : Transcendental A x)
    (ha : (x - algebraMap A L a) * (y - algebraMap A L b) = 1) (H : k[X][X])
    (hH : H.eval₂ ((Polynomial.aeval x : k[X] →ₐ[k] L).toRingHom) y = 0) :
    Polynomial.aeval a H.leadingCoeff = 0 := by
  classical
  let n := H.natDegree
  let S : A[X] := X - C a
  let s := x - algebraMap A L a
  let P : A[X] := ∑ i ∈ Finset.range (n+1),
    (H.coeff i).map (algebraMap k A) * (C b*S+1)^i * S^(n-i)
  have hs : algebraMap A L b*s+1=y*s := by dsimp [s]; linear_combination -ha
  have hP : aeval x P = 0 := by
    simp only [P,map_sum,map_mul,aeval_map_algebraMap,map_pow,map_add,aeval_C,map_one,
      S,map_sub,aeval_X]
    change ∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*(algebraMap A L b*s+1)^i*s^(n-i)=0
    rw [hs]
    calc ∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*(y*s)^i*s^(n-i) =
          (∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*y^i) * s^n := by
             rw [Finset.sum_mul]; apply Finset.sum_congr rfl
             intro i hi; have hle : i ≤ n := by simpa using hi
             rw [mul_pow,←mul_assoc,mul_assoc _ (s^i),←pow_add, Nat.add_sub_of_le hle]
         _ = 0 := by rw [Polynomial.eval₂_eq_sum_range] at hH; rw [show (∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*y^i) = 0 from hH, zero_mul]
  have hid := (transcendental_iff.mp hx P) hP
  have hev := congrArg (Polynomial.eval a) hid
  simp only [P, eval_finsetSum, eval_mul, eval_add,eval_pow,eval_map,eval_C,eval_one,
    S,eval_sub,eval_X,sub_self,mul_zero,zero_add,one_pow,mul_one,eval_zero] at hev
  rw [Finset.sum_range_succ] at hev
  have hrest : ∑ i ∈ Finset.range n, eval₂ (algebraMap k A) a (H.coeff i)*(0:A)^(n-i)=0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne', mul_zero]
  simpa only [hrest, Nat.sub_self,pow_zero,mul_one,zero_add,n,coeff_natDegree,aeval_def] using hev

private theorem independent_of_nested (z w : L)
    (hinj : ∀ H : k[X][X], H.eval₂ ((aeval z : k[X] →ₐ[k] L).toRingHom) w = 0 → H = 0) :
    AlgebraicIndependent k ![z,w] := by
  let enc : MvPolynomial (Fin 2) k →+* k[X][X] := MvPolynomial.eval₂Hom
    (C.comp C) ![C X,X]
  let dec : k[X][X] →+* MvPolynomial (Fin 2) k := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
  have hleft : dec.comp enc = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [enc,dec]
    · intro i; fin_cases i <;> simp [enc,dec]
  let v : k[X][X] →+* L := Polynomial.eval₂RingHom (aeval z).toRingHom w
  have hv : v.comp enc = (MvPolynomial.aeval ![z,w]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [v,enc]
    · intro i; fin_cases i <;> simp [v,enc]
  apply algebraicIndependent_iff.mpr; intro H hH
  have e : v (enc H) = 0 := (RingHom.congr_fun hv H).trans hH
  have l := hinj (enc H) e
  exact (RingHom.congr_fun hleft H).symm.trans ((congrArg dec l).trans (map_zero dec))

/-- Main mixed generic-lens lemma, usable for either of the two lens roots. The first
input has `a` transcendental over `k`, with no independence of its second coordinate.
The second input varies freely over the entire field `A` of the first side. -/
theorem mixed_generic_lens (a b : A) (x y u v : L) (hat : Transcendental k a)
    (hu : AlgebraicIndependent A ![u,v])
    (ha : (x - algebraMap A L a) * (y - algebraMap A L b) = 1)
    (hinc : (u-x)*(v-y)=1) : AlgebraicIndependent k ![x,y] := by
  apply independent_of_nested
  intro H hH
  apply leadingCoeff_eq_zero.mp
  exact (transcendental_iff.mp hat _) (fiber_top_coeff a b x y (fst_transcendental a b x y u v hu ha hinc) ha H hH)

end Erdos104.MixedLens
