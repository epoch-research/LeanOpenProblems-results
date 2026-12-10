import Submission.TupleAmalgam104
import Submission.ChordMap104

/-!
# A generic translated split chord in a common overfield

Identification of a plane-generic column with a radius fiber of a moving
row. The elementary polynomial fiber proof is the scaled version of the
unit-circle pole-coefficient argument of `MixedLens104`.
-/

open Polynomial

namespace Erdos104.ChordFiber

noncomputable section
variable {k A L : Type*} [Field k] [Field A] [Field L] [Algebra k A] [Algebra k L]
  [Algebra A L] [IsScalarTower k A L]

/-- Bivariate polynomial version of the simple pole fiber test. The polynomial in the
free coordinate is identically zero only if its top `w`-coefficient vanishes at `a`. -/
private theorem fiber_top_coeff (a b u : A) (hu : u ≠ 0) (x y : L) (hx : Transcendental A x)
    (ha : (x - algebraMap A L a) * (y - algebraMap A L b) = algebraMap A L u) (H : k[X][X])
    (hH : H.eval₂ ((Polynomial.aeval x : k[X] →ₐ[k] L).toRingHom) y = 0) :
    Polynomial.aeval a H.leadingCoeff = 0 := by
  classical
  let n := H.natDegree
  let S : A[X] := X - C a
  let s := x - algebraMap A L a
  let P : A[X] := ∑ i ∈ Finset.range (n+1),
    (H.coeff i).map (algebraMap k A) * (C b*S+C u)^i * S^(n-i)
  have hs : algebraMap A L b*s+algebraMap A L u=y*s := by dsimp [s]; linear_combination -ha
  have hP : aeval x P = 0 := by
    simp only [P,map_sum,map_mul,aeval_map_algebraMap,map_pow,map_add,aeval_C,
      S,map_sub,aeval_X]
    change ∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*(algebraMap A L b*s+algebraMap A L u)^i*s^(n-i)=0
    rw [hs]
    calc ∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*(y*s)^i*s^(n-i) =
          (∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*y^i) * s^n := by
             rw [Finset.sum_mul]; apply Finset.sum_congr rfl
             intro i hi; have hle : i ≤ n := by simpa using hi
             rw [mul_pow,←mul_assoc,mul_assoc _ (s^i),←pow_add, Nat.add_sub_of_le hle]
         _ = 0 := by rw [Polynomial.eval₂_eq_sum_range] at hH; rw [show (∑ i ∈ Finset.range (n+1), aeval x (H.coeff i)*y^i) = 0 from hH, zero_mul]
  have hid := (transcendental_iff.mp hx P) hP
  have hev := congrArg (Polynomial.eval a) hid
  simp only [P, eval_finsetSum, eval_mul, eval_add,eval_pow,eval_map,eval_C,
    S,eval_sub,eval_X,sub_self,mul_zero,zero_add,eval_zero] at hev
  rw [Finset.sum_range_succ] at hev
  have hrest : ∑ i ∈ Finset.range n, eval₂ (algebraMap k A) a (H.coeff i)*u^i*(0:A)^(n-i)=0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne', mul_zero]
  simp only [hrest, Nat.sub_self,pow_zero,mul_one,zero_add,n,coeff_natDegree] at hev
  exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero _ hu)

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

theorem radius_generic (a b u : A) (hu : u ≠ 0) (x y : L)
    (hx : Transcendental A x) (hat : Transcendental k a)
    (ha : (x-algebraMap A L a)*(y-algebraMap A L b)=algebraMap A L u) :
    AlgebraicIndependent k ![x,y] := by
  apply independent_of_nested
  intro H hH; apply leadingCoeff_eq_zero.mp
  exact transcendental_iff.mp hat _ (fiber_top_coeff a b u hu x y hx ha H hH)


private theorem deriv_transverse {u dx dy : A} (hu : u ≠ 0) (hx : dx ≠ 0) {t : L}
    (ht : Transcendental A t) : algebraMap A L dx*(algebraMap A L u/t) + t*algebraMap A L dy ≠ 0 := by
  intro he
  let P : A[X] := C (dx*u) + X^2 * C dy
  have ht0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hv : aeval t P = 0 := by
    simp only [P,map_add,aeval_C,map_mul,map_pow,aeval_X]
    field_simp at he; linear_combination he
  have hh := congrArg (Polynomial.eval 0) (transcendental_iff.mp ht _ hv)
  simp [P,hu,hx] at hh

private theorem trans_shift {t : L} (ht : Transcendental A t) (a : A) :
    Transcendental A (algebraMap A L a+t) := by
  intro h; apply ht; apply mem_algebraicClosure_iff.mp
  rw [←add_sub_cancel_left (algebraMap A L a) t]
  exact (algebraicClosure A L).sub_mem (mem_algebraicClosure_iff.mpr h)
    ((algebraicClosure A L).algebraMap_mem a)

open ChordMap

private theorem map_ev {E W : Type*} [Field E] [Field W] [Algebra k E] [Algebra k W]
    (φ : E →ₐ[k] W) (f : RatFunc k) (x : E) : φ (ev f x) = ev f (φ x) := by
  simp only [ev,map_div₀,aeval_algHom_apply]

universe u v w

/-- Test the transformed discriminant at *arbitrary* common embeddings at
which the source is on a nonzero squared-radius fiber and a chosen row
velocity meets that fiber transversely. A plane-dominant column and
nonconstant coordinates of the row suffice for this to certify an isometry.
Thus the universal mixed square-class branch test applies even if the two
coordinates of the row are algebraically dependent. -/
theorem affine_of_transverse_test {k : Type u} {A : Type v} {B : Type w}
    [Field k] [CharZero k] [Field A] [Field B] [Algebra k A] [Algebra k B]
    {x y dx dy : A} {z w : B} (hx : Transcendental k x) (hy : Transcendental k y)
    (hb : AlgebraicIndependent k ![z,w]) (hd : dx ≠ 0)
    {c : k} (hc : c ≠ 0) (f g : RatFunc k) (hf : ∀ b : k, f ≠ RatFunc.C b)
    (hg : ∀ b : k, g ≠ RatFunc.C b)
    (hT : ∀ (W : Type (max v w)) [Field W] [Algebra k W] (φ : A →ₐ[k] W) (ψ : B →ₐ[k] W),
      (ψ z - φ x) * (ψ w - φ y) = algebraMap k W c →
      φ dx * (ψ w - φ y) + (ψ z-φ x)*φ dy ≠ 0 →
      let e := (ψ (ev f z)-φ (ev f x))*(ψ (ev g w)-φ (ev g y))
      e*(e-algebraMap k W c) = 0) :
    ∃ (m : kˣ) (b d : k), f=RatFunc.C (m:k)*RatFunc.X+RatFunc.C b ∧
        g=RatFunc.C ((m:k)⁻¹)*RatFunc.X+RatFunc.C d := by
  let H := RatFunc A
  let α := IsScalarTower.toAlgHom k A H
  let t : H := RatFunc.X
  let c' := algebraMap k A c
  let X := α x+t
  let Y := α y+α c'/t
  have ht : Transcendental A t := RatFunc.transcendental_X
  have hcn : c' ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have ht0 : t ≠ 0 := RatFunc.X_ne_zero
  have hxc : (X-α x)*(Y-α y) = α c' := by dsimp only [X,Y]; rw [add_sub_cancel_left,add_sub_cancel_left,mul_comm,div_mul_cancel₀ _ ht0]
  have hXY : AlgebraicIndependent k ![X,Y] := radius_generic x y c' hcn X Y (trans_shift ht x) hx hxc
  obtain ⟨W,hW,hkW,γ,ψ,heq⟩ := TupleAmalgam.exists_identify hXY hb
  let φ := γ.comp α
  have hz : ψ z = γ X := (heq 0).symm
  have hw : ψ w = γ Y := (heq 1).symm
  have hdc : γ (α c') = algebraMap k W c := φ.commutes _
  have he1 : (ψ z-φ x)*(ψ w-φ y) = algebraMap k W c := by
    rw [hz,hw,←hdc,←hxc]; simp [φ]
  have he2 : φ dx*(ψ w-φ y)+(ψ z-φ x)*φ dy ≠ 0 := by
    rw [hz,hw]
    suffices h : γ (α dx * (Y-α y) + (X-α x)*α dy) ≠ γ 0 by simpa [φ] using h
    apply γ.injective.ne
    simp only [X,Y,add_sub_cancel_left]
    change algebraMap A H dx*(algebraMap A H c'/t)+t*algebraMap A H dy ≠ 0
    exact deriv_transverse hcn hd ht
  have he := hT W φ ψ he1 he2
  refine affine_of_chord_discr f g hf hg hcn hx hy ht ?_
  apply γ.injective
  change γ (((ev f X-α (ev f x))*(ev g Y-α (ev g y))) *
    (((ev f X-α (ev f x))*(ev g Y-α (ev g y)))- α c')) = γ 0
  simpa only [map_mul,map_sub,map_ev,hz,hw,φ,AlgHom.comp_apply,hdc,map_zero] using he

end
end Erdos104.ChordFiber
