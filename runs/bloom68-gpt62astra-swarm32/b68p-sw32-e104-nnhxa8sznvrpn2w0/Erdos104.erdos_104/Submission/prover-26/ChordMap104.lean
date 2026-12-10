import Mathlib

/-!
# Two unary rational maps preserving a generic split circle

A first-order calculation at zero step and at infinite step recognizes
affine maps, even when the two base coordinates of the circle are dependent.
-/

open Polynomial Function Finset

namespace Erdos104.ChordMap

noncomputable section

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
  [Algebra E L] [IsScalarTower k E L]

/-- Evaluation, with reduced relatively prime numerator and denominator. -/
def ev (f : RatFunc k) (t : E) := aeval t f.num / aeval t f.denom

def wr (f : RatFunc k) : k[X] := f.num.derivative * f.denom - f.num * f.denom.derivative

theorem affine_of_wr [CharZero k] {f : RatFunc k} {c : k} (h : wr f = C c * f.denom^2) :
    ∃ b, f = RatFunc.C c * RatFunc.X + RatFunc.C b := by
  have hd : f.denom ∣ f.num*f.denom.derivative :=
    ⟨f.num.derivative-C c*f.denom, by dsimp [wr] at h; linear_combination -h⟩
  have hd' := f.isCoprime_num_denom.symm.dvd_of_dvd_mul_left hd
  have hd0 : f.denom.natDegree = 0 := by
    by_contra hn
    exact ((natDegree_derivative_lt hn).not_ge) (natDegree_le_of_dvd hd' (derivative_ne_zero.mpr hn))
  have hq := eq_one_of_monic_natDegree_zero f.monic_denom hd0
  have hW : f.num.derivative = C c := by simpa [wr,hq] using h
  have hn : derivative (f.num-C c*X) = 0 := by simp [hW]
  have hN := eq_C_of_derivative_eq_zero hn
  refine ⟨(f.num-C c*X).coeff 0,?_⟩
  have hP : f.num = C c * X + C ((f.num-C c*X).coeff 0) := by linear_combination hN
  calc _ = algebraMap k[X] (RatFunc k) f.num := by conv_lhs => rw [← f.num_div_denom]; simp [hq]
       _ = _ := by rw [hP]; simp

private theorem zeros_const (f : RatFunc k) {x : E} (hx : Transcendental k x) :
    aeval x f.denom ≠ 0 := by
  simpa only [map_zero] using ((transcendental_iff_injective.mp hx).ne f.denom_ne_zero)

/-- Homogenized numerator for the substitution `t ↦ y + u/t`, with its
canonical power of `t` cleared. -/
def recip (p : E[X]) (y u : E) : E[X] :=
  ∑ j ∈ range (p.natDegree+1), C (p.coeff j) * (C y * X + C u)^j * X^(p.natDegree-j)

private theorem recip_at_zero (p : E[X]) (y u : E) :
    (recip p y u).eval 0 = p.leadingCoeff * u^p.natDegree := by
  classical
  simp only [recip,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_add,eval_X,mul_zero,zero_add]
  rw [sum_eq_single p.natDegree]
  · simp
  · intro i hi hne
    have hlt : 0 < p.natDegree-i := by have := mem_range.mp hi; omega
    simp [zero_pow (Nat.ne_of_gt hlt)]
  · simp

private theorem recip_at {t : L} (ht : t ≠ 0) (p : E[X]) (y u : E) :
    aeval t (recip p y u) = t^p.natDegree * aeval (algebraMap E L y+algebraMap E L u/t) p := by
  conv_rhs => rw [aeval_eq_sum_range, mul_sum]
  simp only [recip,map_sum,map_mul,aeval_C,map_add,map_pow,aeval_X,Algebra.smul_def]
  apply sum_congr rfl; intro i hi
  have hi' : i ≤ p.natDegree := by have := mem_range.mp hi; omega
  have hp : t^(p.natDegree-i)*t^i = t^p.natDegree := by rw [←pow_add,Nat.sub_add_cancel hi']
  have he : algebraMap E L y*t + algebraMap E L u = (algebraMap E L y+algebraMap E L u/t)*t := by
    field_simp
  rw [he,mul_pow,←hp]; ring

private theorem match_shifts {A B : E[X]} (hA : A.eval 0 ≠ 0) (hB : B.eval 0 ≠ 0)
    {m n : ℕ} (h : A * X^m = B * X^n) : m=n ∧ A.eval 0 = B.eval 0 := by
  rw [←coeff_zero_eq_eval_zero] at hA hB
  have hh (i) := congrArg (fun p : E[X] => p.coeff i) h
  simp only [coeff_mul_X_pow'] at hh
  have he : m=n := by
    rcases lt_trichotomy m n with hm|hm|hm
    · exact False.elim (hA (by simpa [hm.not_ge] using hh m))
    · exact hm
    · exact False.elim (hB (by simpa [hm.not_ge] using (hh n).symm))
  exact ⟨he, by simpa [he, ←coeff_zero_eq_eval_zero] using hh n⟩

private theorem trans_add {t : L} (ht : Transcendental E t) (a : E) :
    Transcendental E (algebraMap E L a + t) := by
  intro h
  apply ht
  apply mem_algebraicClosure_iff.mp
  rw [← add_sub_cancel_left (algebraMap E L a) t]
  exact (algebraicClosure E L).sub_mem (mem_algebraicClosure_iff.mpr h)
    ((algebraicClosure E L).algebraMap_mem a)

private theorem trans_div {t : L} (ht : Transcendental E t) (a : E) (ha : a ≠ 0) :
    Transcendental E (algebraMap E L a / t) := by
  intro h
  apply ht
  apply mem_algebraicClosure_iff.mp
  have ha' : algebraMap E L a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have he : algebraMap E L a / (algebraMap E L a / t) = t := by field_simp
  rw [←he]
  exact (algebraicClosure E L).div_mem ((algebraicClosure E L).algebraMap_mem a)
    (mem_algebraicClosure_iff.mpr h)


/-- If a rational increment is simple at the origin and multiplies a
reciprocally parametrized increment to give the split radius, the
(unscaled) slopes at the two ends are reciprocal. -/
private theorem slope_of_inc {P Q R S : E[X]} {t : L} (ht : Transcendental E t)
    {u y c : E} (hu : u ≠ 0) (hP : P.coeff 0 = 0) (h1 : P.coeff 1 ≠ 0)
    (hQ : Q.coeff 0 ≠ 0) (hR : R ≠ 0) (hS : S ≠ 0)
    (hh : (aeval t P / aeval t Q) *
      (aeval (algebraMap E L y+algebraMap E L u/t) R /
       aeval (algebraMap E L y+algebraMap E L u/t) S - algebraMap E L c) = algebraMap E L u) :
    P.coeff 1 * R.leadingCoeff = Q.coeff 0 * S.leadingCoeff := by
  have ht0 : t ≠ 0 := fun he => ht (he ▸ isAlgebraic_zero)
  have htr := transcendental_iff_injective.mp ht
  have hQ' : Q ≠ 0 := fun he => hQ (by simp [he])
  have hQt : aeval t Q ≠ 0 := by simpa only [map_zero] using htr.ne hQ'
  have huv := trans_add (trans_div ht u hu) y
  have hSt : aeval (algebraMap E L y + algebraMap E L u/t) S ≠ 0 := by
    simpa only [map_zero] using (transcendental_iff_injective.mp huv).ne hS
  have hA : P.divX*X = P := by simpa only [hP,C_0,add_zero] using divX_mul_X_add P
  let A := P.divX * recip R y u
  let B := (C u * Q + P * C c) * recip S y u
  have he : A * X^(S.natDegree+1) = B * X^R.natDegree := by
    apply htr
    rw [show A * X^(S.natDegree+1) = P * recip R y u * X^S.natDegree by
        dsimp only [A]; rw [pow_succ]
        conv_rhs => rw [← hA]
        ring]
    simp only [B, map_mul,map_add,aeval_C,map_pow,aeval_X,recip_at ht0]
    have aux {a b r s t u : L} (hb : b ≠ 0) (hs : s ≠ 0) (h : a/b*(r/s-t)=u) :
        a*r=(u*b+a*t)*s := by field_simp at h; linear_combination h
    have hh' := aux hQt hSt hh
    linear_combination t^R.natDegree * t^S.natDegree * hh' 
  have hA0 : A.eval 0 = P.coeff 1 * (R.leadingCoeff*u^R.natDegree) := by
    rw [show A = _ from rfl,eval_mul,recip_at_zero,← coeff_zero_eq_eval_zero,coeff_divX]
  have hB0 : B.eval 0 = (u*Q.coeff 0) * (S.leadingCoeff*u^S.natDegree) := by
    dsimp only [B]; rw [eval_mul,recip_at_zero,eval_add,eval_mul,eval_mul,eval_C,eval_C,
      ← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,hP,zero_mul,add_zero]
  have hAr := mul_ne_zero h1 (mul_ne_zero (leadingCoeff_ne_zero.mpr hR) (pow_ne_zero R.natDegree hu))
  have hBr := mul_ne_zero (mul_ne_zero hu hQ) (mul_ne_zero (leadingCoeff_ne_zero.mpr hS) (pow_ne_zero S.natDegree hu))
  obtain ⟨hd,h⟩ := match_shifts (hA0 ▸ hAr) (hB0 ▸ hBr) he
  rw [hA0,hB0,← hd,pow_succ] at h
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero S.natDegree hu) hu)
  linear_combination h

/-- Shift the argument of a `k` polynomial by an `E` coordinate and view
it in the step variable. -/
private def shift (p : k[X]) (a : E) := taylor a (p.map (algebraMap k E))

private theorem aeval_shift (p : k[X]) (a : E) (t : L) :
    aeval t (shift p a) = aeval (algebraMap E L a+t) p := by
  rw [shift,taylor_apply,aeval_comp]
  simp [aeval_map_algebraMap,add_comm]

private theorem shift_zero (p : k[X]) (a : E) : (shift p a).coeff 0 = aeval a p := by
  rw [shift,taylor_coeff_zero,eval_map,aeval_def]

private theorem shift_one (p : k[X]) (a : E) : (shift p a).coeff 1 = aeval a p.derivative := by
  rw [shift,taylor_coeff_one,derivative_map,eval_map,aeval_def]

/-- Field-valued affine maps evaluate without any denominator conditions. -/
theorem ev_affine (m b : k) (x : E) : ev (RatFunc.C m*RatFunc.X+RatFunc.C b) x =
    algebraMap k E m*x+algebraMap k E b := by
  have hr : RatFunc.C m * RatFunc.X + RatFunc.C b =
      algebraMap k[X] (RatFunc k) (C m * X + C b) := by simp
  rw [hr,ev,RatFunc.num_algebraMap,RatFunc.denom_algebraMap]
  simp


private theorem first_affine [CharZero k] (f g : RatFunc k) {u x y : E}
    (hu : u ≠ 0) (hx : Transcendental k x) {t : L} (ht : Transcendental E t)
    (hh : (ev f (algebraMap E L x+t) - algebraMap E L (ev f x)) *
      (ev g (algebraMap E L y + algebraMap E L u/t)-algebraMap E L (ev g y)) = algebraMap E L u)
    : ∃ m b : k, f=RatFunc.C m*RatFunc.X+RatFunc.C b := by
  classical
  let T := algebraMap E L
  let σ := algebraMap k E
  let p := aeval x f.num
  let q := aeval x f.denom
  let P := shift f.num x * C q - shift f.denom x * C p
  let Q := shift f.denom x * C q
  have hu' : algebraMap E L u ≠ 0 := (_root_.map_ne_zero _).mpr hu
  have hq : q ≠ 0 := zeros_const f hx
  have hP : P.coeff 0 = 0 := by simp only [P,coeff_sub,coeff_mul_C,shift_zero,q,p]; ring
  have hP1 : P.coeff 1 = aeval x (wr f) := by
    simp only [P,wr,coeff_sub,coeff_mul_C,
      shift_one,map_sub,map_mul,q,p]; ring
  have hQ : Q.coeff 0 = q^2 := by simp [Q,q,shift_zero,sq]
  have hW : wr f ≠ 0 := by
    intro h
    obtain ⟨b,hb⟩ := affine_of_wr (f:=f) (c:=0) (by simpa using h)
    rw [hb,ev_affine,ev_affine] at hh
    simp only [map_zero,zero_mul,zero_add,← IsScalarTower.algebraMap_apply,sub_self] at hh
    exact hu' hh.symm
  have hg : g.num ≠ 0 := by
    intro h
    simp [ev,h] at hh
    exact hu' hh.symm
  have hxi : aeval (T x+t) f.denom ≠ 0 := zeros_const f
    ((trans_add ht x).restrictScalars (σ.injective))
  have hpq : aeval t P / aeval t Q = ev f (T x+t)-T (ev f x) := by
    dsimp only [P,Q,ev,p,q]
    simp only [map_sub,map_mul,aeval_shift,aeval_C,map_div₀]
    exact (div_sub_div _ _ hxi ((_root_.map_ne_zero T).mpr hq)).symm
  have hR : g.num.map σ ≠ 0 := Polynomial.map_ne_zero hg
  have hS : g.denom.map σ ≠ 0 := Polynomial.map_ne_zero g.denom_ne_zero
  have hi := slope_of_inc (R:=g.num.map σ) (S:=g.denom.map σ) ht (u:=u) (y:=y) (c:=ev g y)
    hu hP (by rw [hP1]; simpa only [map_zero] using (transcendental_iff_injective.mp hx).ne hW)
    (by rw [hQ]; exact pow_ne_zero 2 hq) hR hS (by
      rw [hpq, aeval_map_algebraMap, aeval_map_algebraMap]; exact hh)
  rw [hP1,hQ,leadingCoeff_map_of_injective σ.injective, leadingCoeff_map_of_injective σ.injective] at hi
  let m := g.denom.leadingCoeff / g.num.leadingCoeff
  refine ⟨m,affine_of_wr ?_⟩
  apply transcendental_iff_injective.mp hx
  simp only [m,map_mul,map_pow,aeval_C,map_div₀]
  have hL : σ g.num.leadingCoeff ≠ 0 := (_root_.map_ne_zero σ).mpr (leadingCoeff_ne_zero.mpr hg)
  dsimp only [q,σ] at hi hL
  field_simp [hL]; linear_combination hi

/-- The coordinates of the center need only be *individually* transcendental.
Each split coordinate map is rational over the constant field. Preserving
one generic step of a prescribed nonzero squared length around this center
forces affine maps with reciprocal slopes. -/
theorem affine_of_chord [CharZero k] (f g : RatFunc k) {u x y : E}
    (hu : u ≠ 0) (hx : Transcendental k x) (hy : Transcendental k y) {t : L}
    (ht : Transcendental E t)
    (hh : (ev f (algebraMap E L x+t) - algebraMap E L (ev f x)) *
      (ev g (algebraMap E L y + algebraMap E L u/t)-algebraMap E L (ev g y)) = algebraMap E L u) :
    ∃ (m : kˣ) (b d : k), f=RatFunc.C (m:k)*RatFunc.X+RatFunc.C b ∧
        g=RatFunc.C ((m:k)⁻¹)*RatFunc.X+RatFunc.C d := by
  have hu' : algebraMap E L u ≠ 0 := (_root_.map_ne_zero _).mpr hu
  obtain ⟨m,b,hf⟩ := first_affine f g hu hx ht hh
  have he : algebraMap E L u / (algebraMap E L u / t) = t := by field_simp
  obtain ⟨s,d,hg⟩ := first_affine g f hu hy (trans_div ht _ hu) (by rw [he,mul_comm]; exact hh)
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  simp only [hf,hg,ev_affine,map_mul,map_add,← IsScalarTower.algebraMap_apply] at hh
  have hms : m*s = 1 := by
    apply (algebraMap k L).injective
    rw [map_mul,map_one]
    field_simp at hh
    apply mul_right_cancel₀ (mul_ne_zero hu' ht0)
    linear_combination hh
  let M : kˣ := Units.mkOfMulEqOne m s hms
  refine ⟨M,b,d,hf,?_⟩
  exact (inv_eq_of_mul_eq_one_right hms) ▸ hg


/-- A nonconstant unary rational coordinate at a generic point cannot
agree with any value in the base field. -/
theorem ev_ne_base (f : RatFunc k) (hn : ∀ b : k, f ≠ RatFunc.C b) {t : L}
    (ht : Transcendental E t) (b : E) : ev f t ≠ algebraMap E L b := by
  intro hh
  have hd := zeros_const f (ht.restrictScalars (algebraMap k E).injective)
  let σ := algebraMap k E
  have he : f.num.map σ = C b * f.denom.map σ := (transcendental_iff_injective.mp ht) (by
    simp only [σ,aeval_map_algebraMap,map_mul,aeval_C]
    exact (div_eq_iff hd).mp hh)
  let c := f.num.coeff f.denom.natDegree
  have hc : σ c = b := by
    simpa only [c, coeff_map, coeff_C_mul, coeff_natDegree, f.monic_denom.leadingCoeff,
      map_one,mul_one] using congrArg (fun p : E[X] => p.coeff f.denom.natDegree) he
  have hN : f.num = C c * f.denom := Polynomial.map_injective σ σ.injective (by
    rw [he,Polynomial.map_mul, map_C,hc])
  apply hn c
  conv_lhs => rw [← f.num_div_denom,hN,map_mul,RatFunc.algebraMap_C]
  exact mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)

/-- Discriminant-zero fiber form: if the target difference is either zero
or `u`, the zero branch is excluded by genericity automatically. -/
theorem affine_of_chord_discr [CharZero k] (f g : RatFunc k)
    (hf : ∀ b : k, f ≠ RatFunc.C b) (hg : ∀ b : k, g ≠ RatFunc.C b)
    {u x y : E} (hu : u ≠ 0) (hx : Transcendental k x) (hy : Transcendental k y)
    {t : L} (ht : Transcendental E t)
    (hh : let D := (ev f (algebraMap E L x+t) - algebraMap E L (ev f x)) *
              (ev g (algebraMap E L y + algebraMap E L u/t)-algebraMap E L (ev g y))
          D * (D-algebraMap E L u) = 0) :
    ∃ (m : kˣ) (b d : k), f=RatFunc.C (m:k)*RatFunc.X+RatFunc.C b ∧
        g=RatFunc.C ((m:k)⁻¹)*RatFunc.X+RatFunc.C d := by
  refine affine_of_chord f g hu hx hy ht (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ?_))
  exact mul_ne_zero (sub_ne_zero.mpr (ev_ne_base f hf (trans_add ht x) _))
    (sub_ne_zero.mpr (ev_ne_base g hg (trans_add (trans_div ht u hu) y) _))

end
end Erdos104.ChordMap
