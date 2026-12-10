import Submission.JetSample

/-!
# From two simple jet roots to a residue of an implicit Euler slope

Along a line through two jets, the equation is a univariate polynomial with two
roots at `0,d`.  Its linear coefficient is therefore `O(d)`, with the bound
uniform in *all* coefficients and accounting for ordinate poles. No smooth model
or factorization of the equation is necessary for this local estimate.
-/

open Finset Polynomial
open scoped Polynomial.Bivariate WithZero

namespace Erdos104.JetInterpolation

noncomputable section
variable {F k I J V : Type*} [Field F] [Field k] [Algebra k F]

/-- Pull the equation back along `(x+t,y+s*t)`. -/
def linePoly (x y s : F) : F[X][Y] →+* F[X] :=
  eval₂RingHom (taylorAlgHom x).toRingHom (C y + C s*X)

theorem linePoly_eval (x y s t : F) (Q : F[X][Y]) :
    (linePoly x y s Q).eval t = Q.evalEval (x+t) (y+s*t) := by
  induction Q using Polynomial.induction_on with
  | C c => simp [linePoly,evalEval_C,taylor_eval,add_comm x]
  | add => simp [*]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, eval_mul,evalEval_mul,ih]
    simp [linePoly]

private theorem eval_deriv_zero (P : F[X]) : P.derivative.eval 0 = P.coeff 1 := by
  simp [← coeff_zero_eq_eval_zero, coeff_derivative]

/-- First derivative of the equation along that line. -/
theorem linePoly_one (x y s : F) (Q : F[X][Y]) :
    (linePoly x y s Q).coeff 1 = dxEval Q x y + s*Q.derivative.evalEval x y := by
  induction Q using Polynomial.induction_on with
  | C c => simp [linePoly,dxEval]
  | add f g hf hg => simp only [map_add,coeff_add, dxEval, eval_add,evalEval_add] at *; rw [hf,hg]; ring
  | monomial n c ih =>
    let P : F[X][Y] := C c*X^n
    change (linePoly x y s P).coeff 1 = dxEval P x y + s*P.derivative.evalEval x y at ih
    rw [pow_succ, ← mul_assoc]; change (linePoly x y s (P*X)).coeff 1 = dxEval (P*X) x y + s*(P*X).derivative.evalEval x y
    have h₀ := linePoly_eval x y s 0 P
    simp only [add_zero, mul_zero] at h₀
    rw [← eval_deriv_zero, map_mul, derivative_mul, eval_add, eval_mul,eval_mul,eval_deriv_zero,h₀,ih]
    simp [linePoly,dxEval, derivative_mul,eval_mul]; ring

private theorem bound_sum' {M : ℤᵐ⁰} (v : Valuation F ℤᵐ⁰) (T : Finset J) (u : J → F)
    (hm : ∀ i ∈ T, v (u i) ≤ M) : v (∑ i ∈ T, u i) ≤ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [sum_insert hi]
    exact (v.map_add ..).trans <| max_le (hm _ (mem_insert_self ..)) (ih fun j hj => hm _ (mem_insert_of_mem hj))

/-- Gauss upper bound of a given integral-power size. -/
private def Bound (v : Valuation F ℤᵐ⁰) (m : ℤ) (p : F[X]) := ∀ i, v (p.coeff i) ≤ WithZero.exp m

namespace Bound
variable {v : Valuation F ℤᵐ⁰} {p q : F[X]} {a b : ℤ}
private theorem C {z : F} (h : v z ≤ WithZero.exp a) : Bound v a (C z) := by
  intro i; simp only [coeff_C]; split_ifs; exact h; simp
private theorem X : Bound v 0 (X : F[X]) := by
  intro i; simp only [coeff_X]; split_ifs <;> simp
private theorem add (h : Bound v a p) (h' : Bound v a q) : Bound v a (p+q) := by
  intro i; rw [coeff_add]; exact (v.map_add ..).trans (max_le (h _) (h' _))
private theorem mul (h : Bound v a p) (h' : Bound v b q) : Bound v (a+b) (p*q) := by
  intro i; rw [coeff_mul]; apply bound_sum'; intro j _
  rw [map_mul,WithZero.exp_add]; exact mul_le_mul' (h _) (h' _)
private theorem pow (h : Bound v a p) (n : ℕ) : Bound v (n*a) (p^n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul,pow_zero,C_1] using (@Bound.C _ _ v 0 1 (by simp))
  | succ n ih => simpa [pow_succ,Nat.cast_succ,add_mul] using ih.mul h
private theorem finsetSum (S : Finset J) (u : J → F[X]) (h : ∀ i ∈ S, Bound v a (u i)) :
    Bound v a (∑ i ∈ S, u i) := by intro j; rw [finsetSum_coeff]; exact bound_sum' _ _ _ (fun z hz => h z hz j)
private theorem mono (h : Bound v a p) (hab : a ≤ b) : Bound v b p := fun i => (h i).trans <| WithZero.exp_le_exp.mpr hab
private theorem divX (h : Bound v a p) : Bound v a p.divX := by intro i; rw [coeff_divX]; exact h _
private theorem eval (h : Bound v a p) {t : F} (ht : v t ≤ 1) : v (p.eval t) ≤ WithZero.exp a := by
  rw [eval_eq_sum_range]; apply bound_sum'; intro n _; rw [map_mul,map_pow]
  exact (mul_le_mul' (h _) (pow_le_one' ht n)).trans (by simp)
end Bound

private theorem linePoly_bound_rect (v : Valuation F ℤᵐ⁰) {x y s : F} {a b : ℕ} {e r : ℤ}
    (c : Fin (a+1) → Fin (b+1) → F) (hc : ∀ i j, v (c i j) ≤ WithZero.exp e)
    (hr : 0 ≤ r) (hx : v x ≤ 1) (hy : v y ≤ WithZero.exp r) (hs : v s ≤ WithZero.exp r) :
    Bound v (e+b*r) (linePoly x y s (rect c)) := by
  have u : Bound v 0 (X+C x) := Bound.X.add (Bound.C (by simpa using hx))
  have z : Bound v r (C y+C s*X) := (Bound.C hy).add (by simpa only [add_zero] using (Bound.C hs).mul Bound.X)
  simp only [rect, ← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow]
  apply Bound.finsetSum; intro j _
  simp [linePoly]
  apply Bound.finsetSum; intro i _
  apply (((Bound.C (hc i j)).mul (u.pow i.val)).mul (z.pow j.val)).mono
  have hj : (j.val : ℤ) ≤ b := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have := mul_le_mul_of_nonneg_right hj hr; linarith

private theorem Bound.linear_of_roots {v : Valuation F ℤᵐ⁰} {e m : ℤ} {P : F[X]} (h : Bound v e P)
    {d : F} (hd : d ≠ 0) (hm : 0 ≤ m) (hv : v d ≤ WithZero.exp (-m)) (h₀ : P.eval 0=0) (h₁ : P.eval d=0) :
    v (P.coeff 1) ≤ WithZero.exp (e-m) := by
  have hd' : v d ≤ 1 := hv.trans <| by simpa using (WithZero.exp_le_exp.mpr (show -m ≤ 0 by omega))
  have hcd : P.divX.eval d=0 := by
    have he := congrArg (Polynomial.eval d) P.X_mul_divX_add
    simp only [eval_add,eval_mul,eval_X,eval_C] at he
    rw [← coeff_zero_eq_eval_zero] at h₀
    rw [h₀,add_zero,h₁] at he; exact (mul_eq_zero.mp he).resolve_left hd
  have he := congrArg (Polynomial.eval d) P.divX.X_mul_divX_add
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_divX,zero_add,hcd] at he
  have eq := eq_neg_of_add_eq_zero_right he
  rw [eq, v.map_neg, map_mul, sub_eq_neg_add, WithZero.exp_add]
  exact mul_le_mul' hv (h.divX.divX.eval hd')

/-- If a resolved common zero fails to have the Euler-secant residue at a place,
then its positive level is paid by the local coefficient allowance and the zero
multiplicity of its nonzero jet partial. In particular its cost doesn't depend
on how many possible partners or different secant orders occur at this place. -/
theorem Box.taylor_budget {S : PoleResidues k F V} (A : PlaceSystem S)
    {a b : ℕ} {E : V →₀ ℕ} {Q : F[X][Y]} (hq : Box a b (S.bounded E) Q)
    (v : V) (h r : ℕ) {x y d s lam : F} (hd : d ≠ 0) (hl : A.val v lam ≤ 1)
    (hx : A.val v x ≤ 1) (hy : A.val v y ≤ WithZero.exp (r : ℤ))
    (hs : A.val v s ≤ WithZero.exp (r : ℤ))
    (hc : A.val v d ≤ WithZero.exp (-((h:ℤ)+1+b*r)))
    (hz0 : Q.evalEval x y = 0) (hzd : Q.evalEval (x+d) (y+s*d) = 0)
    (hn : Q.derivative.evalEval x y ≠ 0) :
    A.val v (slope Q lam x y-lam*s) < 1 ∨ h < E v+A.zdiv (Q.derivative.evalEval x y) v := by
  let u := Q.derivative.evalEval x y
  let z := slope Q lam x y-lam*s
  let c : Fin (a+1) → Fin (b+1) → F := fun i j => (Q.coeff j).coeff i
  have eqn : rect c = Q := by
    ext j t; rw [rect_coeff]
    split_ifs with ht hj
    · rfl
    · have hd := hq.degY; simp [coeff_eq_zero_of_natDegree_lt (n := j) (by omega : Q.natDegree < j)]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hq.degX _) (by omega))]
  have hp : Bound (A.val v) ((E v:ℤ)+b*r) (linePoly x y s Q) := eqn ▸ linePoly_bound_rect _ c
    (fun i j => (A.le_pole v _).trans (WithZero.exp_le_exp.mpr (by exact_mod_cast (hq.coeff_mem j i v))))
    (by positivity) hx hy hs
  have h₁ := hp.linear_of_roots hd (by positivity) hc (by simpa only [linePoly_eval,mul_zero,add_zero] using hz0)
    (by simpa only [linePoly_eval] using hzd)
  rw [linePoly_one] at h₁
  by_cases hval : A.val v z < 1
  · exact Or.inl hval
  · right
    have he : z*u = -lam * (dxEval Q x y + s*u) := by dsimp [z,slope,u]; field_simp; ring
    have hh : A.val v u ≤ WithZero.exp (-((h:ℤ)+1-E v)) := calc
      _ = 1*A.val v u := (one_mul _).symm
      _ ≤ A.val v z*A.val v u := mul_le_mul' (le_of_not_gt hval) le_rfl
      _ = A.val v lam*A.val v (dxEval Q x y+s*u) := by rw [← map_mul,he,map_mul,(A.val v).map_neg]
      _ ≤ 1*WithZero.exp ((E v:ℤ)+b*r-(h+1+b*r)) := mul_le_mul' hl h₁
      _ = _ := by rw [one_mul]; congr 1; ring
    have hu := A.order_le v u ((h:ℤ)+1-E v) hn hh
    change h < E v+A.zdiv u v; omega

/-- Raw ordinate secant (before scaling by the local Euler multiplier). -/
def rawSec (x y x' y' : F) : F := (y'-y)/(x'-x)

theorem rawSec_symm (x y x' y' : F) : rawSec x' y' x y = rawSec x y x' y' := by
  rw [rawSec,rawSec, ← neg_sub y' y, ← neg_sub x' x,neg_div_neg_eq]

namespace HighContacts
variable {S : PoleResidues k F V} {A : PlaceSystem S} {x y : I → F} {K P a b H G : ℕ}

open scoped Classical in
private theorem taylor_left [Fintype I] [Infinite V] (C : HighContacts (J := J) A x y b K P)
    {Q : F[X][Y]} {E : V →₀ ℕ} (hQ : Box a b (S.bounded E) Q)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G)
    (B : Finset J) (hB : B ⊆ C.marks) (lam : V → F) (hlam : ∀ j ∈ B, A.val (C.place j) (lam (C.place j)) ≤ 1)
    (hroot : ∀ j ∈ B, ∀ i ∈ ({C.l j,C.r j} : Finset I), Q.evalEval (x i) (y i) = 0 ∧ Q.derivative.evalEval (x i) (y i) ≠ 0)
    (hneq : ∀ j ∈ B, x (C.r j) - x (C.l j) ≠ 0)
    (hs : ∀ j ∈ B, A.val (C.place j) (rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) ≤ WithZero.exp (C.ramp j : ℤ)) :
    (B.filter fun j => ¬ A.val (C.place j) (slope Q (lam <| C.place j) (x (C.l j)) (y (C.l j)) -
      lam (C.place j)*rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) < 1).card ≤
        (K*(2*mass V E+a*H+b*G))*Fintype.card I := by
  classical
  let s j := rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))
  let Z := B.filter fun j => ¬ A.val (C.place j) (slope Q (lam <| C.place j) (x (C.l j)) (y (C.l j)) - lam (C.place j)*s j) < 1
  apply card_le_mul_card_image_of_maps_to (s := Z) (t := univ) (f := C.l) (fun _ _ => mem_univ _)
  intro i _
  let u := Q.derivative.evalEval (x i) (y i)
  have hcard : (Z.filter fun j => C.l j=i).card ≤ K * mass V (E+A.zdiv u) := by
    refine slot_card C.place C.level (E+A.zdiv u) ?_ K ?_
    · intro j hj
      obtain ⟨hz,hi⟩ := mem_filter.mp hj; obtain ⟨hb,hbad⟩ := mem_filter.mp hz
      have hr := hroot j hb _ (mem_insert_self ..)
      have hr' := (hroot j hb _ (mem_insert_of_mem <| mem_singleton_self _)).1
      have Hx := C.nearx j (hB hb); have Hy := C.neary j (hB hb)
      have h₁ := hQ.taylor_budget A (C.place j) (C.level j) (C.ramp j) (hneq j hb) (hlam j hb)
        (by simpa using Hx.left) Hy.left (hs j hb)
        (by simpa only [← neg_sub (x (C.l j)) (x (C.r j)), (A.val (C.place j)).map_neg, zero_sub] using Hx.diff) hr.1
        (by simpa [rawSec, div_mul_cancel₀ _ (hneq j hb)] using hr') hr.2
      have hh := h₁.resolve_left hbad
      change C.level j < E (C.place j)+A.zdiv u (C.place j)
      simpa only [hi,u] using hh
    · intro v l; refine (card_le_card ?_).trans (C.cap i v l)
      intro j hj; obtain ⟨hj,hl⟩ := mem_filter.mp hj; obtain ⟨hj,hi⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hB (mem_filter.mp hj).1, Or.inl hi, hl⟩
  have heval : S.pole u ≤ E+a•S.pole (x i)+b•S.pole (y i) :=
    Box.eval_mem (S := S.toPoleSpaces) hQ.deriv (le_refl (S.pole (x i))) (le_refl (S.pole (y i)))
  obtain ⟨D,hD⟩ := exists_add_of_le heval
  have hh : mass V (S.pole u) ≤ mass V (E+a•S.pole (x i)+b•S.pole (y i)) := by rw [hD,map_add]; omega
  simp only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_id] at hh
  rw [map_add] at hcard
  refine hcard.trans (Nat.mul_le_mul_left _ ?_)
  have := A.mass_zdiv u; have := Nat.mul_le_mul_left a (hx i); have := Nat.mul_le_mul_left b (hy i); omega

open scoped Classical in
/-- Apart from the stated global budget, every retained high contact has a
residue witness at its first site. Only this one endpoint needs to be counted:
its close partner automatically belongs to the same occupied ball. -/
theorem taylor_witnesses [Fintype I] [Infinite V] (C : HighContacts (J := J) A x y b K P)
    {Q : F[X][Y]} {E : V →₀ ℕ} (hQ : Box a b (S.bounded E) Q)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G)
    (B : Finset J) (hB : B ⊆ C.marks) (lam : V → F) (hlam : ∀ j ∈ B, A.val (C.place j) (lam (C.place j)) ≤ 1)
    (hroot : ∀ j ∈ B, ∀ i ∈ ({C.l j,C.r j} : Finset I), Q.evalEval (x i) (y i) = 0 ∧ Q.derivative.evalEval (x i) (y i) ≠ 0)
    (hneq : ∀ j ∈ B, x (C.r j) - x (C.l j) ≠ 0)
    (hs : ∀ j ∈ B, A.val (C.place j) (rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) ≤ WithZero.exp (C.ramp j : ℤ)) :
    ∃ B' ⊆ B, B.card ≤ B'.card+(K*(2*mass V E+a*H+b*G))*Fintype.card I ∧
      ∀ j ∈ B', A.val (C.place j) (slope Q (lam <| C.place j) (x (C.l j)) (y (C.l j)) -
        lam (C.place j)*rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) < 1 := by
  classical
  let Good j := A.val (C.place j) (slope Q (lam <| C.place j) (x (C.l j)) (y (C.l j)) -
    lam (C.place j)*rawSec (x (C.l j)) (y (C.l j)) (x (C.r j)) (y (C.r j))) < 1
  refine ⟨B.filter Good,filter_subset _ _,?_,fun _ hj => (mem_filter.mp hj).2⟩
  have hh := C.taylor_left hQ hx hy B hB lam hlam hroot hneq hs
  have he := card_filter_add_card_filter_not (s := B) Good
  change (B.filter fun j => ¬Good j).card ≤ _ at hh
  omega

end HighContacts

end
end Erdos104.JetInterpolation
