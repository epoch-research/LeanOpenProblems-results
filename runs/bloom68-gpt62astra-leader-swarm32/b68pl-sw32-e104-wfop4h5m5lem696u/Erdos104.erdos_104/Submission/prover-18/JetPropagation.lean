import Submission.JetPeel

/-! # Propagation of high-order contacts from an interpolated sample -/

open Finset Polynomial
open scoped WithZero Polynomial.Bivariate

namespace Erdos104.JetInterpolation

variable {k F V J I : Type*} [Field k] [Field F] [Algebra k F]

/-- Function-field data relating discrete valuations to poles and the multiplicity
budget for zeros. -/
structure PlaceSystem (S : PoleResidues k F V) where
  val : V → Valuation F ℤᵐ⁰
  zdiv : F → V →₀ ℕ
  le_pole : ∀ v f, val v f ≤ WithZero.exp (S.pole f v : ℤ)
  order_le : ∀ v f (t : ℤ), f ≠ 0 → val v f ≤ WithZero.exp (-t) → t ≤ zdiv f v
  mass_zdiv : ∀ f, mass V (zdiv f) ≤ mass V (S.pole f)

/-- Pair with common integral-power magnitude bound `c` and relative gain `s`. -/
structure Near (v : Valuation F ℤᵐ⁰) (c s : ℤ) (x y : F) : Prop where
  left : v x ≤ WithZero.exp c
  right : v y ≤ WithZero.exp c
  diff : v (x-y) ≤ WithZero.exp (c-s)

namespace Near
variable {v : Valuation F ℤᵐ⁰} {c d s : ℤ} {x y a b : F}

theorem identical (h : v x ≤ WithZero.exp c) (s : ℤ) : Near v c s x x :=
  ⟨h,h,by simp⟩

theorem mul (h₁ : Near v c s x y) (h₂ : Near v d s a b) : Near v (c+d) s (x*a) (y*b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul,WithZero.exp_add]; exact mul_le_mul' h₁.left h₂.left
  · rw [map_mul,WithZero.exp_add]; exact mul_le_mul' h₁.right h₂.right
  · rw [show x*a-y*b=(x-y)*a+y*(a-b) by ring]
    apply le_trans (v.map_add ..) <| max_le _ _
    · rw [map_mul, show c+d-s=(c-s)+d by ring, WithZero.exp_add]
      exact mul_le_mul' h₁.diff h₂.left
    · rw [map_mul, show c+d-s=c+(d-s) by ring, WithZero.exp_add]
      exact mul_le_mul' h₁.right h₂.diff

theorem pow (h : Near v c s x y) (n : ℕ) : Near v (n*c) s (x^n) (y^n) := by
  induction n with
  | zero => simpa using (identical (v := v) (x := 1) (c := 0) (by simp) s)
  | succ n ih => simpa [pow_succ, Nat.cast_succ, add_mul] using ih.mul h

theorem symm (h : Near v c s x y) : Near v c s y x :=
  ⟨h.right, h.left, by simpa only [← neg_sub x y, v.map_neg] using h.diff⟩

end Near

private theorem bound_sum {H : ℤ} (v : Valuation F ℤᵐ⁰) (T : Finset J) (u : J → F)
    (hm : ∀ i ∈ T, v (u i) ≤ WithZero.exp H) : v (∑ i ∈ T, u i) ≤ WithZero.exp H := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [sum_insert hi]
    exact (v.map_add ..).trans <| max_le (hm _ (mem_insert_self ..)) (ih fun j hj => hm _ (mem_insert_of_mem hj))

/-- The loss in relative precision in evaluating a bivariate polynomial is
`b*r + e` where `r` bounds a pole of the second coordinates and `e` bounds
coefficient poles. No pole loss from the first (regular) coordinates. -/
theorem query_precision (val : Valuation F ℤᵐ⁰) (a b : ℕ) {x y x' y' : F} {e h r : ℤ}
    (hr : 0 ≤ r) (hx : Near val 0 (h+b*r) x x') (hy : Near val r (h+b*r) y y')
    (c : Fin (a+1) → Fin (b+1) → F) (hc : ∀ i j, val (c i j) ≤ WithZero.exp e) :
    val ((rect c).evalEval x y - (rect c).evalEval x' y') ≤ WithZero.exp (e-h) := by
  rw [rect_eval,rect_eval,← sum_sub_distrib]
  apply bound_sum; intro j _; rw [← sum_sub_distrib]; apply bound_sum; intro i _
  have h₁ := (((Near.identical (hc i j) _).mul (hx.pow i.val)).mul (hy.pow j.val)).diff
  apply h₁.trans (WithZero.exp_le_exp.mpr _)
  have hb : (j.val : ℤ) ≤ b := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have := mul_le_mul_of_nonneg_right hb hr; linarith

theorem Box.query_precision {S : PoleResidues k F V} (A : PlaceSystem S) {a b : ℕ} {E : V →₀ ℕ}
    {Q : F[X][Y]} (hQ : Box a b (S.bounded E) Q) (v : V) {x y x' y' : F} {h r : ℤ}
    (hr : 0 ≤ r) (hx : Near (A.val v) 0 (h+b*r) x x') (hy : Near (A.val v) r (h+b*r) y y') :
    A.val v (Q.evalEval x y - Q.evalEval x' y') ≤ WithZero.exp ((E v : ℤ)-h) := by
  let c : Fin (a+1) → Fin (b+1) → F := fun i j => (Q.coeff j).coeff i
  have eqn : rect c = Q := by
    ext j t
    rw [rect_coeff]
    split_ifs with ht hj
    · rfl
    · have hd := hQ.degY; simp [coeff_eq_zero_of_natDegree_lt (n := j) (by omega : Q.natDegree < j)]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQ.degX _) (by omega))]
  rw [← eqn]
  apply Erdos104.JetInterpolation.query_precision (A.val v) a b hr hx hy
  intro i j
  exact (A.le_pole v _).trans <| WithZero.exp_le_exp.mpr (by exact_mod_cast (hQ.coeff_mem j i v))

open scoped Classical in
/-- The number of allowed `(place, positive level)` slots of an effective divisor. -/
theorem slot_card {T : Finset J} (p : J → V) (level : J → ℕ) (D : V →₀ ℕ)
    (h : ∀ i ∈ T, level i < D (p i)) (K : ℕ)
    (cap : ∀ v l, (T.filter fun i => (p i,level i) = (v,l)).card ≤ K) :
    T.card ≤ K * mass V D := by
  classical
  let Z := D.support.biUnion fun v => (range (D v)).image (fun h => (v,h))
  have hz : Z.card ≤ mass V D := by
    refine card_biUnion_le.trans ?_
    exact le_trans (sum_le_sum fun v _ => (card_image_le (s := range (D v))).trans <| (card_range _).le) (le_refl _)
  refine (card_le_mul_card_image_of_maps_to (s := T) (t := Z) (f := fun i => (p i, level i))
    (fun i hi => mem_biUnion.mpr ⟨p i, Finsupp.mem_support_iff.mpr (by have := h i hi; omega),
        mem_image_of_mem _ (mem_range.mpr (h i hi))⟩) K (fun vl _ => cap vl.1 vl.2)).trans
    (Nat.mul_le_mul_left K hz)

open scoped Classical in
/-- Among records joining a *fixed* query `(x,y)` to sites on an algebraic curve
`Q=0`, even if several different neighbors are used at different levels of each
place, all records are charged to the evaluation at this one query. -/
theorem propagate [Infinite V] {S : PoleResidues k F V} (A : PlaceSystem S)
    {a b : ℕ} {E : V →₀ ℕ} {Q : F[X][Y]} (hQ : Box a b (S.bounded E) Q)
    {x y : F} (hne : Q.evalEval x y ≠ 0) (T : Finset J) (p : J → V) (level r : J → ℕ)
    (xl yl : J → F) (on_curve : ∀ j ∈ T, Q.evalEval (xl j) (yl j) = 0)
    (close_x : ∀ j ∈ T, Near (A.val (p j)) 0 ((level j:ℤ)+1+b*r j) x (xl j))
    (close_y : ∀ j ∈ T, Near (A.val (p j)) (r j:ℤ) ((level j:ℤ)+1+b*r j) y (yl j))
    (K : ℕ) (cap : ∀ v l, (T.filter fun i => (p i,level i) = (v,l)).card ≤ K) :
    T.card ≤ K * (2*mass V E + a*mass V (S.pole x) + b*mass V (S.pole y)) := by
  classical
  let u := Q.evalEval x y
  let D := E+A.zdiv u
  have h₁ : T.card ≤ K * mass V D := by
    refine slot_card p level D ?_ K cap
    intro j hj
    have hp := hQ.query_precision A _ (by positivity : (0:ℤ) ≤ r j) (close_x j hj) (close_y j hj)
    rw [on_curve j hj,sub_zero] at hp
    have ho := A.order_le (p j) u ((level j:ℤ)+1-E (p j)) hne (by simpa [neg_sub] using hp)
    change level j < E (p j) + A.zdiv u (p j); omega
  have hz := A.mass_zdiv u
  have heval : S.pole u ≤ E+a•S.pole x+b•S.pole y :=
    Box.eval_mem (S := S.toPoleSpaces) hQ (le_refl (S.pole x)) (le_refl (S.pole y))
  obtain ⟨rest,hrest⟩ := exists_add_of_le heval
  have hh : mass V (S.pole u) ≤ mass V (E+a•S.pole x+b•S.pole y) := by rw [hrest, map_add]; omega
  simp only [map_add, map_nsmul, nsmul_eq_mul, Nat.cast_id] at hh
  refine h₁.trans (Nat.mul_le_mul_left K ?_)
  rw [show D=E+A.zdiv u from rfl, map_add]; omega

end Erdos104.JetInterpolation
