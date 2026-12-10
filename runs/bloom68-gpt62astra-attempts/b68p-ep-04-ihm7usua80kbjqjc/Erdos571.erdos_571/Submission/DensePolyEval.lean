import Submission.PolySpec

/-! # Counting fibers of polynomial table evaluations

Evaluation at one point is surjective by varying the constant coefficients.
At two distinct points, one more monomial (a separating coordinate) suffices.
The evaluation maps are additive, so surjectivity gives the exact fiber sizes.
-/

namespace E571.Poly.DenseProof

open Fintype Finset Function

variable {A X Z L : Type} [Fintype X] [Fintype Z] [Field L]

open scoped Classical in
private noncomputable def evalHom (x : X → L) : (CF A X Z → L) →+ (A → L) where
  toFun c a := test c a x
  map_zero' := by ext a; simp [test]
  map_add' c d := by ext a; simp [test, add_mul, sum_add_distrib]

open scoped Classical in
/-- Put the vector of coefficients `t` in a single monomial column. -/
private noncomputable def column (m : Mon X Z) (t : A → L) : CF A X Z → L :=
  fun p => if p.2 = m then t p.1 else 0

private theorem eval_column (x : X → L) (m : Mon X Z) (t : A → L) (a : A) :
    evalHom x (column m t) a = t a * value m x := by
  classical
  simp [evalHom, test, column, ite_mul]

private theorem value_const (x : X → L) : value (0 : Mon X Z) x = 1 := by
  simp [value]

private theorem surj_eval (x : X → L) : Surjective (evalHom (A := A) (Z := Z) x) := by
  intro t
  exact ⟨column 0 t, funext fun a => by rw [eval_column, value_const, mul_one]⟩

private theorem surj_eval_pair (hz : 0 < card Z) {x y : X → L} (hxy : x ≠ y) :
    Surjective ((evalHom (A := A) (Z := Z) x).prod (evalHom y)) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let m : Mon X Z := fun j => if j = i then ⟨1, Nat.succ_lt_succ hz⟩ else 0
  have hm (z : X → L) : value m z = z i := by
    unfold value
    rw [Finset.prod_eq_single i]
    · simp [m]
    · intro j _ hj; simp [m, hj]
    · simp
  rintro ⟨u, v⟩
  let s (a : A) := (v a - u a) / (y i - x i)
  let t (a : A) := u a - s a * x i
  let c := column (0 : Mon X Z) t + column m s
  have hc (z : X → L) (a : A) : evalHom z c a = t a + s a * z i := by
    simp only [c, map_add, Pi.add_apply, eval_column, value_const, mul_one, hm]
  refine ⟨c, Prod.ext (funext fun a => ?_) (funext fun a => ?_)⟩
  · change evalHom x c a = u a
    rw [hc]; exact sub_add_cancel ..
  · change evalHom y c a = v a
    rw [hc]
    dsimp [t, s]
    field_simp [sub_ne_zero.mpr hi.symm]; ring

open scoped Classical in
private theorem card_zero_mul_card {C V : Type} [AddGroup C] [AddGroup V]
    [Fintype C] [Fintype V] (f : C →+ V) (hf : Surjective f) :
    #{c : C | f c = 0} * card V = card C := calc
  _ = ∑ _y : V, #{c : C | f c = 0} := by simp [mul_comm]
  _ = ∑ y : V, #{c : C | f c = y} := Finset.sum_congr rfl fun y _ =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf 0) (hf y)
  _ = card C := by simpa using sum_card_fiberwise_eq_card_filter univ univ f

private theorem eval_zero_iff (x : X → L) (c : CF A X Z → L) :
    evalHom x c = 0 ↔ ∀ a, test c a x = 0 := funext_iff

variable [Fintype A] [Fintype L] [DecidableEq A] [DecidableEq X] [DecidableEq L]

/-- The probability of passing the tests at a fixed point is `1 / q^a`. -/
theorem test_count (x : X → L) :
    #{c : CF A X Z → L | ∀ a, test c a x = 0} * card L ^ card A = card (CF A X Z → L) := by
  simpa only [eval_zero_iff, Fintype.card_fun] using
    card_zero_mul_card _ (surj_eval (A := A) (Z := Z) x)

/-- At two distinct points the probability is the square of the one-point probability. -/
theorem test_pair_count (hz : 0 < card Z) {x y : X → L} (hxy : x ≠ y) :
    #{c : CF A X Z → L | (∀ a, test c a x = 0) ∧ (∀ a, test c a y = 0)} *
      (card L ^ card A * card L ^ card A) = card (CF A X Z → L) := by
  simpa only [AddMonoidHom.prod_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    eval_zero_iff, Fintype.card_prod, Fintype.card_fun] using
    card_zero_mul_card _ (surj_eval_pair (A := A) hz hxy)

end E571.Poly.DenseProof
