import Mathlib

/-!
# Interpolation and the cost of prescribing values

For a family of points indexed by `J` we use polynomials with a separate
coefficient for each word `J → Option I`. Each letter contributes either
one or the coordinate specified by the letter. Redundant coefficients are
harmless. This encoding lets us write interpolants simply as products.
-/
namespace Erdos571.Generic
open Finset Function
open scoped Classical
noncomputable section

abbrev Word (I J : Type) := J → Option I

variable {I J H E K : Type}

def letter [One E] (x : I → E) : Option I → E
  | none => 1
  | some i => x i

section Eval
variable [Fintype I] [Fintype J] [DecidableEq J] [CommSemiring E]

def poly (c : Word I J → E) (x : I → E) : E :=
  ∑ w, c w * ∏ j, letter x (w j)

def evaluate (c : H × Word I J → E) (x : I → E) (h : H) : E :=
  poly (fun w => c (h,w)) x

lemma evaluate_map {L : Type} [CommSemiring L] (f : E →+* L)
    (c : H × Word I J → E) (x : I → E) (h : H) :
    f (evaluate c x h) = evaluate (f ∘ c) (f ∘ x) h := by
  unfold evaluate poly
  rw [map_sum]
  refine sum_congr rfl ?_
  intro w _
  rw [map_mul,map_prod]
  refine congrArg (fun y => f (c (h,w)) * y) (prod_congr rfl ?_)
  intro j _
  cases w j <;> simp [letter]

end Eval

variable [Field K] [Field E] [Algebra K E] [Fintype I]

lemma eval_mem {x : I → E} (A : IntermediateField K E) (hx : ∀ i, x i ∈ A)
    [Fintype J] [DecidableEq J] {c : H × Word I J → E} (hc : ∀ z, c z ∈ A) (h : H) :
    evaluate c x h ∈ A := by
  apply A.sum_mem
  intro w _
  refine A.mul_mem (hc _) (A.prod_mem ?_)
  intro j _
  cases w j with
  | none => exact A.one_mem
  | some i => exact hx i

/-- A single affine linear factor equal to one at `x` and zero at `y`. -/
lemma linear_factor (K : Type) [Field K] [Algebra K E] {x y : I → E} (h : x ≠ y) :
    ∃ u : Option I → E, (∑ i, u i * letter x i) = 1 ∧ (∑ i, u i * letter y i) = 0 ∧
      ∀ A : IntermediateField K E, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) → ∀ i, u i ∈ A := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let d := x i - y i
  have hd : d ≠ 0 := sub_ne_zero.mpr hi
  let u : Option I → E := fun z => match z with
    | none => -y i * d⁻¹
    | some j => if j = i then d⁻¹ else 0
  have hval (v : I → E) : ∑ j, u j * letter v j = (v i - y i)*d⁻¹ := by
    rw [Fintype.sum_option]
    simp only [u,letter, mul_one,ite_mul, zero_mul,Fintype.sum_ite_eq']
    ring
  refine ⟨u,?_,?_,?_⟩
  · rw [hval]; exact mul_inv_cancel₀ hd
  · rw [hval,sub_self,zero_mul]
  · intro A hx hy j
    have hi' := A.inv_mem (A.sub_mem (hx i) (hy i))
    cases j with
    | none => exact A.mul_mem (A.neg_mem (hy i)) hi'
    | some j =>
      dsimp only [u]
      split
      · exact hi'
      · exact A.zero_mem

variable [Fintype J] [DecidableEq J]

/-- Coefficients for an indicator on the specified points. -/
theorem indicator (K : Type) [Field K] [Algebra K E] {v : J → I → E} (hv : Injective v) (j : J) :
    ∃ L : Word I J → E, (∀ a, poly L (v a) = if j = a then 1 else 0) ∧
      ∀ A : IntermediateField K E, (∀ a i, v a i ∈ A) → ∀ w, L w ∈ A := by
  have factors (b : J) : ∃ u : Option I → E,
      (∑ i, u i * letter (v j) i) = 1 ∧ (j ≠ b → (∑ i, u i * letter (v b) i) = 0) ∧
      ∀ A : IntermediateField K E, (∀ a i, v a i ∈ A) → ∀ i, u i ∈ A := by
    by_cases h : j = b
    · refine ⟨fun z => if z = none then 1 else 0,?_,fun e => (e h).elim,?_⟩
      · simp [letter]
      intro A ha i
      dsimp only
      split
      · exact A.one_mem
      · exact A.zero_mem
    obtain ⟨u,hx,hy,hm⟩ := linear_factor K (hv.ne h)
    exact ⟨u,hx,fun _ => hy, fun A ha => hm A (ha j) (ha b)⟩
  choose u hx hy hm using factors
  refine ⟨fun w => ∏ b, u b (w b),?_,fun A ha w => A.prod_mem (fun b _ => hm b A ha _)⟩
  intro a
  have he := Fintype.prod_sum (κ := fun _ : J => Option I)
    (fun b i => u b i * letter (v a) i)
  simp_rw [prod_mul_distrib] at he
  refine he.symm.trans ?_
  split
  · rename_i ha
    subst a
    simp only [hx,prod_const_one]
  · rename_i ha
    exact prod_eq_zero (mem_univ a) (hy a ha)

/-- If `evaluate c` is constant with value `d` at the points, the coefficients
can absorb arbitrary extra data `w`, one scalar per interpolation condition.
Given the modified coefficients, the points and `d`, both `c` and `w` are
recoverable by field operations. -/
theorem encode (K : Type) [Field K] [Algebra K E] {v : J → I → E} (hv : Injective v)
    (c : H × Word I J → E) (d : H → E) (w : H × J → E) (hc : ∀ j h, evaluate c (v j) h = d h) :
    ∃ c' : H × Word I J → E, ∀ A : IntermediateField K E,
      (∀ j i, v j i ∈ A) → (∀ h, d h ∈ A) → (∀ z, c' z ∈ A) →
      (∀ z, c z ∈ A) ∧ (∀ z, w z ∈ A) := by
  choose L he hm using indicator K hv
  let c' (z : H × Word I J) := c z + ∑ j, w (z.1,j) * L j z.2
  have val (a : J) (h : H) : evaluate c' (v a) h = d h + w (h,a) := by
    unfold evaluate poly
    simp only [c',add_mul,sum_add_distrib,sum_mul]
    rw [← hc a h]
    refine congrArg (fun x => evaluate c (v a) h + x) ?_
    rw [sum_comm]
    simp_rw [mul_assoc,← mul_sum]
    change ∑ j, w (h,j) * poly (L j) (v a) = _
    simp [he]
  refine ⟨c',?_⟩
  intro A ha hd hc'
  have hw (z : H × J) : w z ∈ A := by
    obtain ⟨h,a⟩ := z
    have := A.sub_mem (eval_mem A (ha a) hc' h) (hd h)
    rwa [val,add_sub_cancel_left] at this
  refine ⟨fun z => ?_,hw⟩
  have hsum : ∑ j, w (z.1,j) * L j z.2 ∈ A :=
    A.sum_mem (fun j _ => A.mul_mem (hw _) (hm j A ha _))
  have := A.sub_mem (hc' z) hsum
  rwa [show c' z = c z + ∑ j, w (z.1,j) * L j z.2 from rfl,add_sub_cancel_right] at this

end
end Erdos571.Generic
