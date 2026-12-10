import Submission.TuranLower.Indicator
import Submission.TuranLower.Monomials
import Mathlib.GroupTheory.Index

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform evaluations of a coefficient tuple at finitely many distinct
points. This uses surjectivity and equal sizes of fibers, not asymptotics. -/

namespace TuranLower
open MvPolynomial Fintype Finset
open scoped BigOperators Classical

private theorem fiber_mean {A B : Type*} [AddGroup A] [Fintype A] [AddGroup B] [Fintype B]
    (f : A →+ B) (hs : Function.Surjective f) (y : B) :
    (𝔼 c, bit (f c = y)) = (card B : ℝ)⁻¹ := by
  classical
  have he (z : B) : #{c | f c = z} = #{c | f c = y} :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hs z) (hs y)
  have ht : card A = card B * #{c | f c = y} := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset A)) (t := univ) (f := f)
      (fun _ _ ↦ mem_univ _)
    simpa only [card_univ, he, sum_const, nsmul_eq_mul, Nat.cast_id] using this
  rw [Fintype.expect_eq_sum_div_card]; simp only [bit, sum_boole]
  have ha : (0:ℝ) < card A := by exact_mod_cast Fintype.card_pos
  have hb : (0:ℝ) < card B := by exact_mod_cast Fintype.card_pos
  rw [← one_div, div_eq_div_iff ha.ne' hb.ne', one_mul, mul_comm]
  exact_mod_cast ht.symm

/-- The `i`-th polynomial has coefficients `c (i,m)`. -/
def allZero {I σ E : Type} [Fintype σ] [Field E] {d : ℕ} (c : I × Mon σ d → E) (w : σ → E) : Prop :=
  ∀ i, atPoint (fun m ↦ c (i,m)) w = 0

theorem joint_zero_mean {I σ Row E : Type} [Fintype I] [Fintype σ] [Fintype Row] [Field E]
    [Fintype E] {d : ℕ} [DecidableEq I] [DecidableEq (Mon σ d)] (hd : card Row - 1 ≤ d) (w : Row → σ → E) (hw : Function.Injective w) :
    (𝔼 c, bit (∀ j, allZero (I := I) (d := d) c (w j))) = ((card E : ℝ)^(card I * card Row))⁻¹ := by
  classical
  let f : (I × Mon σ d → E) →+ (I × Row → E) := {
    toFun := fun c j ↦ atPoint (fun m ↦ c (j.1,m)) (w j.2)
    map_zero' := by ext; simp [atPoint]
    map_add' := by intros; ext; simp [atPoint, mul_add, sum_add_distrib] }
  have hs : Function.Surjective f := by
    intro y
    choose u hu using fun i : I ↦ monomial_matrix_onto hd hw (fun j ↦ y (i,j))
    exact ⟨fun m ↦ u m.1 m.2, funext fun j ↦ congrFun (hu j.1) j.2⟩
  have hiff (c) : f c = 0 ↔ ∀ j, allZero c (w j) :=
    ⟨fun h j i ↦ congrFun h (i,j), fun h ↦ funext fun j ↦ h j.2 j.1⟩
  simp_rw [← hiff]
  simpa only [card_fun, card_prod, Nat.cast_pow] using fiber_mean f hs 0

end TuranLower
