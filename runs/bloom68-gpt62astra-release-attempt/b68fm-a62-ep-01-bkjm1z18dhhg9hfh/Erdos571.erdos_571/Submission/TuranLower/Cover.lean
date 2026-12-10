import Submission.TuranLower.Dimension
import Submission.TuranLower.Grid

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Generic boundedness of distinct-tuple grids covered by finitely many
lower-dimensional rational charts. This is the uniformity step: the
exceptional coefficient polynomial and the bound precede all fields,
coefficient tuples and finite projection sets. -/

namespace TuranLower
open MvPolynomial Finset

/-- An affine rational parametrization with a common denominator. A zero
denominator polynomial is permitted, in which case the chart hits nothing. -/
structure Chart (k σ ι : Type) [Field k] where
  den : MvPolynomial σ k
  num : ι → MvPolynomial σ k

/-- A point occurs as an actual specialization, away from the pole locus. -/
def Chart.Hits {k σ ι E : Type} [Field k] [Field E] [Algebra k E]
    (ch : Chart k σ ι) (y : ι → E) : Prop :=
  ∃ x : σ → E, aeval x ch.den ≠ 0 ∧ ∀ i, y i * aeval x ch.den = aeval x (ch.num i)

/-- The specialized relation for an explicit list of numerators and a
denominator. No injectivity is required of evaluation of the parameters. -/
theorem Chart.relation {k σ ι : Type} [Field k] [Fintype σ] [Fintype ι]
    (ch : Chart k σ ι) (h : Fintype.card σ < Fintype.card ι) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ {E : Type} [Field E] [Algebra k E]
      {y : ι → E}, ch.Hits y → aeval y P = 0 := by
  by_cases hden : ch.den = 0
  · refine ⟨1, one_ne_zero, ?_⟩
    rintro E _ _ y ⟨x, hx, _⟩
    simp [hden] at hx
  let R := MvPolynomial σ k
  let S := Localization.Away ch.den
  let f (i : ι) : S := algebraMap R S (ch.num i) * IsLocalization.Away.invSelf ch.den
  have hf (i) : f i * algebraMap R S ch.den = algebraMap R S (ch.num i) := by
    rw [mul_comm (f i), show f i = _ from rfl, mul_left_comm, IsLocalization.Away.mul_invSelf,
      mul_one]
  obtain ⟨P, hP, hφ⟩ := chart_obstruction hden f h
  refine ⟨P, hP, ?_⟩
  rintro E _ _ y ⟨x, hx, hy⟩
  let φ : S →ₐ[k] E := IsLocalization.Away.liftAlgHom ch.den (f := aeval x) (isUnit_iff_ne_zero.2 hx)
  have hmap (r : R) : φ (algebraMap R S r) = aeval x r :=
    IsLocalization.Away.lift_eq (S := S) (g := (aeval x).toRingHom) ch.den (isUnit_iff_ne_zero.2 hx) r
  have heq : φ ∘ f = y := by
    funext i
    apply mul_right_cancel₀ hx
    rw [Function.comp_apply, hy i, ← hmap, ← map_mul, hf, hmap]
  rw [← heq]
  exact hφ φ

/-- Product of obstructions for a finite union of low-dimensional charts. -/
theorem cover_relation {k σ ι I : Type} [Field k] [Fintype σ] [Fintype ι] [Fintype I]
    (cover : I → Chart k σ ι) (h : Fintype.card σ < Fintype.card ι) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ {E : Type} [Field E] [Algebra k E]
      {y : ι → E}, (∃ j, (cover j).Hits y) → aeval y P = 0 := by
  classical
  choose Q hQ hrel using fun j ↦ (cover j).relation h
  refine ⟨∏ j, Q j, prod_ne_zero_iff.mpr (fun j _ ↦ hQ j), ?_⟩
  rintro E _ _ y ⟨j, hj⟩
  exact (map_prod ..).trans (prod_eq_zero (mem_univ j) (hrel j hj))

private theorem eval_split {k Z Cc E : Type} [Field k] [Field E] [Algebra k E]
    (P : MvPolynomial (Z ⊕ Cc) k) (z : Z → E) (c : Cc → E) :
    eval₂ (aeval c).toRingHom z (sumRingEquiv k Z Cc P) = aeval (Sum.elim z c) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, eval₂_mul]
    exact congrArg₂ (· * ·) hp (by cases i <;> simp)

/-- Finite substitute for the genericity/compactness argument. The outputs
are split into `t` observed scalars and a shared coefficient tuple `c`.
If every distinct `t`-tuple in the projection set `S` lifts to *some* chart
with those same coefficients, `S` is uniformly small outside `g = 0`. -/
theorem cover_projection_bound {k σ Cc I : Type} [Field k] [Fintype σ] [Fintype Cc] [Fintype I]
    {t : ℕ} (cover : I → Chart k σ (Fin t ⊕ Cc)) (h : Fintype.card σ < t + Fintype.card Cc) :
    ∃ (g : MvPolynomial Cc k) (B : ℕ), g ≠ 0 ∧
      ∀ {E : Type} [Field E] [Algebra k E] (c : Cc → E), aeval c g ≠ 0 →
        ∀ S : Finset E, (∀ z : Fin t → E, (∀ i, z i ∈ S) → Function.Injective z →
          ∃ j, (cover j).Hits (Sum.elim z c)) → S.card ≤ B := by
  obtain ⟨P, hP, hrel⟩ := cover_relation cover (by simpa using h)
  have hne : sumRingEquiv k (Fin t) Cc P ≠ 0 := by simpa using hP
  obtain ⟨g, B, hg, hB⟩ := uniform_grid_bound hne
  refine ⟨g, B, hg, ?_⟩
  intro E _ _ c hc S hS
  apply hB (aeval c).toRingHom hc S
  intro z hz hi
  rw [eval_split]
  exact hrel (hS z hz hi)

end TuranLower
