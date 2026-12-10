import Submission.CircleAlgebraicity8
import Submission.SamplerPolynomial8

namespace Erdos104.LensAlgebraicity8
open Polynomial IntermediateField
open scoped IntermediateField
noncomputable section

section Field
variable {k B L : Type*} [Field k] [Field B] [Field L]

/-- Both coordinates of either lens are algebraic over the coordinate field of
the two incident anchors; here all four anchor coordinates need only be algebraic.
In particular, the pair need not determine a unique center. -/
theorem center_of_two [Algebra B L] {s₁ w₁ s₂ w₂ u v : L} (hne : s₁ ≠ s₂)
    (hs₁ : IsAlgebraic B s₁) (hw₁ : IsAlgebraic B w₁) (hs₂ : IsAlgebraic B s₂) (hw₂ : IsAlgebraic B w₂)
    (h₁ : (s₁-u)*(w₁-v)=1) (h₂ : (s₂-u)*(w₂-v)=1) : IsAlgebraic B u ∧ IsAlgebraic B v := by
  let A := algebraicClosure B L
  let a : A := ⟨s₁, mem_algebraicClosure_iff.mpr hs₁⟩
  let a' : A := ⟨w₁, mem_algebraicClosure_iff.mpr hw₁⟩
  let b : A := ⟨s₂, mem_algebraicClosure_iff.mpr hs₂⟩
  let b' : A := ⟨w₂, mem_algebraicClosure_iff.mpr hw₂⟩
  let Q : Polynomial A := C (a'-b')*(X-C a)*(X-C b)+ C (a-b)
  have hn : Q ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval a) h
    simp [Q] at he
    exact hne (congrArg Subtype.val (sub_eq_zero.mp he))
  have hroot : aeval u Q = 0 := by
    simp only [Q, map_add, map_mul, map_sub, aeval_X, aeval_C]
    change (w₁-w₂)*(u-s₁)*(u-s₂)+(s₁-s₂)=0
    linear_combination (u-s₁)*h₂ - (u-s₂)*h₁
  have hu : IsAlgebraic B u := (show IsAlgebraic A u from ⟨Q,hn,hroot⟩).restrictScalars B
  have h₁' : (u-s₁)*(v-w₁)=1 := by linear_combination h₁
  rw [sub_eq_iff_eq_add.mp (eq_inv_of_mul_eq_one_right h₁')]
  exact ⟨hu, (hu.sub hs₁).inv.add hw₁⟩

variable [Algebra k L]

/-- Monotonicity of algebraicity for concrete base intermediate fields in one ambient field. -/
theorem alg_mono {A B : IntermediateField k L} (hab : A ≤ B) {v : L} (h : IsAlgebraic A v) :
    IsAlgebraic B v := by
  let : Algebra A B := (inclusion hab).toRingHom.toAlgebra
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.tower_top B

/-- If `v` is algebraic over `k(u)` and `u` is algebraic over a larger base `B`, then `v`
is algebraic over `B`. This does not require a choice of algebra maps between the unary
subfields of different role coordinates. -/
theorem via_singleton (B : IntermediateField k L) {u v : L} (hu : IsAlgebraic B u)
    (hv : IsAlgebraic k⟮u⟯ v) : IsAlgebraic B v := by
  let A := algebraicClosure B L
  let Z := A.restrictScalars k
  have hle : k⟮u⟯ ≤ Z := adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff.mpr hu)
  exact (show IsAlgebraic A v from alg_mono hle hv).restrictScalars B

/-- Geometric forward wire used in the rank-3 test: two scalar roles `x,y` algebraically
pin the third `t` over the field `k(x,y)` on any proper true circle whose first center
coordinate is transcendental over `k`. -/
theorem shared_scalar {x y t s₁ w₁ s₂ w₂ s₃ w₃ u v : L}
    (h₁ : IsAlgebraic k⟮x⟯ s₁ ∧ IsAlgebraic k⟮x⟯ w₁)
    (h₂ : IsAlgebraic k⟮y⟯ s₂ ∧ IsAlgebraic k⟮y⟯ w₂)
    (h₃ : IsAlgebraic k⟮s₃⟯ t)
    (hu : Transcendental k u) (hne : s₁ ≠ s₂) (P : MvPolynomial (Fin 2) k)
    (hp : P ≠ 0) (hz : MvPolynomial.aeval ![s₃,w₃] P=0)
    (hc₁ : (s₁-u)*(w₁-v)=1) (hc₂ : (s₂-u)*(w₂-v)=1) (hc₃ : (s₃-u)*(w₃-v)=1) :
    IsAlgebraic k⟮x,y⟯ t := by
  let B := k⟮x,y⟯
  have hx : k⟮x⟯ ≤ B := adjoin_simple_le_iff.mpr (subset_adjoin _ _ (by simp))
  have hy : k⟮y⟯ ≤ B := adjoin_simple_le_iff.mpr (subset_adjoin _ _ (by simp))
  have h := center_of_two hne (alg_mono hx h₁.1) (alg_mono hx h₁.2)
    (alg_mono hy h₂.1) (alg_mono hy h₂.2) hc₁ hc₂
  have h' := CircleAlgebraicity8.isAlgebraic_of_splitCircle_of_isAlgebraic hu h.1 h.2 hp hc₃ hz
  exact via_singleton B h'.1 h₃

end Field

section Stage
open ESCapture SamplerPolynomial8

/-- Same entry specialized to the three simultaneous bounded-support certificates at
a sampled true star. All support polynomials in the conclusion are the actual `limitPoly`
of the stage coefficients. -/
theorem shared_of_primary {I L : Type*} {U : Ultrafilter I} [Field L] [Algebra (FieldAt U ℂ) L]
    {D : ℕ} {τ : I → ℝ} {F : Fin 3 → I → MvPolynomial (Fin 2) ℝ}
    {x s w : Fin 3 → L} {u v : L}
    (H : ∀ i, PrimaryAt U D τ (F i) (x i) (s i) (w i))
    (hx₀ : Transcendental (FieldAt U ℂ) (x 0)) (hx₁ : Transcendental (FieldAt U ℂ) (x 1))
    (ht : Transcendental (FieldAt U ℂ) (s 2)) (hu : Transcendental (FieldAt U ℂ) u)
    (hne : s 0 ≠ s 1) (inc : ∀ i, (s i-u)*(w i-v)=1) :
    IsAlgebraic (FieldAt U ℂ)⟮x 0,x 1⟯ (x 2) :=
  shared_scalar ((H 0).over_scalar hx₀) ((H 1).over_scalar hx₁) ((H 2).lz.isAlgebraic_left ht)
    hu hne _ (H 2).zw.ne_zero (H 2).zw.aeval_zero (inc 0) (inc 1) (inc 2)

end Stage
end
end Erdos104.LensAlgebraicity8
