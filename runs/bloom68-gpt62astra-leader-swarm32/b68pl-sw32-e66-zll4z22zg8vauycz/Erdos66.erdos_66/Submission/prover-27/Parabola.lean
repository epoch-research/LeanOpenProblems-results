import FormalConjecturesUtil

/-! # Finite-field parabolic representation counts -/

namespace Erdos66.Construction
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Number of ways to write `(a,b)` as a point on `y=x²/u` plus a point on `y=x²/v`. -/
def parabCount (u v a b : K) : ℕ :=
  (univ.filter (fun x : K ↦ x ^ 2 / u + (a - x)^2 / v = b)).card

omit [Fintype K] [DecidableEq K] in
/-- Completing the weighted square; the affine coordinate on the right is nonsingular if
`u + v ≠ 0`. -/
theorem parabEquation {u v a b x : K} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u+v ≠ 0) :
    x ^ 2 / u + (a - x)^2 / v = b ↔
      ((u + v) * x - u * a)^2 = (u*v) * ((u+v)*b - a^2) := by
  have H : (((u+v)*x-u*a)^2 - ((u*v)*((u+v)*b-a^2))) =
      (u+v) * (u*v) * (x^2 / u + (a-x)^2 / v - b) := by field_simp; ring
  rw [← sub_eq_zero (a := _ ^ 2) (b := _ * _), H, mul_eq_zero]
  simp [hu,hv,huv, sub_eq_zero]

/-- The parabola-pair character identity. -/
theorem parabCount_eq {u v a b : K} (hK : ringChar K ≠ 2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u+v ≠ 0) :
    (parabCount u v a b : ℤ) = 1 +
        (quadraticChar K u * quadraticChar K v) * quadraticChar K ((u+v)*b - a^2) := by
  classical
  let y : K := (u * v) * ((u+v)*b - a^2)
  have hcard : parabCount u v a b = ({z : K | z^2 = y} : Set K).toFinset.card := by
    apply Finset.card_bijective (fun x ↦ (u+v)*x - u*a)
    · constructor
      · intro x x' h; simpa [huv] using h
      · intro z; refine ⟨(z + u*a)/(u+v), ?_⟩; field_simp; ring
    · intro x
      simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
      exact parabEquation hu hv huv
  calc (parabCount u v a b : ℤ) = (↑(({z : K | z^2 = y} : Set K).toFinset.card) : ℤ) := by rw [hcard]
       _ = quadraticChar K y + 1 := quadraticChar_card_sqrts hK y
       _ = _ := by simp only [y, map_mul, add_comm]

/-- A fixed pair of non-opposite parabolas contributes at most two points at every target. -/
theorem parabCount_le_two {u v a b : K} (hK : ringChar K ≠ 2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u+v ≠ 0) : parabCount u v a b ≤ 2 := by
  rw [← Nat.cast_le (α := ℤ), parabCount_eq hK hu hv huv]
  rcases quadraticChar_dichotomy (F := K) hu with t|t <;>
    rcases quadraticChar_dichotomy (F := K) hv with s|s <;>
      rcases (quadraticChar_isQuadratic K) ((u+v)*b-a^2) with r|(r|r) <;>
      simp [t,s,r]

/-- Uniform total bound in terms of an `ℓ¹` norm on inverse-slope sign convolutions.
Allows distinct slope sets for the two parabola collections. -/
theorem parabSum_discrepancy (T S : Finset K) (a b : K) (hK : ringChar K ≠ 2)
    (hT : ∀ u ∈ T, u ≠ 0) (hS : ∀ v ∈ S, v ≠ 0)
    (hTS : ∀ u ∈ T, ∀ v ∈ S, u+v ≠ 0) :
    |(∑ uv ∈ T ×ˢ S, (parabCount uv.1 uv.2 a b : ℤ)) - (T.card : ℤ) * S.card|
      ≤ ∑ h : K, |∑ uv ∈ T ×ˢ S with uv.1+uv.2 = h,
          quadraticChar K uv.1 * quadraticChar K uv.2| := by
  let weight := fun uv : K × K ↦ quadraticChar K uv.1 * quadraticChar K uv.2
  let coeff := fun h : K ↦ quadraticChar K (h*b - a^2)
  let slopeSum := fun uv : K × K ↦ uv.1+uv.2
  let Sgn := fun h : K ↦ ∑ uv ∈ T ×ˢ S with slopeSum uv = h, weight uv
  have hex : (∑ uv ∈ T ×ˢ S, (parabCount uv.1 uv.2 a b : ℤ)) =
      (T.card : ℤ)*S.card + ∑ uv ∈ T ×ˢ S, weight uv * coeff (slopeSum uv) := by
    calc
      _ = ∑ uv ∈ T ×ˢ S, (1 + weight uv * coeff (slopeSum uv)) := by
        refine sum_congr rfl (fun uv huv ↦ ?_)
        obtain ⟨hi,hj⟩ := mem_product.mp huv
        exact parabCount_eq hK (hT _ hi) (hS _ hj) (hTS _ hi _ hj)
      _ = _ := by simp [sum_add_distrib]
  have hgroup : (∑ uv ∈ T ×ˢ S, weight uv * coeff (slopeSum uv)) = ∑ h : K, Sgn h * coeff h := by
    rw [← sum_fiberwise (T ×ˢ S) slopeSum (fun uv ↦ weight uv * coeff (slopeSum uv))]
    refine sum_congr rfl (fun h _ ↦ ?_)
    dsimp only [Sgn]; rw [sum_mul]
    exact sum_congr rfl (fun uv huv ↦ by rw [(mem_filter.mp huv).2])
  rw [hex, add_sub_cancel_left, hgroup]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun h _ ↦ ?_))
  change |Sgn h * quadraticChar K (h*b - a^2)| ≤ |Sgn h|
  rcases (quadraticChar_isQuadratic K) (h*b - a^2) with H | (H | H) <;> rw [H] <;> simp

end Erdos66.Construction
