import FormalConjecturesUtil

/-! # Normalized discriminants of two parabolas

For a fixed target and a fixed sum of the reciprocal slopes, all incidences have the
same normalized midpoint. Any one nontrivial fiber can supply a reference direction;
other fibers are translates of plus/minus a scalar multiple of that direction. -/

namespace Erdos66.PrimeHue

section Field
variable {K : Type*} [Field K]

/-- The incidence equation `x²/u + (S−x)²/v = T`, without denominators. -/
def ParQuad (u v S T x : K) : Prop := v*x^2 + u*(S-x)^2 = u*v*T

lemma parQuad_iff {u v S T x : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ParQuad u v S T x ↔ x^2/u + (S-x)^2/v = T := by
  unfold ParQuad
  field_simp


lemma parQuad_complete {u v S T x : K} (hx : ParQuad u v S T x) :
    ((u+v)*x - u*S)^2 = u*v*((u+v)*T-S^2) := by
  unfold ParQuad at hx
  linear_combination (u+v)*hx

lemma parQuad_normalize {u v S T x : K} (hx : ParQuad u v S T x)
    (hu : u ≠ 0) (hq : u+v ≠ 0) :
    (x/u - S/(u+v))^2 = v/u * (((u+v)*T-S^2)/(u+v)^2) := by
  have hx' := parQuad_complete hx
  field_simp [hu, hq]
  linear_combination hx'

lemma parQuad_midpoint {u v S T x y : K} (hx : ParQuad u v S T x)
    (hy : ParQuad u v S T y) (hxy : x ≠ y) (hu : u ≠ 0) (hq : u+v ≠ 0) :
    x/u+y/u = 2*(S/(u+v)) := by
  have h : (x-y)*((u+v)*(x+y)-2*u*S) = 0 := by
    unfold ParQuad at hx hy
    linear_combination hx-hy
  have hterm := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxy)
  field_simp [hu, hq]
  linear_combination hterm

lemma parQuad_disp_ne_zero {u v S T x y : K} (hx : ParQuad u v S T x)
    (hy : ParQuad u v S T y) (hxy : x ≠ y) (hu : u ≠ 0) (hq : u+v ≠ 0) :
    x/u - S/(u+v) ≠ 0 := by
  intro h
  have he := parQuad_midpoint hx hy hxy hu hq
  have h' : x/u = y/u := by linear_combination 2*h-he
  exact hxy ((div_left_inj' hu).mp h')

/-- Compare all collisions to a reference fiber: no need to take a square root
of a target-dependent field element. -/
lemma parQuad_oriented {u v u₀ v₀ S T x y x₀ c : K} (hu : u ≠ 0) (hu₀ : u₀ ≠ 0)
    (hh : u+v = u₀+v₀) (hs : u+v ≠ 0)
    (hx : ParQuad u v S T x) (hy : ParQuad u v S T y) (hxy : x ≠ y)
    (hx₀ : ParQuad u₀ v₀ S T x₀)
    (hc : c^2 * (v₀/u₀) = v/u) :
    let w := S/(u+v)
    let g := x₀/u₀ - w
    (x/u=w+c*g ∧ y/u=w-c*g) ∨ (y/u=w+c*g ∧ x/u=w-c*g) := by
  dsimp only
  have hm := parQuad_midpoint hx hy hxy hu hs
  have e := parQuad_normalize hx hu hs
  have e₀ := parQuad_normalize hx₀ hu₀ (by rwa [←hh])
  rw [←hh] at e₀
  have e' : (x/u - S/(u+v))^2 = (c*(x₀/u₀ - S/(u+v)))^2 := by
    rw [mul_pow, e₀, ←mul_assoc, hc, e]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp e') with H | H
  · left
    constructor
    · linear_combination H
    · linear_combination hm-H
  · right
    constructor
    · linear_combination hm-H
    · linear_combination H

/-- A noncentral reference root forces the ratio of two slope ratios to be a square.
The right side is independent of the target `S,T`. -/
lemma parQuad_ref_ratio {u v u₀ v₀ S T x x₀ : K} (hu : u ≠ 0) (hu₀ : u₀ ≠ 0)
    (hh : u+v = u₀+v₀) (hs : u+v ≠ 0)
    (hx : ParQuad u v S T x) (hx₀ : ParQuad u₀ v₀ S T x₀)
    (h₀ : x₀/u₀ - S/(u+v) ≠ 0) :
    ((x/u - S/(u+v)) / (x₀/u₀ - S/(u+v)))^2 * (v₀/u₀) = v/u := by
  have e := parQuad_normalize hx hu hs
  have e₀ := parQuad_normalize hx₀ hu₀ (by rwa [←hh])
  rw [←hh] at e₀
  rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ h₀), e, e₀]
  ring

lemma slope_of_ratio {u v c θ : K} (hu : u ≠ 0) (hc : θ^2 * c = v/u) :
    u*(1+c*θ^2) = u+v := by
  rw [mul_comm c, hc, mul_add, mul_one, mul_div_cancel₀ v hu]

/-- Distinct reciprocal slopes at a fixed nonzero total have distinct parameter
values (even distinct parameter squares). -/
lemma injOn_ratioParam {ι : Type*} {u θ : ι → K} (A : Finset ι) (hu : Set.InjOn u A)
    {c s : K} (hs : s ≠ 0) (h : ∀ i ∈ A, u i * (1+c*(θ i)^2) = s) : Set.InjOn θ A := by
  intro i hi j hj eq
  apply hu hi hj
  have hden : 1+c*(θ i)^2 ≠ 0 := by
    intro h0
    exact hs (by rw [←h i hi,h0,mul_zero])
  apply mul_right_cancel₀ hden
  exact (h i hi).trans (by rw [eq,h j hj])

lemma card_le_degree_of_bad_param {ι : Type*} (A : Finset ι) {u θ : ι → K}
    (hu : Set.InjOn u A) {c s : K} (hs : s ≠ 0)
    (h : ∀ i ∈ A, u i * (1+c*(θ i)^2) = s)
    (P : Polynomial K) (hP : P ≠ 0) (hroots : ∀ i ∈ A, P.eval (θ i) = 0) :
    A.card ≤ P.natDegree := by
  classical
  calc
    _ ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn θ
      (fun i hi => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hroots i hi)))
      (injOn_ratioParam A hu hs h)
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := P.card_roots'

end Field

end Erdos66.PrimeHue
