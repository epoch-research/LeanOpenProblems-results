import Mathlib

/-! # Exact fibers of a pair of finite-field parabolas

The inputs of the two graphs add to `X`; `fiber` counts the possible first inputs.
The companion input is `X-x`. The center `X/(a+b)` of the normalized input roots
is independent of `a` and `b` individually.
-/

namespace E66Parabola

open Finset

variable {F : Type*} [Field F]

/-- Discriminant with the slope-only factor split off. -/
def discr (h X Y : F) : F := h*Y-X^2

lemma square_id {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (X Y x : F) :
    ((a+b)*x-a*X)^2 - a*b*discr (a+b) X Y =
      ((a+b)*a*b)*(x^2/a+(X-x)^2/b-Y) := by
  unfold discr; field_simp; ring

lemma fiber_eq_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hh : a+b ≠ 0) (X Y x : F) :
    x^2/a+(X-x)^2/b = Y ↔ ((a+b)*x-a*X)^2 = a*b*discr (a+b) X Y := by
  have hz : (a+b)*a*b ≠ 0 := mul_ne_zero (mul_ne_zero hh ha) hb
  rw [← sub_eq_zero (b := a*b*discr ..), square_id ha hb, mul_eq_zero, or_iff_right hz, sub_eq_zero]

/-- Left coordinates of the ordered fiber, with no multiplicities. -/
def fiber [Fintype F] [DecidableEq F] (a b X Y : F) : Finset F :=
  univ.filter fun x ↦ x^2/a+(X-x)^2/b=Y

@[simp] lemma mem_fiber [Fintype F] [DecidableEq F] {a b X Y x : F} :
    x ∈ fiber a b X Y ↔ x^2/a+(X-x)^2/b=Y := by simp [fiber]

lemma fiber_card [Fintype F] [DecidableEq F] (hc : ringChar F ≠ 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hh : a+b ≠ 0) (X Y : F) :
    ((fiber a b X Y).card : ℤ) = 1+(quadraticChar F (discr (a+b) X Y))*(quadraticChar F a)*(quadraticChar F b) := by
  classical
  let r := {u : F | u^2 = a*b*discr (a+b) X Y}.toFinset
  have e : (fiber a b X Y).card = r.card := by
    apply Finset.card_bij' (fun x _ ↦ (a+b)*x-a*X) (fun u _ ↦ (u+a*X)/(a+b))
    · intro x hx; change _ ∈ Set.toFinset _; rw [Set.mem_toFinset]; exact (fiber_eq_iff ha hb hh X Y x).mp (mem_fiber.mp hx)
    · intro u hu; rw [mem_fiber, fiber_eq_iff ha hb hh]
      simp [field]; simpa [r] using hu
    · intro x _; field_simp; ring
    · intro u _; field_simp; ring
  rw [e]; change (↑{u : F | u^2 = a*b*discr (a+b) X Y}.toFinset.card : ℤ) = _
  rw [quadraticChar_card_sqrts hc]; simp [map_mul, mul_comm, mul_left_comm, add_comm]

lemma fiber_card_le_two [Fintype F] [DecidableEq F] (hc : ringChar F ≠ 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hh : a+b ≠ 0) (X Y : F) : (fiber a b X Y).card ≤ 2 := by
  have h := fiber_card hc ha hb hh X Y
  by_cases hD : discr (a+b) X Y = 0
  · simp [hD] at h; omega
  · rcases quadraticChar_dichotomy ha with A|A <;> rcases quadraticChar_dichotomy hb with B|B <;>
      rcases quadraticChar_dichotomy hD with D|D <;> rw [A,B,D] at h <;> omega

/-- Degenerate discriminants give a unique possible normalized left input. -/
lemma normalized_eq_of_discr_zero {a b X Y x : F} (ha : a ≠ 0) (hb : b ≠ 0) (hh : a+b ≠ 0)
    (hrel : x^2/a+(X-x)^2/b=Y) (hd : discr (a+b) X Y = 0) : x/a=X/(a+b) := by
  have eq := (fiber_eq_iff ha hb hh X Y x).mp hrel
  rw [hd, mul_zero, sq_eq_zero_iff, sub_eq_zero] at eq
  field_simp; linear_combination eq

/-- Two projective parameters over distinct left slopes cannot coincide when the
sum of the denominator slopes is fixed. -/
lemma ratio_injective {h : F} (hh : h ≠ 0) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hv : (h-a)/a = (h-a')/a') : a=a' := by
  field_simp at hv
  have h0 : h*(a-a') = 0 := by linear_combination -hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hh)

/-- Left normalized root is the midpoint plus or minus a slope coefficient times
one common line direction. Note that no quadratic characters occur in this statement. -/
lemma normalized_branch {a b X Y x L Z η : F} (ha : a≠0) (hb : b≠0) (hh : a+b≠0)
    (hη : η^2=1) (hL : L^2=η*(b/a)) (hZ : Z^2=η*discr (a+b) X Y/(a+b)^2)
    (hrel : x^2/a+(X-x)^2/b=Y) :
    x/a=X/(a+b)+L*Z ∨ x/a=X/(a+b)-L*Z := by
  have h := (fiber_eq_iff ha hb hh X Y x).mp hrel
  have eq₁ : x/a - X/(a+b) = ((a+b)*x-a*X) / (a*(a+b)) := by field_simp
  have eq : (x/a-X/(a+b))^2 = (L*Z)^2 := by
    rw [eq₁, div_pow, h, mul_pow, mul_pow, hL, hZ]; field_simp; linear_combination -(discr (a+b) X Y) * hη
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h <;> [left; right] <;> linear_combination h

/-- Distinct normalized roots for the same slope pair are opposite branches. -/
lemma normalized_reflect {a b X Y x x' : F} (ha : a≠0) (hb : b≠0) (hh : a+b≠0)
    (hx : x^2/a+(X-x)^2/b=Y) (hx' : x'^2/a+(X-x')^2/b=Y) (hne : x≠x') :
    x'/a = 2*(X/(a+b))-x/a := by
  have eq := (fiber_eq_iff ha hb hh X Y x').mp hx'
  rw [← (fiber_eq_iff ha hb hh X Y x).mp hx] at eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · exfalso; apply hne
    apply (mul_left_cancel₀ hh); linear_combination -h
  · field_simp; linear_combination h

/-- Right endpoint is the reflection-parameter counterpart of the left endpoint. -/
lemma companion {a b X x v : F} (ha : a≠0) (hb : b≠0) (hh : a+b≠0) (h : x/a=X/(a+b)+v) :
    (X-x)/b = X/(a+b)-(a/b)*v := by field_simp at h ⊢; linear_combination -h

/-- Coefficient of the left branch from square roots of the signed denominators. -/
lemma sq_ratio_of_signed_roots {a b A B u v : F} (ha : a≠0) (hA : A^2=1)
    (hu : u^2=A*a) (hv : v^2=B*b) : (v/u)^2 = (A*B)*(b/a) := by
  have hAn : A≠0 := by intro e; simp [e] at hA
  rw [div_pow, hv, hu]; field_simp; linear_combination -(b * B)*hA


section Character

variable [Fintype F] [DecidableEq F]

/-- A `Z` usable for an entire fixed discriminant/carry pattern, including all
soluble slope pairs in that pattern. -/
lemma exists_direction (hns : quadraticChar F (-1) = -1) {h D : F} (hh : h≠0) (hd : D≠0) :
    ∃ Z : F, Z≠0 ∧ Z^2=(quadraticChar F D : F)*D/h^2 := by
  have aux {v : F} (hχ : quadraticChar F v=1) (hv : v≠0) : ∃ r : F, r≠0 ∧ r^2=v := by
    obtain ⟨r,hr⟩ := (quadraticChar_one_iff_isSquare hv).mp hχ
    exact ⟨r, by rintro rfl; simp_all, by simpa [pow_two] using hr.symm⟩
  rcases quadraticChar_dichotomy hd with hc|hc
  · obtain ⟨r,hr,hr'⟩ := aux hc hd
    exact ⟨r/h, div_ne_zero hr hh, by simp [div_pow, hr',hc]⟩
  · have h' : quadraticChar F (-D)=1 := by
      rw [← neg_one_mul D, map_mul, hns, hc]; decide
    obtain ⟨r,hr,hr'⟩ := aux h' (neg_ne_zero.mpr hd)
    exact ⟨r/h, div_ne_zero hr hh, by simp [div_pow, hr',hc]⟩

/-- On a soluble nondegenerate pair, the product of the two slope signs is
precisely the character of the discriminant. -/
lemma active_sign {a b X Y x : F} (ha : a≠0) (hb : b≠0) (hh : a+b≠0)
    (hd : discr (a+b) X Y≠0) (hx : x^2/a+(X-x)^2/b=Y) :
    quadraticChar F a * quadraticChar F b = quadraticChar F (discr (a+b) X Y) := by
  have hs := (fiber_eq_iff ha hb hh X Y x).mp hx
  have hs' : IsSquare (a*b*discr (a+b) X Y) := ⟨_, by simpa [pow_two] using hs.symm⟩
  have hu := (quadraticChar_one_iff_isSquare (mul_ne_zero (mul_ne_zero ha hb) hd)).mpr hs'
  simp only [map_mul] at hu
  have hz := quadraticChar_sq_one hd
  calc
    _ = (quadraticChar F a * quadraticChar F b * quadraticChar F (discr (a+b) X Y)) * quadraticChar F (discr (a+b) X Y) := by rw [mul_assoc, ← sq, hz, mul_one]
    _ = _ := by rw [hu, one_mul]

/-- Parameterized branch statement for the signed roots chosen at construction time. -/
lemma branch_signed {a b X Y x u v Z : F} (ha : a≠0) (hb : b≠0) (hh : a+b≠0)
    (hd : discr (a+b) X Y≠0)
    (hu : u^2=(quadraticChar F a : F)*a) (hv : v^2=(quadraticChar F b : F)*b)
    (hZ : Z^2=(quadraticChar F (discr (a+b) X Y) : F)*discr (a+b) X Y/(a+b)^2)
    (hx : x^2/a+(X-x)^2/b=Y) :
    x/a=X/(a+b)+(v/u)*Z ∨ x/a=X/(a+b)-(v/u)*Z := by
  have hz : (quadraticChar F (discr (a+b) X Y) : F)^2=1 := by rw [← Int.cast_pow, quadraticChar_sq_one hd, Int.cast_one]
  have ha' : (quadraticChar F a : F)^2=1 := by rw [← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one]
  have h := sq_ratio_of_signed_roots ha ha' hu hv
  have hc : (quadraticChar F a : F)*(quadraticChar F b : F)=(quadraticChar F (discr (a+b) X Y) : F) := by
    rw [← Int.cast_mul, active_sign ha hb hh hd hx]
  rw [hc] at h
  exact normalized_branch ha hb hh hz h hZ hx

/-- Squared coefficients distinguish active tag pairs whose ordered left slopes
are distinct and whose slope sum is fixed. -/
lemma injective_sq_coeff {a b a' b' X Y x x' u v u' v' : F}
    (ha : a≠0) (hb : b≠0) (hh : a+b≠0) (ha' : a'≠0) (hb' : b'≠0) (he : a'+b'=a+b)
    (hd : discr (a+b) X Y≠0)
    (hu : u^2=(quadraticChar F a : F)*a) (hv : v^2=(quadraticChar F b : F)*b)
    (hu' : u'^2=(quadraticChar F a' : F)*a') (hv' : v'^2=(quadraticChar F b' : F)*b')
    (hx : x^2/a+(X-x)^2/b=Y) (hx' : x'^2/a'+(X-x')^2/b'=Y)
    (heq : (v/u)^2=(v'/u')^2) : a=a' := by
  have ha₀ : (quadraticChar F a : F)^2=1 := by rw [← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one]
  have ha₁ : (quadraticChar F a' : F)^2=1 := by rw [← Int.cast_pow, quadraticChar_sq_one ha', Int.cast_one]
  have hc₀ : (quadraticChar F a : F)*(quadraticChar F b : F)=(quadraticChar F (discr (a+b) X Y) : F) := by
    rw [← Int.cast_mul, active_sign ha hb hh hd hx]
  have hc₁ : (quadraticChar F a' : F)*(quadraticChar F b' : F)=(quadraticChar F (discr (a+b) X Y) : F) := by
    have ht := active_sign ha' hb' (he ▸ hh) (he ▸ hd) hx'
    rw [he] at ht; rw [← Int.cast_mul, ht]
  rw [sq_ratio_of_signed_roots ha ha₀ hu hv, sq_ratio_of_signed_roots ha' ha₁ hu' hv', hc₀,hc₁] at heq
  have hχ : (quadraticChar F (discr (a+b) X Y) : F)≠0 := by
    have : (quadraticChar F (discr (a+b) X Y) : F)^2=1 := by rw [← Int.cast_pow, quadraticChar_sq_one hd, Int.cast_one]
    intro e; rw [e] at this; simp at this
  have h := mul_left_cancel₀ hχ heq
  apply ratio_injective hh ha ha'; rw [add_sub_cancel_left, ← he, add_sub_cancel_left]; exact h

end Character
end E66Parabola
