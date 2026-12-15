import Submission.Partial

/-!
# A generic Gram-matrix partial result

For rationally generated planar configurations whose three Gram coefficients
are not all rational multiples of a common real, every sphere centered at a
point of the configuration has at most four points. The underlying result is
valid in any real inner-product space and does not require the two generators
to be linearly independent over `ℝ`.

The noncommensurability hypothesis also makes the rational coordinate map
injective, even when the generators are dependent over `ℝ`. The main bound
is stronger: by choosing a point of maximal norm as base, there are no
antipodal nonzero displacement pairs, so every distance fiber has at most
two points. Thus `|P| ≤ 2 * distinctDistances P + 1`. A concrete
`n × n` planar family has Gram triple `(1, √2, 3)`, proving the assumption
is nonvacuous and genuinely weaker than rational linear independence.

These are conditional structural results for rational-affine-rank-at-most-two
configurations, not a proof of any unrestricted distinct-distances conjecture.
-/

open scoped EuclideanGeometry InnerProductSpace

namespace Erdos89GenericGram

/-- Three real numbers are rationally proportional if they lie in one
real multiple of a rational triple. The zero triple is included. -/
def GramCommensurate (A B C : ℝ) : Prop :=
  ∃ (t : ℝ) (a b c : ℚ),
    A = (a : ℝ) * t ∧ B = (b : ℝ) * t ∧ C = (c : ℝ) * t

/-- Cramer's rule for three rational coefficient rows with the same real
right-hand side. -/
lemma rational_triple_of_equal_system
    (a b c d e f g h i : ℚ) (A B C N : ℝ)
    (h1 : (a : ℝ) * A + (b : ℝ) * B + (c : ℝ) * C = N)
    (h2 : (d : ℝ) * A + (e : ℝ) * B + (f : ℝ) * C = N)
    (h3 : (g : ℝ) * A + (h : ℝ) * B + (i : ℝ) * C = N)
    (hdet : a * (e*i-f*h) + d*(c*h-b*i) + g*(b*f-c*e) ≠ 0) :
    GramCommensurate A B C := by
  let Δ : ℚ := a * (e*i-f*h) + d*(c*h-b*i) + g*(b*f-c*e)
  let α : ℚ := (e*i-f*h) + (c*h-b*i) + (b*f-c*e)
  let β : ℚ := (f*g-d*i) + (a*i-c*g) + (c*d-a*f)
  let γ : ℚ := (d*h-e*g) + (b*g-a*h) + (a*e-b*d)
  have hdR : (Δ : ℝ) ≠ 0 := by exact_mod_cast hdet
  have hA : (Δ : ℝ) * A = (α : ℝ) * N := by
    dsimp [Δ, α]
    push_cast
    linear_combination ((e : ℝ)*(i : ℝ)-(f : ℝ)*(h : ℝ))*h1 +
      ((c : ℝ)*(h : ℝ)-(b : ℝ)*(i : ℝ))*h2 +
      ((b : ℝ)*(f : ℝ)-(c : ℝ)*(e : ℝ))*h3
  have hB : (Δ : ℝ) * B = (β : ℝ) * N := by
    dsimp [Δ, β]
    push_cast
    linear_combination ((f : ℝ)*(g : ℝ)-(d : ℝ)*(i : ℝ))*h1 +
      ((a : ℝ)*(i : ℝ)-(c : ℝ)*(g : ℝ))*h2 +
      ((c : ℝ)*(d : ℝ)-(a : ℝ)*(f : ℝ))*h3
  have hC : (Δ : ℝ) * C = (γ : ℝ) * N := by
    dsimp [Δ, γ]
    push_cast
    linear_combination ((d : ℝ)*(h : ℝ)-(e : ℝ)*(g : ℝ))*h1 +
      ((b : ℝ)*(g : ℝ)-(a : ℝ)*(h : ℝ))*h2 +
      ((a : ℝ)*(e : ℝ)-(b : ℝ)*(d : ℝ))*h3
  refine ⟨N / (Δ : ℝ), α, β, γ, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc]
    apply (eq_div_iff hdR).mpr
    nlinarith only [hA]
  · rw [← mul_div_assoc]
    apply (eq_div_iff hdR).mpr
    nlinarith only [hB]
  · rw [← mul_div_assoc]
    apply (eq_div_iff hdR).mpr
    nlinarith only [hC]

/-- The determinant of two rational coordinate vectors. -/
def coordDet (p q : ℚ × ℚ) : ℚ := p.1 * q.2 - p.2 * q.1

/-- The quadratic form with the given three Gram coefficients. -/
def gramValue (A B C : ℝ) (p : ℚ × ℚ) : ℝ :=
  ((p.1^2 : ℚ) : ℝ) * A + ((2*p.1*p.2 : ℚ) : ℝ) * B +
    ((p.2^2 : ℚ) : ℝ) * C

/-- Three equal quadratic-form values at pairwise independent rational directions
force the coefficients to be rationally proportional. -/
lemma commensurate_of_three_equal_values (A B C : ℝ) (p q r : ℚ × ℚ)
    (hpq : gramValue A B C p = gramValue A B C q)
    (hpr : gramValue A B C p = gramValue A B C r)
    (hpqdet : coordDet p q ≠ 0) (hprdet : coordDet p r ≠ 0)
    (hqrdet : coordDet q r ≠ 0) : GramCommensurate A B C := by
  apply rational_triple_of_equal_system
    (p.1^2) (2*p.1*p.2) (p.2^2)
    (q.1^2) (2*q.1*q.2) (q.2^2)
    (r.1^2) (2*r.1*r.2) (r.2^2)
    A B C (gramValue A B C p)
  · rfl
  · exact hpq.symm
  · exact hpr.symm
  · have hf : p.1^2 * ((2*q.1*q.2)*r.2^2 - q.2^2*(2*r.1*r.2)) +
        q.1^2*(p.2^2*(2*r.1*r.2) - (2*p.1*p.2)*r.2^2) +
        r.1^2*((2*p.1*p.2)*q.2^2 - p.2^2*(2*q.1*q.2)) =
        2 * coordDet p q * coordDet p r * coordDet q r := by
      dsimp [coordDet]
      ring
    rw [hf]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpqdet) hprdet) hqrdet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The displacement with the indicated rational coordinates. -/
def coordVec (u v : E) (p : ℚ × ℚ) : E :=
  (p.1 : ℝ) • u + (p.2 : ℝ) • v

lemma norm_sq_coordVec (u v : E) (p : ℚ × ℚ) :
    ‖coordVec u v p‖^2 =
      gramValue ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ p := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [coordVec, gramValue, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u]
  push_cast
  ring

/-- Equal-norm vectors connected by a nontrivial scalar relation agree up to sign. -/
lemma eq_or_neg_of_scalar_relation (x y : E) (a b : ℝ) (ha : a ≠ 0)
    (hrel : a • x = b • y) (hn : ‖x‖ = ‖y‖) : x = y ∨ x = -y := by
  by_cases hy : y = 0
  · have hx : x = 0 := norm_eq_zero.mp (by simpa [hy] using hn)
    simp [hx, hy]
  · have haabs : |a| = |b| := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hy)
      have heq := congrArg norm hrel
      simpa only [norm_smul, Real.norm_eq_abs, hn] using heq
    rcases abs_eq_abs.mp haabs with hab | hab
    · left
      apply smul_right_injective E ha
      simpa [hab] using hrel
    · right
      have hb : b = -a := by linarith
      apply smul_right_injective E ha
      simpa only [hb, neg_smul, smul_neg] using hrel

/-- If two rational coordinate vectors have zero determinant and their
represented vectors have equal norm, then the represented vectors are equal
or antipodal. No real-linear independence of the generators is assumed. -/
lemma eq_or_neg_of_coordDet_zero (u v : E) (p q : ℚ × ℚ)
    (hd : coordDet p q = 0) (hn : ‖coordVec u v p‖ = ‖coordVec u v q‖) :
    coordVec u v q = coordVec u v p ∨ coordVec u v q = -coordVec u v p := by
  have hdet : (p.1 : ℝ) * (q.2 : ℝ) = (q.1 : ℝ) * (p.2 : ℝ) := by
    have h : p.1 * q.2 = q.1 * p.2 := by
      dsimp [coordDet] at hd
      nlinarith [hd]
    exact_mod_cast h
  by_cases hp : p.1 ≠ 0
  · have hpR : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp
    have hrel : (p.1 : ℝ) • coordVec u v q = (q.1 : ℝ) • coordVec u v p := by
      simp only [coordVec, smul_add, smul_smul]
      rw [mul_comm (p.1 : ℝ) (q.1 : ℝ), hdet]
    exact eq_or_neg_of_scalar_relation _ _ _ _ hpR hrel hn.symm
  · by_cases hp' : p.2 ≠ 0
    · have hpR : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp'
      have hrel : (p.2 : ℝ) • coordVec u v q = (q.2 : ℝ) • coordVec u v p := by
        simp only [coordVec, smul_add, smul_smul]
        have hdet' : (p.2 : ℝ) * (q.1 : ℝ) = (q.2 : ℝ) * (p.1 : ℝ) := by
          nlinarith only [hdet]
        rw [hdet', mul_comm (p.2 : ℝ) (q.2 : ℝ)]
      exact eq_or_neg_of_scalar_relation _ _ _ _ hpR hrel hn.symm
    · have hp0 : coordVec u v p = 0 := by
        simp [coordVec, not_ne_iff.mp hp, not_ne_iff.mp hp']
      have hq0 : coordVec u v q = 0 := norm_eq_zero.mp (by simpa [hp0] using hn.symm)
      simp [hp0, hq0]

lemma coordDet_ne_of_nonantipodal (u v : E) (p q : ℚ × ℚ)
    (hn : ‖coordVec u v p‖ = ‖coordVec u v q‖)
    (hne : coordVec u v q ≠ coordVec u v p)
    (hneg : coordVec u v q ≠ -coordVec u v p) : coordDet p q ≠ 0 := by
  intro hd
  rcases eq_or_neg_of_coordDet_zero u v p q hd hn with h | h
  · exact hne h
  · exact hneg h

/-- Three equal-length rational-coordinate displacements, pairwise distinct
and non-antipodal, force the three Gram coefficients to be rationally
proportional. The coordinate directions need not form a real basis. -/
theorem commensurate_of_three_nonantipodal (u v : E) (p q r : ℚ × ℚ)
    (hpq : ‖coordVec u v p‖ = ‖coordVec u v q‖)
    (hpr : ‖coordVec u v p‖ = ‖coordVec u v r‖)
    (hpq_ne : coordVec u v q ≠ coordVec u v p)
    (hpq_neg : coordVec u v q ≠ -coordVec u v p)
    (hpr_ne : coordVec u v r ≠ coordVec u v p)
    (hpr_neg : coordVec u v r ≠ -coordVec u v p)
    (hqr_ne : coordVec u v r ≠ coordVec u v q)
    (hqr_neg : coordVec u v r ≠ -coordVec u v q) :
    GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ := by
  have hd1 := coordDet_ne_of_nonantipodal u v p q hpq hpq_ne hpq_neg
  have hd2 := coordDet_ne_of_nonantipodal u v p r hpr hpr_ne hpr_neg
  have hd3 := coordDet_ne_of_nonantipodal u v q r (hpq.symm.trans hpr) hqr_ne hqr_neg
  apply commensurate_of_three_equal_values _ _ _ p q r _ _ hd1 hd2 hd3
  · rw [← norm_sq_coordVec, ← norm_sq_coordVec, hpq]
  · rw [← norm_sq_coordVec, ← norm_sq_coordVec, hpr]

/-- If the Gram triple is not rationally proportional, any third point on
one centered sphere is one of two fixed non-antipodal points or their negatives. -/
lemma third_on_sphere (u v : E)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ)
    (p q r : ℚ × ℚ)
    (hpq : ‖coordVec u v p‖ = ‖coordVec u v q‖)
    (hpr : ‖coordVec u v p‖ = ‖coordVec u v r‖)
    (hne : coordVec u v q ≠ coordVec u v p)
    (hneg : coordVec u v q ≠ -coordVec u v p) :
    coordVec u v r = coordVec u v p ∨ coordVec u v r = -coordVec u v p ∨
    coordVec u v r = coordVec u v q ∨ coordVec u v r = -coordVec u v q := by
  by_contra hc
  push Not at hc
  exact hg (commensurate_of_three_nonantipodal u v p q r hpq hpr hne hneg
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)

/-- Every centered sphere in a rationally generated two-dimensional affine
family has at most four points if the Gram coefficients are not all rationally
proportional. The ambient real inner product space may have any dimension. -/
theorem sphere_card_le_four (s : Finset E) (u v : E) (R : ℝ)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ)
    (hcoords : ∀ x ∈ s, ∃ p : ℚ × ℚ, x = coordVec u v p)
    (hsphere : ∀ x ∈ s, ‖x‖ = R) : s.card ≤ 4 := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨p, hp⟩ := hs
    by_cases hall : ∀ q ∈ s, q = p ∨ q = -p
    · have hsub : s ⊆ ({p, -p} : Finset E) := by
        intro q hq
        simpa using hall q hq
      have hcard := Finset.card_le_card hsub
      have hone := Finset.card_insert_le p ({-p} : Finset E)
      simp only [Finset.card_singleton] at hone
      omega
    · push Not at hall
      obtain ⟨q, hq, hne, hneg⟩ := hall
      obtain ⟨cp, hcp⟩ := hcoords p hp
      obtain ⟨cq, hcq⟩ := hcoords q hq
      have hpq : ‖coordVec u v cp‖ = ‖coordVec u v cq‖ := by
        rw [← hcp, ← hcq, hsphere p hp, hsphere q hq]
      have hneq : coordVec u v cq ≠ coordVec u v cp := by
        simpa only [← hcp, ← hcq] using hne
      have hnegq : coordVec u v cq ≠ -coordVec u v cp := by
        simpa only [← hcp, ← hcq] using hneg
      have hsub : s ⊆ ({p, -p, q, -q} : Finset E) := by
        intro x hx
        obtain ⟨cx, hcx⟩ := hcoords x hx
        have hpx : ‖coordVec u v cp‖ = ‖coordVec u v cx‖ := by
          rw [← hcp, ← hcx, hsphere p hp, hsphere x hx]
        have hclass := third_on_sphere u v hg cp cq cx hpq hpx hneq hnegq
        have hclass' : x = p ∨ x = -p ∨ x = q ∨ x = -q := by
          simpa only [← hcp, ← hcq, ← hcx] using hclass
        simpa using hclass'
      have hcard := Finset.card_le_card hsub
      have h1 := Finset.card_insert_le p ({-p, q, -q} : Finset E)
      have h2 := Finset.card_insert_le (-p) ({q, -q} : Finset E)
      have h3 := Finset.card_insert_le q ({-q} : Finset E)
      simp only [Finset.card_singleton] at h3
      omega
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [hempty]

/-- On a centered sphere with no antipodal pair, noncommensurability improves
the four-point bound to two. -/
theorem sphere_card_le_two_of_no_antipodes (s : Finset E) (u v : E) (R : ℝ)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ)
    (hcoords : ∀ x ∈ s, ∃ p : ℚ × ℚ, x = coordVec u v p)
    (hsphere : ∀ x ∈ s, ‖x‖ = R)
    (hnoanti : ∀ x ∈ s, ∀ y ∈ s, x ≠ -y) : s.card ≤ 2 := by
  classical
  by_contra hcard
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < s.card)
  obtain ⟨cp, hcp⟩ := hcoords p hp
  obtain ⟨cq, hcq⟩ := hcoords q hq
  obtain ⟨cr, hcr⟩ := hcoords r hr
  have hpqn : ‖coordVec u v cp‖ = ‖coordVec u v cq‖ := by
    rw [← hcp, ← hcq, hsphere p hp, hsphere q hq]
  have hprn : ‖coordVec u v cp‖ = ‖coordVec u v cr‖ := by
    rw [← hcp, ← hcr, hsphere p hp, hsphere r hr]
  have hqp : coordVec u v cq ≠ coordVec u v cp := by
    simpa only [← hcp, ← hcq] using hpq.symm
  have hqnegp : coordVec u v cq ≠ -coordVec u v cp := by
    simpa only [← hcp, ← hcq] using hnoanti q hq p hp
  have hclass := third_on_sphere u v hg cp cq cr hpqn hprn hqp hqnegp
  have hclass' : r = p ∨ r = -p ∨ r = q ∨ r = -q := by
    simpa only [← hcp, ← hcq, ← hcr] using hclass
  rcases hclass' with h | h | h | h
  · exact hpr h.symm
  · exact hnoanti r hr p hp h
  · exact hqr h.symm
  · exact hnoanti r hr q hq h

lemma coordVec_sub (u v : E) (p q : ℚ × ℚ) :
    coordVec u v (p - q) = coordVec u v p - coordVec u v q := by
  simp only [coordVec, Prod.fst_sub, Prod.snd_sub, Rat.cast_sub, sub_smul]
  abel

/-- Any nonzero rational kernel direction forces a commensurate Gram triple. -/
theorem commensurate_of_nonzero_coord_kernel (u v : E) (p : ℚ × ℚ)
    (hp : p ≠ 0) (hz : coordVec u v p = 0) :
    GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ := by
  have hzero : (p.1 : ℝ) • u + (p.2 : ℝ) • v = 0 := hz
  by_cases hb : p.2 = 0
  · have ha : p.1 ≠ 0 := by
      intro ha
      apply hp
      apply Prod.ext <;> simp [ha, hb]
    have haR : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hu : u = 0 := by
      have hsmul : (p.1 : ℝ) • u = 0 := by simpa [hb] using hzero
      exact (smul_eq_zero.mp hsmul).resolve_left haR
    subst u
    refine ⟨⟪v, v⟫_ℝ, 0, 0, 1, ?_, ?_, ?_⟩ <;> simp
  · have hbR : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    let r : ℚ := -p.1 / p.2
    have hrel : (p.2 : ℝ) • v = -((p.1 : ℝ) • u) := by
      calc
        (p.2 : ℝ) • v = -((p.1 : ℝ) • u) +
            ((p.1 : ℝ) • u + (p.2 : ℝ) • v) := by abel
        _ = -((p.1 : ℝ) • u) := by rw [hzero, add_zero]
    have hv : v = (r : ℝ) • u := by
      apply smul_right_injective E hbR
      change (p.2 : ℝ) • v = (p.2 : ℝ) • ((r : ℝ) • u)
      rw [hrel, smul_smul, ← neg_smul]
      congr 1
      dsimp [r]
      push_cast
      field_simp
    refine ⟨⟪u, u⟫_ℝ, 1, r, r^2, ?_, ?_, ?_⟩
    · simp
    · rw [hv, real_inner_smul_right]
    · rw [hv, real_inner_smul_left, real_inner_smul_right]
      push_cast
      ring

/-- Under noncommensurability, distinct rational coordinates represent
distinct vectors even if the generators are real-linearly dependent. -/
theorem coordVec_injective (u v : E)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ) :
    Function.Injective (coordVec u v) := by
  intro p q hpq
  by_contra hne
  have hzero : coordVec u v (p - q) = 0 := by
    rw [coordVec_sub, hpq, sub_self]
  exact hg (commensurate_of_nonzero_coord_kernel u v (p - q) (sub_ne_zero.mpr hne) hzero)

lemma coordVec_neg (u v : E) (p : ℚ × ℚ) :
    coordVec u v (-p) = -coordVec u v p := by
  simp [coordVec, neg_smul]
  abel

/-- The same three-point forcing result stated directly for rational coordinate
vectors, without a real-basis assumption. -/
theorem commensurate_of_three_nonantipodal_coordinates (u v : E) (p q r : ℚ × ℚ)
    (hpq : ‖coordVec u v p‖ = ‖coordVec u v q‖)
    (hpr : ‖coordVec u v p‖ = ‖coordVec u v r‖)
    (hpq_ne : q ≠ p) (hpq_neg : q ≠ -p)
    (hpr_ne : r ≠ p) (hpr_neg : r ≠ -p)
    (hqr_ne : r ≠ q) (hqr_neg : r ≠ -q) :
    GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ := by
  by_contra hg
  have hi := coordVec_injective u v hg
  apply hg
  apply commensurate_of_three_nonantipodal u v p q r hpq hpr
  · exact fun h => hpq_ne (hi h)
  · intro h
    apply hpq_neg
    apply hi
    simpa only [coordVec_neg] using h
  · exact fun h => hpr_ne (hi h)
  · intro h
    apply hpr_neg
    apply hi
    simpa only [coordVec_neg] using h
  · exact fun h => hqr_ne (hi h)
  · intro h
    apply hqr_neg
    apply hi
    simpa only [coordVec_neg] using h

/-- Every norm fiber contains at most four rational coefficient vectors. -/
theorem coordinate_norm_fiber_card_le_four (t : Finset (ℚ × ℚ)) (u v : E) (R : ℝ)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ) :
    (t.filter fun p => ‖coordVec u v p‖ = R).card ≤ 4 := by
  classical
  let fiber := t.filter fun p => ‖coordVec u v p‖ = R
  let s := fiber.image (coordVec u v)
  have hcard : s.card = fiber.card :=
    Finset.card_image_of_injective fiber (coordVec_injective u v hg)
  have hcoords : ∀ x ∈ s, ∃ p : ℚ × ℚ, x = coordVec u v p := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p, rfl⟩
  have hsphere : ∀ x ∈ s, ‖x‖ = R := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hp).2
  have h := sphere_card_le_four s u v R hg hcoords hsphere
  simpa only [hcard] using h

/-- The finite configuration is contained in the rational affine span of
an origin and two direction vectors. The directions may be real-dependent. -/
def InRationalAffineSpanTwo (s : Finset E) (o u v : E) : Prop :=
  ∀ x ∈ s, ∃ p : ℚ × ℚ, x = o + coordVec u v p

/-- Two points no farther from the origin than a midpoint must coincide with
the midpoint. This supplies an antipode-free basepoint in any finite set. -/
lemma eq_of_maximal_norm_and_opposite (a x y : E)
    (hx : ‖x‖ ≤ ‖a‖) (hy : ‖y‖ ≤ ‖a‖)
    (hopp : x - a = -(y - a)) : x = a := by
  have hmid : x + y = (2 : ℝ) • a := by
    calc
      x + y = (x - a) + (y - a) + (a + a) := by abel
      _ = a + a := by rw [hopp]; abel
      _ = (2 : ℝ) • a := (two_smul ℝ a).symm
  have hsum : ‖x + y‖^2 = 4 * ‖a‖^2 := by
    rw [hmid, norm_smul]
    norm_num
    ring
  have hx2 : ‖x‖^2 ≤ ‖a‖^2 := (sq_le_sq₀ (norm_nonneg x) (norm_nonneg a)).mpr hx
  have hy2 : ‖y‖^2 ≤ ‖a‖^2 := (sq_le_sq₀ (norm_nonneg y) (norm_nonneg a)).mpr hy
  have hpar := parallelogram_law_with_norm ℝ x y
  rw [hsum] at hpar
  have hsq0 : ‖x - y‖^2 = 0 := by nlinarith only [hpar, hx2, hy2, sq_nonneg ‖x-y‖]
  have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hdouble : (2 : ℝ) • x = (2 : ℝ) • a := by
    calc
      (2 : ℝ) • x = x + y := by rw [two_smul, hxy]
      _ = (2 : ℝ) • a := hmid
  exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) hdouble

/-- Differences of points in the affine span have rational coordinates in
the two fixed directions, even when representations are not unique. -/
lemma difference_coordVec (s : Finset E) (o u v : E)
    (hcoords : InRationalAffineSpanTwo s o u v) {x a : E}
    (hx : x ∈ s) (ha : a ∈ s) :
    ∃ p : ℚ × ℚ, x - a = coordVec u v p := by
  obtain ⟨cx, hcx⟩ := hcoords x hx
  obtain ⟨ca, hca⟩ := hcoords a ha
  refine ⟨cx - ca, ?_⟩
  calc
    x - a = (o + coordVec u v cx) - (o + coordVec u v ca) := by rw [hcx, hca]
    _ = coordVec u v cx - coordVec u v ca := by abel
    _ = coordVec u v (cx - ca) := (coordVec_sub u v cx ca).symm

/-- From any point of the configuration, each distance fiber contains at most
four points. In particular, the center need not be a supporting point. -/
theorem distance_fiber_card_le_four (s : Finset E) (o u v a : E)
    (hcoords : InRationalAffineSpanTwo s o u v)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ)
    (ha : a ∈ s) (d : ℝ) :
    (s.filter fun x => dist x a = d).card ≤ 4 := by
  classical
  let fiber := s.filter fun x => dist x a = d
  let diffs := fiber.image fun x => x - a
  have hdiffcard : diffs.card = fiber.card := by
    exact Finset.card_image_of_injective fiber sub_left_injective
  have hdiffcoords : ∀ y ∈ diffs, ∃ p : ℚ × ℚ, y = coordVec u v p := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact difference_coordVec s o u v hcoords (Finset.mem_filter.mp hx).1 ha
  have hdiffnorm : ∀ y ∈ diffs, ‖y‖ = d := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa only [dist_eq_norm] using (Finset.mem_filter.mp hx).2
  have h := sphere_card_le_four diffs u v d hg hdiffcoords hdiffnorm
  simpa only [hdiffcard] using h

/-- The distance fibers based at a point of maximal norm have at most two
non-base points: maximality rules out antipodal displacement pairs. -/
theorem distance_fiber_card_le_two_at_max [DecidableEq E] (s : Finset E) (o u v a : E)
    (hcoords : InRationalAffineSpanTwo s o u v)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ)
    (ha : a ∈ s) (hmax : ∀ x ∈ s, ‖x‖ ≤ ‖a‖) (d : ℝ) :
    ((s.erase a).filter fun x => dist x a = d).card ≤ 2 := by
  classical
  let fiber := (s.erase a).filter fun x => dist x a = d
  let diffs := fiber.image fun x => x - a
  have hdiffcard : diffs.card = fiber.card := by
    exact Finset.card_image_of_injective fiber sub_left_injective
  have hdiffcoords : ∀ y ∈ diffs, ∃ p : ℚ × ℚ, y = coordVec u v p := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxs : x ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
    exact difference_coordVec s o u v hcoords hxs ha
  have hdiffnorm : ∀ y ∈ diffs, ‖y‖ = d := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa only [dist_eq_norm] using (Finset.mem_filter.mp hx).2
  have hdiffanti : ∀ x ∈ diffs, ∀ y ∈ diffs, x ≠ -y := by
    intro z hz w hw hopp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxt : x ∈ s.erase a := (Finset.mem_filter.mp hx).1
    have hyt : y ∈ s.erase a := (Finset.mem_filter.mp hy).1
    have hxs : x ∈ s := (Finset.mem_erase.mp hxt).2
    have hys : y ∈ s := (Finset.mem_erase.mp hyt).2
    have hxa : x ≠ a := (Finset.mem_erase.mp hxt).1
    exact hxa (eq_of_maximal_norm_and_opposite a x y (hmax x hxs) (hmax y hys) hopp)
  have h := sphere_card_le_two_of_no_antipodes diffs u v d hg
    hdiffcoords hdiffnorm hdiffanti
  simpa only [hdiffcard] using h

/-- Generic finite counting: a bound on all distance fibers from a point in
`s` bounds the size of the whole configuration. -/
lemma card_le_of_distance_fibers {X : Type*} [MetricSpace X] [DecidableEq X]
    (s : Finset X) (a : X) (ha : a ∈ s) (k : ℕ)
    (hfib : ∀ d ∈ distanceSet s,
      ((s.erase a).filter fun x => dist x a = d).card ≤ k) :
    s.card ≤ k * distinctDistances s + 1 := by
  classical
  let t := s.erase a
  have htcard : t.card + 1 = s.card := Finset.card_erase_add_one ha
  have hmap : ∀ x ∈ t, dist x a ∈ distanceSet s := by
    intro x hx
    obtain ⟨hxa, hxs⟩ := Finset.mem_erase.mp hx
    exact (Erdos89Partial.distanceSet_mem_iff s (dist x a)).mpr
      ⟨x, hxs, a, ha, hxa, rfl⟩
  have hc := Finset.card_le_mul_card_image_of_maps_to hmap k hfib
  change t.card ≤ k * distinctDistances s at hc
  omega

/-- For a rational-affine-rank-at-most-two configuration with a
noncommensurate Gram triple, the number of points is at most four times the
number of distinct distances, plus one. This is a conditional structural
result, not a statement about arbitrary finite configurations. -/
theorem linear_lower_bound_four (s : Finset E) (o u v : E)
    (hcoords : InRationalAffineSpanTwo s o u v)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ) :
    s.card ≤ 4 * distinctDistances s + 1 := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨a, ha⟩ := hne
    apply card_le_of_distance_fibers s a ha 4
    intro d _
    have hsub : ((s.erase a).filter fun x => dist x a = d) ⊆
        (s.filter fun x => dist x a = d) := by
      intro x hx
      obtain ⟨hxt, hdist⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hxt).2, hdist⟩
    exact (Finset.card_le_card hsub).trans
      (distance_fiber_card_le_four s o u v a hcoords hg ha d)
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- Choosing a farthest point as base eliminates antipodal displacement pairs.
Consequently, the noncommensurate Gram hypothesis already implies the stronger
linear bound `|s| ≤ 2 D(s) + 1`. There is no real-linear independence or
finite-dimensionality assumption on the ambient space. -/
theorem linear_lower_bound_two (s : Finset E) (o u v : E)
    (hcoords : InRationalAffineSpanTwo s o u v)
    (hg : ¬ GramCommensurate ⟪u, u⟫_ℝ ⟪u, v⟫_ℝ ⟪v, v⟫_ℝ) :
    s.card ≤ 2 * distinctDistances s + 1 := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun x : E => ‖x‖) hne
    apply card_le_of_distance_fibers s a ha 2
    intro d _
    exact distance_fiber_card_le_two_at_max s o u v a hcoords hg ha hmax d
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- The requested planar specialization, in explicit rational coordinates. -/
theorem plane_noncommensurate_gram_bound (P : Finset ℝ²) (o u v : ℝ²)
    (hcoords : ∀ p ∈ P, ∃ a b : ℚ,
      p = o + (a : ℝ) • u + (b : ℝ) • v)
    (hg : ¬ ∃ (t : ℝ) (a b c : ℚ),
      ⟪u, u⟫_ℝ = (a : ℝ) * t ∧ ⟪u, v⟫_ℝ = (b : ℝ) * t ∧
      ⟪v, v⟫_ℝ = (c : ℝ) * t) :
    P.card ≤ 2 * distinctDistances P + 1 := by
  apply linear_lower_bound_two P o u v
  · intro p hp
    obtain ⟨a, b, h⟩ := hcoords p hp
    exact ⟨(a, b), by simpa [coordVec, add_assoc] using h⟩
  · exact hg

/-- In a rational-affine rank-two configuration with fewer than half as many
positive distances as non-base points, the Gram coefficients must be rationally
commensurate. This is a necessary condition, not an unrestricted distance bound. -/
theorem plane_gram_commensurate_of_few_distances (P : Finset ℝ²) (o u v : ℝ²)
    (hcoords : ∀ p ∈ P, ∃ a b : ℚ,
      p = o + (a : ℝ) • u + (b : ℝ) • v)
    (hcard : 2 * distinctDistances P + 1 < P.card) :
    ∃ (t : ℝ) (a b c : ℚ),
      ⟪u, u⟫_ℝ = (a : ℝ) * t ∧ ⟪u, v⟫_ℝ = (b : ℝ) * t ∧
      ⟪v, v⟫_ℝ = (c : ℝ) * t := by
  classical
  by_contra hg
  have hbound := plane_noncommensurate_gram_bound P o u v hcoords hg
  omega

/-- If the first Gram entry is one and the second is irrational, the triple is
not rationally proportional. -/
lemma one_irrational_not_commensurate (B C : ℝ) (hB : Irrational B) :
    ¬ GramCommensurate 1 B C := by
  rintro ⟨t, a, b, c, ha, hb, hc⟩
  have haR : (a : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha
    norm_num at ha
  have hrat : B = ((b / a : ℚ) : ℝ) := by
    rw [Rat.cast_div]
    apply (eq_div_iff haR).mpr
    calc
      B * (a : ℝ) = ((b : ℝ) * t) * (a : ℝ) := by rw [hb]
      _ = (b : ℝ) * ((a : ℝ) * t) := by ring
      _ = (b : ℝ) := by rw [← ha]; ring
  exact hB.ne_rat (b / a) hrat

/-- A concrete nonorthogonal basis for which the Gram triple is
`(1, √2, 3)`. -/
noncomputable def exampleU : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
noncomputable def exampleV : ℝ² :=
  (Real.sqrt 2) • exampleU + EuclideanSpace.single 1 (1 : ℝ)

lemma example_gram :
    ⟪exampleU, exampleU⟫_ℝ = 1 ∧
    ⟪exampleU, exampleV⟫_ℝ = Real.sqrt 2 ∧
    ⟪exampleV, exampleV⟫_ℝ = 3 := by
  simp only [exampleU, exampleV, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    PiLp.smul_apply, PiLp.single_apply]
  norm_num

/-- The hypothesis is nonvacuous even for a real-linearly independent planar
pair; moreover its first and third Gram coefficients are rationally dependent. -/
theorem example_noncommensurate_and_rational_relation :
    ¬ GramCommensurate ⟪exampleU, exampleU⟫_ℝ ⟪exampleU, exampleV⟫_ℝ
      ⟪exampleV, exampleV⟫_ℝ ∧
    ⟪exampleV, exampleV⟫_ℝ = 3 * ⟪exampleU, exampleU⟫_ℝ := by
  rw [example_gram.1, example_gram.2.1, example_gram.2.2]
  exact ⟨one_irrational_not_commensurate _ _ irrational_sqrt_two, by norm_num⟩

/-- The example generators span the actual real plane. -/
lemma example_real_independent : LinearIndependent ℝ ![exampleU, exampleV] := by
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    have hy := congrArg (fun z : ℝ² => z 1) h
    simp [exampleU, exampleV] at hy
  · intro r h
    have hy := congrArg (fun z : ℝ² => z 1) h
    have hx := congrArg (fun z : ℝ² => z 0) h
    simp [exampleU, exampleV] at hy hx
    simp [hy] at hx

/-- The example Gram coefficients are linearly dependent over `ℚ`. Thus our
hypothesis is genuinely weaker than rational linear independence. -/
lemma example_gram_not_Q_independent :
    ¬ LinearIndependent ℚ ![⟪exampleU, exampleU⟫_ℝ, ⟪exampleU, exampleV⟫_ℝ,
      ⟪exampleV, exampleV⟫_ℝ] := by
  rw [example_gram.1, example_gram.2.1, example_gram.2.2]
  apply Fintype.not_linearIndependent_iff.mpr
  refine ⟨![3, 0, -1], ?_, ⟨0, by norm_num⟩⟩
  simp [Fin.sum_univ_three, Rat.smul_def]

/-- A family of arbitrarily large finite planar examples satisfying the
noncommensurability hypothesis. -/
noncomputable def exampleGrid (n : ℕ) : Finset ℝ² :=
  ((Finset.range n) ×ˢ (Finset.range n)).image
    (fun p : ℕ × ℕ => (p.1 : ℝ) • exampleU + (p.2 : ℝ) • exampleV)

lemma example_grid_map_injective : Function.Injective
    (fun p : ℕ × ℕ => (p.1 : ℝ) • exampleU + (p.2 : ℝ) • exampleV) := by
  intro p q h
  have hy := congrArg (fun z : ℝ² => z 1) h
  have hx := congrArg (fun z : ℝ² => z 0) h
  simp [exampleU, exampleV] at hy hx
  apply Prod.ext
  · rw [hy] at hx
    have hx' : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
    exact_mod_cast hx'
  · exact_mod_cast hy

lemma exampleGrid_card (n : ℕ) : (exampleGrid n).card = n^2 := by
  unfold exampleGrid
  rw [Finset.card_image_of_injective _ example_grid_map_injective, Finset.card_product]
  simp [pow_two]

/-- An explicit `n × n` generic Gram grid has at least `(n² - 1)/2` distinct
distances (expressed without subtraction or division). -/
theorem example_grid_linear_lower_bound (n : ℕ) :
    n^2 ≤ 2 * distinctDistances (exampleGrid n) + 1 := by
  have hc : InRationalAffineSpanTwo (exampleGrid n) 0 exampleU exampleV := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨((p.1 : ℚ), (p.2 : ℚ)), ?_⟩
    simp [coordVec]
  have hg := example_noncommensurate_and_rational_relation.1
  have h := linear_lower_bound_two (exampleGrid n) 0 exampleU exampleV hc hg
  simpa only [exampleGrid_card] using h

/-- A second example shows that the generators need not be independent over
`ℝ`: both directions may lie on one real line. -/
noncomputable def collinearExampleV : ℝ² := Real.sqrt 2 • exampleU

lemma collinear_example_gram :
    ⟪exampleU, exampleU⟫_ℝ = 1 ∧
    ⟪exampleU, collinearExampleV⟫_ℝ = Real.sqrt 2 ∧
    ⟪collinearExampleV, collinearExampleV⟫_ℝ = 2 := by
  simp only [collinearExampleV, real_inner_smul_left, real_inner_smul_right,
    example_gram.1, mul_one]
  norm_num

theorem collinear_example_noncommensurate :
    ¬ GramCommensurate ⟪exampleU, exampleU⟫_ℝ ⟪exampleU, collinearExampleV⟫_ℝ
      ⟪collinearExampleV, collinearExampleV⟫_ℝ ∧
    ∃ r : ℝ, collinearExampleV = r • exampleU := by
  rw [collinear_example_gram.1, collinear_example_gram.2.1, collinear_example_gram.2.2]
  exact ⟨one_irrational_not_commensurate _ _ irrational_sqrt_two, ⟨Real.sqrt 2, rfl⟩⟩

end Erdos89GenericGram
