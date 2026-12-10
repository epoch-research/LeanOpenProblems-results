import FormalConjecturesUtil
import Submission.Certificates

/-!
# A variable-characteristic hyperbola criterion for Erdős problem 213

Let `N` be a positive nonsquare rational and `t : Fin n → ℚ` an injective family of positive
parameters. If `(t i * t j)^2 + N` is a rational square for every **distinct** pair of indices,
the points `(t i, sqrt N / t i)` have rational pairwise distances and full general position:
no three are collinear and no four lie on a circle.

The circle obstruction is arithmetic: four distinct hyperbola points on a circle have parameter
product `N`; the two square-root equations for disjoint pairs then make `N` a rational square.
No diagonal root conditions are imposed. This is a sufficient criterion under explicit
hypotheses, not a claim that such tuples exist for unbounded cardinalities.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos213Hyperbola

open Erdos213Certificates

/-- The real hyperbola with parameter `h`. -/
noncomputable def curve (h t : ℝ) : ℝ² := !₂[t, h / t]

@[simp] lemma curve_zero (h t : ℝ) : curve h t 0 = t := rfl
@[simp] lemma curve_one (h t : ℝ) : curve h t 1 = h / t := rfl

/-- The three-point area determinant factors as a nonzero-height Vandermonde. -/
lemma areaDet_curve (h a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    areaDet (a, h / a) (b, h / b) (c, h / c) =
      h * (b - a) * (c - a) * (c - b) / (a * b * c) := by
  dsimp [areaDet]
  field_simp
  ring

/-- The four-point circle determinant; its only extra zero occurs at parameter product `h²`. -/
lemma circleDet_curve (h a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    circleDet (a, h / a) (b, h / b) (c, h / c) (d, h / d) =
      h * (a * b * c * d - h ^ 2) * (b - a) * (c - a) * (d - a) *
        (c - b) * (d - b) * (d - c) / (a * b * c * d) ^ 2 := by
  dsimp [circleDet, normSq]
  field_simp
  ring

/-- A nondegenerate hyperbola has no three distinct collinear points. -/
lemma not_collinear_curve {h a b c : ℝ} (hh : h ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({curve h a, curve h b, curve h c} : Set ℝ²) := by
  intro hcol
  have hz := areaDet_eq_zero_of_collinear hcol
  simp only [curve_zero, curve_one] at hz
  rw [areaDet_curve h a b c ha hb hc] at hz
  exact (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hh (sub_ne_zero.mpr hab.symm))
      (sub_ne_zero.mpr hac.symm)) (sub_ne_zero.mpr hbc.symm))
    (mul_ne_zero (mul_ne_zero ha hb) hc)) hz

/-- Four distinct nonzero-parameter points on one circle have parameter product `h²`. -/
lemma product_eq_sq_of_cospherical {h a b c d : ℝ} (hh : h ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcos : Cospherical ({curve h a, curve h b, curve h c, curve h d} : Set ℝ²)) :
    a * b * c * d = h ^ 2 := by
  have hz := circleDet_eq_zero_of_cospherical hcos
  simp only [curve_zero, curve_one] at hz
  rw [circleDet_curve h a b c d ha hb hc hd] at hz
  simpa only [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero,
    hh, ha, hb, hc, hd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
    false_or, or_false] using hz

/-- The rationally parametrized hyperbola of characteristic `N`. -/
noncomputable def point (N t : ℚ) : ℝ² := curve (Real.sqrt (N : ℝ)) (t : ℝ)

@[simp] lemma point_zero (N t : ℚ) : point N t 0 = (t : ℝ) := rfl
@[simp] lemma point_one (N t : ℚ) : point N t 1 = Real.sqrt (N : ℝ) / (t : ℝ) := rfl

/-- Reading the first coordinate proves injectivity, even without positivity hypotheses. -/
lemma point_injective (N : ℚ) : Function.Injective (point N) := by
  intro a b h
  have hx := congrArg (fun p : ℝ² => p 0) h
  simpa only [point_zero, Rat.cast_inj] using hx

/-- The squared-distance identity on a real hyperbola. -/
lemma dist_curve_sq (h a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    dist (curve h a) (curve h b) ^ 2 =
      (a - b) ^ 2 * ((a * b) ^ 2 + h ^ 2) / (a * b) ^ 2 := by
  rw [dist_sq]
  simp only [curve_zero, curve_one]
  field_simp
  ring

/-- A nonnegative rational pair root gives the exact rational Euclidean distance. -/
lemma dist_point_eq {N a b w : ℚ} (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hw : 0 ≤ w) (hsq : w ^ 2 = (a * b) ^ 2 + N) :
    dist (point N a) (point N b) = ((|a - b| * w / (a * b) : ℚ) : ℝ) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hw' : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hsq' : (w : ℝ) ^ 2 = ((a : ℝ) * (b : ℝ)) ^ 2 + (N : ℝ) := by
    exact_mod_cast hsq
  have hd := dist_curve_sq (Real.sqrt (N : ℝ)) (a : ℝ) (b : ℝ)
    (ne_of_gt ha') (ne_of_gt hb')
  rw [Real.sq_sqrt hN'.le, ← hsq'] at hd
  have hd' : dist (point N a) (point N b) ^ 2 =
      (|((a : ℝ) - (b : ℝ))| * (w : ℝ) / ((a : ℝ) * (b : ℝ))) ^ 2 := by
    simpa only [point, div_pow, mul_pow, sq_abs] using hd
  have hnonneg : (0 : ℝ) ≤ |((a : ℝ) - (b : ℝ))| * (w : ℝ) / ((a : ℝ) * (b : ℝ)) :=
    div_nonneg (mul_nonneg (abs_nonneg _) hw') (mul_pos ha' hb').le
  push_cast
  nlinarith [dist_nonneg (x := point N a) (y := point N b)]

/-- If `A * B = N`, the two pair roots force the explicit rational square
`N = (A * v / u)²`. Positivity of `N` ensures that the denominator `u` is nonzero. -/
lemma isSquare_of_pair_sq {N A B u v : ℚ} (hN : 0 < N)
    (hu : u ^ 2 = A ^ 2 + N) (hv : v ^ 2 = B ^ 2 + N) (hAB : A * B = N) :
    IsSquare N := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu
    nlinarith [sq_nonneg A]
  rw [isSquare_iff_exists_sq]
  refine ⟨A * v / u, ?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 2 hu0)).2
  rw [mul_pow, hu, hv, ← hAB]
  ring

/-- Three distinct positive rational parameters give noncollinear hyperbola points. -/
lemma not_collinear_point {N a b c : ℚ} (hN : 0 < N)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({point N a, point N b, point N c} : Set ℝ²) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact not_collinear_curve (ne_of_gt (Real.sqrt_pos.mpr hN'))
    (by exact_mod_cast ne_of_gt ha) (by exact_mod_cast ne_of_gt hb)
    (by exact_mod_cast ne_of_gt hc) (by exact_mod_cast hab)
    (by exact_mod_cast hac) (by exact_mod_cast hbc)

/-- At nonsquare characteristic, just the two disjoint pair-root equations already exclude a
circle through four distinct positive-parameter points. No diagonal equations are used. -/
lemma not_cospherical_point_of_pair_sq {N a b c d u v : ℚ}
    (hN : 0 < N) (hns : ¬ IsSquare N)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hu : u ^ 2 = (a * b) ^ 2 + N) (hv : v ^ 2 = (c * d) ^ 2 + N) :
    ¬ Cospherical ({point N a, point N b, point N c, point N d} : Set ℝ²) := by
  intro hcos
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hprod := product_eq_sq_of_cospherical (ne_of_gt (Real.sqrt_pos.mpr hN'))
    (by exact_mod_cast ne_of_gt ha) (by exact_mod_cast ne_of_gt hb)
    (by exact_mod_cast ne_of_gt hc) (by exact_mod_cast ne_of_gt hd)
    (by exact_mod_cast hab) (by exact_mod_cast hac) (by exact_mod_cast had)
    (by exact_mod_cast hbc) (by exact_mod_cast hbd) (by exact_mod_cast hcd) hcos
  rw [Real.sq_sqrt hN'.le] at hprod
  have hprod' : a * b * c * d = N := by exact_mod_cast hprod
  apply hns (isSquare_of_pair_sq hN hu hv ?_)
  simpa only [mul_assoc] using hprod'

/-- Arithmetic hypotheses for the nonsquare-characteristic construction. Both root conditions
are strictly off-diagonal: the values `w i i` are completely unrestricted. -/
structure Certificate {n : ℕ} (N : ℚ) (t : Fin n → ℚ) (w : Fin n → Fin n → ℚ) : Prop where
  characteristic_pos : 0 < N
  characteristic_nonsquare : ¬ IsSquare N
  parameter_pos : ∀ i, 0 < t i
  parameter_injective : Function.Injective t
  root_nonneg : ∀ i j, i ≠ j → 0 ≤ w i j
  root_sq : ∀ i j, i ≠ j → (w i j) ^ 2 = (t i * t j) ^ 2 + N

/-- The actual real points provided by the hyperbola construction. -/
def realization {n : ℕ} (N : ℚ) (t : Fin n → ℚ) : Set ℝ² :=
  Set.range (fun i => point N (t i))

/-- The realization is finite, including for `n = 0`. -/
lemma realization_finite {n : ℕ} (N : ℚ) (t : Fin n → ℚ) :
    (realization N t).Finite := Set.finite_range _

namespace Certificate

variable {n : ℕ} {N : ℚ} {t : Fin n → ℚ} {w : Fin n → Fin n → ℚ}
variable (h : Certificate N t w)

include h

/-- Distinct parameters yield distinct real points. -/
lemma real_injective : Function.Injective (fun i => point N (t i)) :=
  (point_injective N).comp h.parameter_injective

/-- The real realization has the prescribed cardinality. -/
lemma realization_ncard : (realization N t).ncard = n := by
  rw [realization, Set.ncard_range_of_injective h.real_injective]
  simp

/-- The realization contains no three distinct collinear points. -/
lemma realization_nontrilinear : NonTrilinear (realization N t) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
  exact not_collinear_point h.characteristic_pos
    (h.parameter_pos i) (h.parameter_pos j) (h.parameter_pos k)
    (fun e => hij (congrArg (point N) e)) (fun e => hik (congrArg (point N) e))
    (fun e => hjk (congrArg (point N) e))

/-- No four-element subset of the realization is cospherical. -/
lemma realization_no_four_cospherical :
    ∀ Q : Set ℝ², Q ⊆ realization N t ∧ Q.ncard = 4 → ¬ Cospherical Q := by
  rintro Q ⟨hQ, hc⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hc
  obtain ⟨i, rfl⟩ := hQ (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
  obtain ⟨j, rfl⟩ := hQ (by simp : b ∈ ({point N (t i), b, c, d} : Set ℝ²))
  obtain ⟨k, rfl⟩ := hQ (by simp : c ∈ ({point N (t i), point N (t j), c, d} : Set ℝ²))
  obtain ⟨l, rfl⟩ := hQ
    (by simp : d ∈ ({point N (t i), point N (t j), point N (t k), d} : Set ℝ²))
  apply not_cospherical_point_of_pair_sq h.characteristic_pos h.characteristic_nonsquare
    (h.parameter_pos i) (h.parameter_pos j) (h.parameter_pos k) (h.parameter_pos l)
    (fun e => hab (congrArg (point N) e)) (fun e => hac (congrArg (point N) e))
    (fun e => had (congrArg (point N) e)) (fun e => hbc (congrArg (point N) e))
    (fun e => hbd (congrArg (point N) e)) (fun e => hcd (congrArg (point N) e))
  · exact h.root_sq i j (fun e => hab (congrArg (fun r => point N (t r)) e))
  · exact h.root_sq k l (fun e => hcd (congrArg (fun r => point N (t r)) e))

/-- The off-diagonal distances are given by explicit nonnegative rational numbers. -/
lemma dist_eq (i j : Fin n) (hij : i ≠ j) :
    dist (point N (t i)) (point N (t j)) =
      ((|t i - t j| * w i j / (t i * t j) : ℚ) : ℝ) :=
  dist_point_eq h.characteristic_pos (h.parameter_pos i) (h.parameter_pos j)
    (h.root_nonneg i j hij) (h.root_sq i j hij)

/-- All indexed distances are rational; the diagonal is zero without using any root equation. -/
lemma dist_mem_rat (i j : Fin n) :
    dist (point N (t i)) (point N (t j)) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  by_cases hij : i = j
  · subst j
    exact ⟨0, by simp⟩
  · exact ⟨|t i - t j| * w i j / (t i * t j), (h.dist_eq i j hij).symm⟩

/-- All pairwise distances in the realization are rational. -/
lemma realization_rational_distances :
    (realization N t).Pairwise fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact h.dist_mem_rat i j

/-- The hyperbola realization itself satisfies all the required geometric conditions. -/
theorem realization_spec : (realization N t).Finite ∧ (realization N t).ncard = n ∧
    NonTrilinear (realization N t) ∧
    (∀ Q : Set ℝ², Q ⊆ realization N t ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    ((realization N t).Pairwise fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) :=
  ⟨realization_finite N t, h.realization_ncard, h.realization_nontrilinear,
    h.realization_no_four_cospherical, h.realization_rational_distances⟩

/-- A certificate gives a finite rational-distance configuration in full general position.
This statement is ready to compose with a separate rational-to-integer scaling theorem. -/
theorem exists_configuration : ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) :=
  ⟨realization N t, h.realization_spec⟩

end Certificate

/-- The sufficient criterion with all arithmetic hypotheses exposed. There are no requirements
on `w i i`, and no assertion that the hypotheses can be satisfied for unbounded `n`. -/
theorem exists_configuration_of_hypotheses {n : ℕ} {N : ℚ}
    {t : Fin n → ℚ} {w : Fin n → Fin n → ℚ}
    (hN : 0 < N) (hns : ¬ IsSquare N)
    (ht : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hsq : ∀ i j, i ≠ j → (w i j) ^ 2 = (t i * t j) ^ 2 + N) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) :=
  (Certificate.mk hN hns ht hinj hw hsq).exists_configuration

-- Transitive axiom checks for the geometric identities, arithmetic obstruction, and criterion.
#print axioms areaDet_curve
#print axioms circleDet_curve
#print axioms dist_point_eq
#print axioms isSquare_of_pair_sq
#print axioms not_collinear_point
#print axioms not_cospherical_point_of_pair_sq
#print axioms Certificate.realization_spec
#print axioms Certificate.exists_configuration
#print axioms exists_configuration_of_hypotheses

end Erdos213Hyperbola
