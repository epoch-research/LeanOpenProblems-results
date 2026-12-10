import Submission.Research.ChartFinite
import Submission.Research.RectangleCount
import Submission.Research.FamilyEndgame

/-!
# A finite two-pattern extremal profile without a leading power asymptotic

For balanced incidence graphs forbidding both a rectangle and the oriented
anti-Fano configuration, the normalized extremal number is asymptotic to one
on the dyadic square orders. On the intermediate orders `(3 * 2^j)^2`, the
loss is bounded away from zero. This is not the ordinary extremal number
with a *single* forbidden graph.
-/

open Finset Filter Asymptotics
namespace Erdos713.FanoChart
open MetricRounding PartialLatin RigidityNums

variable {P L : Type*} {q : ℕ} [Fintype P] [Fintype L]

/-- Simultaneously complete all chart arrays so the *sum* of their errors is
bounded, counting the row-law violations nine times and missing cells `3q` times. -/
theorem total_error_le (G : Geometry P L q) (hP : Fintype.card P = q^2) {B : ℕ}
    (hp : (Trim.missingPairs G.I).card ≤ B) (hl : (Trim.missingPairs (Trim.transpose G.I)).card ≤ B)
    (hn : ¬ Nonempty (AntiWitness.Occurrence G.I)) :
    ∃ T : Chart G → LatinRows (Fin q),
      ∑ C : Chart G, (9*relativeRowError (T C) + 3*q*tableError (T C)) ≤
        200 * B * q^4 + 200 * Fintype.card (Chart G) * q^2 := by
  classical
  choose T _h hW hD using fun C : Chart G ↦ exists_completion C.lab C.two_lab_inj
  refine ⟨T,?_⟩
  let c := Fintype.card (Chart G)
  let miss (C : Chart G) := q^2-Fintype.card C.Cell
  let rect (C : Chart G) := Fintype.card (Rectangle C.lab)
  have hmiss : (∑ C, miss C) ≤ c*q + 3*B*q^3 :=
    (sum_holes G hP).trans (by gcongr)
  have hrect : ∑ C, rect C ≤ 3*B*q^4 := sum_card_rectangle_le G hP hp hl hn
  calc
    _ ≤ ∑ C : Chart G, (39*q*miss C + 9*rect C) := sum_le_sum fun C _ ↦ by
      have hi := Nat.mul_le_mul_left (3*q) (hW C)
      change _ ≤ 3*q*miss C at hi
      have hd := hD C
      change _ ≤ 4*q*miss C + rect C at hd
      nlinarith only [hi,hd]
    _ = 39*q*(∑ C, miss C) + 9*(∑ C, rect C) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by
      change _ ≤ 200*B*q^4+200*c*q^2
      nlinarith only [Nat.mul_le_mul_left (39*q) hmiss, hrect, Nat.zero_le (B*q^4), Nat.zero_le (c*q^2)]

/-- Quantitative near-power-of-two order for high-density balanced systems with
`q²` points and `q²` lines and *both* obstructions absent. -/
theorem close_to_power (G : Geometry P L q) (hP : Fintype.card P = q^2) (hL : Fintype.card L = q^2)
    (hq : 2^60 ≤ q) (he : (1 - 1 / (2 : ℝ)^50) * (q : ℝ)^3 ≤ Trim.incidences G.I)
    (hn : ¬ Nonempty (AntiWitness.Occurrence G.I)) :
    ∃ j : ℕ, q ≤ 2^j+3*(q/64) ∧ 2^j*(q-6*(q/64)) ≤ q^2 := by
  classical
  have h0 := Trim.incidences_le_of_degree_le hP G.degree_le
  obtain ⟨hp,hl⟩ := Trim.missingPairs_bounds (I := G.I) (by exact fun _ _ _ _ ↦ G.linear') hP hL h0
  obtain ⟨T,hT⟩ := total_error_le G hP hp hl hn
  have he' := scaled_deficit_of_density he
  have hc := card_chart_large G hL (show 64 ≤ q by omega) (by omega)
  have hu := RigidityNums.exists_good_chart (univ : Finset (Chart G)) (fun C ↦ relativeRowError (T C))
    (fun C ↦ tableError (T C)) hq he (by simpa using hc) le_rfl (by simpa using hT) le_rfl
  obtain ⟨C,-,hC⟩ := hu
  obtain ⟨hm,hd⟩ := scale_bounds (show 0 < q by omega)
  simpa only [Fintype.card_fin] using latin_relative_two_order (T C) (by simpa using hm)
    (by simpa using hd) (by simpa only [Fintype.card_fin,relativeRowError,chartBudget,pow_two] using hC)

end Erdos713.FanoChart

namespace Erdos713.FamilyProfile

open FanoChart RigidityNums

/-- Leading-constant gap at the middle of each multiplicative interval of dyadic orders. -/
theorem gap_thirds (k : ℕ) : let q := 3 * 2^(k+200)
    (z (q^2) : ℝ) < (1 - 1 / (2 : ℝ)^200) * (q : ℝ)^3 := by
  let q := 3 * 2^(k+200)
  obtain ⟨hq,-,-,hn⟩ := family_parameters (q:=q) (k:=k) (K:=200) rfl
  apply z_square_lt_of_capped hq
  intro J hJ hF hp hl
  by_contra! he
  let G := Geometry.ofCapped J hJ hp hl
  apply hn
  apply close_to_power G (Fintype.card_fin _) (Fintype.card_fin _) (by omega) he
  exact fun ⟨w⟩ ↦ hF (positive_of_occurrence w)

/-- The balanced Zarankiewicz profile for the pair of forbidden orientation-specific
configurations has no asymptotic equivalent of the form `c·nᵃ` with `c > 0`. -/
theorem z_not_equiv_power : ¬ ∃ a c : ℝ, 0 < c ∧
    (fun n : ℕ ↦ (z n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ)^a) :=
  not_exists_power_of_lacunary_upper gap_thirds

end Erdos713.FamilyProfile
