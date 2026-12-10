import Submission.Duality

/-!
# A fixed nine-center unit-circle arrangement

This finite configuration does not settle the asymptotic conjecture.
-/

set_option maxHeartbeats 2000000

namespace UnitCircleExample

open UnitCircleBounds

noncomputable def point (a b c d : ℝ) : E2 :=
  WithLp.toLp 2 ![(a * Real.sqrt 3 + b) / 30, (c * Real.sqrt 3 + d) / 30]

noncomputable def center : Fin 9 → E2 :=
  ![point (-3) 15 1 (-15), point 9 (-9) 7 3, point (-6) (-6) (-8) 12,
    point 9 24 (-8) 27, point (-18) 0 16 0, point 9 (-24) (-8) (-27),
    point (-3) (-15) 1 15, point 9 9 7 (-3), point (-6) 6 (-8) (-12)]

noncomputable def witness : Fin 18 → E2 :=
  ![point (-3) 15 1 15, point (-3) 0 16 (-15), point 9 6 (-8) (-27),
    point 9 9 7 27, point (-6) (-9) 7 (-12), point 9 (-24) (-8) 3,
    point (-6) 24 (-8) 12, point (-18) (-15) 1 0, point 9 (-6) (-8) (-3),
    point 9 24 (-8) (-3), point (-18) 15 1 0, point (-3) (-15) 1 (-15),
    point 9 6 (-8) 3, point (-3) 0 16 15, point 9 (-9) 7 (-27),
    point 9 (-6) (-8) 27, point (-6) 9 7 12, point (-6) (-24) (-8) (-12)]

lemma sqrt_three_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧
    Real.sqrt 3 < (174 : ℝ) / 100 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith

lemma point_distance (a b c d e f g h : ℝ)
    (h₀ : 3 * (a-e)^2 + (b-f)^2 + 3 * (c-g)^2 + (d-h)^2 = 900)
    (h₁ : (a-e)*(b-f) + (c-g)*(d-h) = 0) :
    dist (point a b c d) (point e f g h) = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp only [point, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.dist_eq, sq_abs]
  have he : ((a * Real.sqrt 3 + b) / 30 - (e * Real.sqrt 3 + f) / 30)^2 +
      ((c * Real.sqrt 3 + d) / 30 - (g * Real.sqrt 3 + h) / 30)^2 = 1 := by
    calc
      _ = ((Real.sqrt 3)^2 * ((a-e)^2 + (c-g)^2) +
          (b-f)^2 + (d-h)^2 +
          2 * Real.sqrt 3 * ((a-e)*(b-f) + (c-g)*(d-h))) / 900 := by ring
      _ = 1 := by
        rw [Real.sq_sqrt (by norm_num), h₁]
        nlinarith [h₀]
  rw [he]
  norm_num


lemma center_injective : Function.Injective center := by
  intro i j hij
  by_contra hne
  have hx := congrArg (fun p : E2 => p.ofLp 0) hij
  have hy := congrArg (fun p : E2 => p.ofLp 1) hij
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  fin_cases i <;> fin_cases j <;> try exact hne rfl
  all_goals norm_num [center, point] at hx
  all_goals norm_num [center, point] at hy
  all_goals linarith

lemma witness_injective : Function.Injective witness := by
  intro i j hij
  by_contra hne
  have hx := congrArg (fun p : E2 => p.ofLp 0) hij
  have hy := congrArg (fun p : E2 => p.ofLp 1) hij
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  fin_cases i <;> fin_cases j <;> try exact hne rfl
  all_goals norm_num [witness, point] at hx
  all_goals norm_num [witness, point] at hy
  all_goals linarith

def incident : Fin 18 → Fin 3 → Fin 9 :=
  ![![0,3,6], ![0,4,7], ![0,5,8], ![1,3,7], ![1,4,8], ![1,5,6],
    ![2,3,8], ![2,4,6], ![2,5,7], ![0,3,7], ![0,4,8], ![0,5,6],
    ![1,3,8], ![1,4,6], ![1,5,7], ![2,3,6], ![2,4,7], ![2,5,8]]

lemma incident_injective (q : Fin 18) : Function.Injective (incident q) := by
  fin_cases q <;> decide

lemma incidence (q : Fin 18) (j : Fin 3) :
    dist (witness q) (center (incident q j)) = 1 := by
  fin_cases q <;> fin_cases j <;>
    apply point_distance <;> norm_num


noncomputable def centers : Finset E2 := by
  classical
  exact Finset.univ.image center

noncomputable def witnesses : Finset E2 := by
  classical
  exact Finset.univ.image witness

lemma centers_card : centers.card = 9 := by
  classical
  rw [centers, Finset.card_image_of_injective _ center_injective]
  rfl

lemma witnesses_card : witnesses.card = 18 := by
  classical
  rw [witnesses, Finset.card_image_of_injective _ witness_injective]
  rfl

lemma three_incident (q : E2) (hq : q ∈ witnesses) :
    ∃ a ∈ centers, ∃ b ∈ centers, ∃ c ∈ centers,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1 := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  have hc (j : Fin 9) : center j ∈ centers :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hinj : Function.Injective (fun j => center (incident i j)) :=
    center_injective.comp (incident_injective i)
  refine ⟨center (incident i 0), hc _, center (incident i 1), hc _,
    center (incident i 2), hc _, hinj.ne (by decide), hinj.ne (by decide),
    hinj.ne (by decide), incidence i 0, incidence i 1, incidence i 2⟩

/-- A fixed configuration of nine points determines at least eighteen unit circles. -/
lemma eighteen_le_circle_count :
    18 ≤ {s : EuclideanGeometry.Sphere E2 | s.radius = 1 ∧
      3 ≤ {p ∈ (centers : Set E2) | p ∈ s}.ncard}.ncard := by
  have hb := card_le_unit_circles_ncard_of_three centers witnesses three_incident
  simpa only [witnesses_card] using hb

end UnitCircleExample


