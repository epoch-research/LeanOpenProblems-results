import FormalConjecturesUtil

/-!
# Pair sums giving many three-rich unit circles

Put `B = t + 1`. In group `k = 0, 1, 2`, take the unit vectors in the upper
half plane whose first coordinates are `d / B^(k+1)`, for `1 ≤ d ≤ t`.
Use digit zero for an omitted summand, represented by the zero vector. The
first coordinate of a sum, multiplied by `B^3`, recovers its three digits
in base `B`. Thus there are no collisions among the pair sums or the triple
sums. On the unit circle centered at each triple sum, the three pair sums
obtained by omitting one summand are distinct incident points.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.PairSums

noncomputable section

private def upperArc (x : ℝ) : ℝ² := !₂[x, Real.sqrt (1 - x ^ 2)]

private theorem norm_upperArc {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : ‖upperArc x‖ = 1 := by
  have hs : 0 ≤ 1 - x ^ 2 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change x ^ 2 + (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 ^ 2
  rw [Real.sq_sqrt hs]
  ring

/-- Nonzero digits give unit vectors; zero gives the omitted summand. -/
def digitVector {b : ℕ} (k : ℕ) (d : Fin b) : ℝ² :=
  if d.val = 0 then 0 else upperArc ((d.val : ℝ) / (b : ℝ) ^ (k + 1))

private theorem digitVector_first {b : ℕ} (k : ℕ) (d : Fin b) :
    digitVector k d 0 = (d.val : ℝ) / (b : ℝ) ^ (k + 1) := by
  by_cases h : d.val = 0
  · simp [digitVector, h]
  · rw [digitVector, if_neg h]; rfl

@[simp] private theorem digitVector_zero {t : ℕ} (k : ℕ) :
    digitVector k (0 : Fin (t + 1)) = 0 := by simp [digitVector]

@[simp] theorem norm_digitVector_succ {t : ℕ} (k : ℕ) (d : Fin t) :
    ‖digitVector k d.succ‖ = 1 := by
  have hb : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 t
  have hd : (d.succ.val : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast d.succ.isLt.le
  simp only [digitVector, Fin.val_succ, Nat.add_one_ne_zero, if_false]
  apply norm_upperArc (by positivity)
  exact div_le_one_of_le₀ (hd.trans (le_self_pow₀ hb (Nat.succ_ne_zero _))) (by positivity)

/-- Three base-`b` digits, from most to least significant. -/
abbrev Digits (b : ℕ) := Fin b × Fin b × Fin b

/-- The sum represented by the given digits in positions 0, 1 and 2. -/
def digitSum {b : ℕ} (z : Digits b) : ℝ² :=
  digitVector 0 z.1 + digitVector 1 z.2.1 + digitVector 2 z.2.2

private def pack (b : ℕ) : Digits b ≃ Fin (b * b * b) :=
  (Equiv.prodAssoc _ _ _).symm.trans <| (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem digitSum_scaled_first {b : ℕ} (z : Digits b) :
    digitSum z 0 * (b : ℝ) ^ 3 = ((pack b z).val : ℝ) := by
  simp only [digitSum, PiLp.add_apply, digitVector_first]
  change _ = ((z.2.2.val + b * (z.2.1.val + b * z.1.val) : ℕ) : ℝ)
  push_cast
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast z.1.pos.ne'
  field_simp [hb]
  ring

/-- The first coordinate separates all sums, including sums with omitted vectors. -/
theorem digitSum_injective (b : ℕ) : Function.Injective (digitSum (b := b)) := by
  intro z w h
  apply (pack b).injective
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  rw [← digitSum_scaled_first z, ← digitSum_scaled_first w, h]

/-- A tagged pair lists the two occupied digits in order, its tag giving the omitted position. -/
private def pairDigits {t : ℕ} (p : Fin 3 × Fin t × Fin t) : Digits (t + 1) :=
  ![(0, p.2.1.succ, p.2.2.succ), (p.2.1.succ, 0, p.2.2.succ),
    (p.2.1.succ, p.2.2.succ, 0)] p.1

private theorem pairDigits_injective (t : ℕ) : Function.Injective (pairDigits (t := t)) := by
  rintro ⟨a, i, j⟩ ⟨a', i', j'⟩ h
  fin_cases a <;> fin_cases a' <;> simp_all [pairDigits, eq_comm (a := (0 : Fin (t + 1)))]

private def fullDigits {t : ℕ} (z : Digits t) : Digits (t + 1) :=
  (z.1.succ, z.2.1.succ, z.2.2.succ)

private theorem fullDigits_injective (t : ℕ) : Function.Injective (fullDigits (t := t)) := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
  simpa [fullDigits] using h

private def pairPoint (t : ℕ) : Fin 3 × Fin t × Fin t ↪ ℝ² :=
  ⟨fun p ↦ digitSum (pairDigits p), (digitSum_injective _).comp (pairDigits_injective t)⟩

private def tripleCircle (t : ℕ) : Digits t ↪ Sphere ℝ² :=
  ⟨fun z ↦ ⟨digitSum (fullDigits z), 1⟩,
    fun _ _ h ↦ fullDigits_injective t (digitSum_injective _ (congrArg Sphere.center h))⟩

/-- All pair sums formed by taking vectors from two different groups. -/
def points (t : ℕ) : Finset ℝ² := Finset.univ.map (pairPoint t)

/-- Unit circles centered at all sums of one vector from each of the three groups. -/
def circles (t : ℕ) : Finset (Sphere ℝ²) := Finset.univ.map (tripleCircle t)

@[simp] theorem card_points (t : ℕ) : (points t).card = 3 * t ^ 2 := by
  simp [points, pow_two]

@[simp] theorem card_circles (t : ℕ) : (circles t).card = t ^ 3 := by
  simp [circles, Digits, pow_succ, mul_assoc]

/-- Omit the `a`-th vector from a triple to obtain a tagged pair. -/
private def omitAt {t : ℕ} (z : Digits t) (a : Fin 3) : Fin 3 × Fin t × Fin t :=
  (a, ![(z.2.1, z.2.2), (z.1, z.2.2), (z.1, z.2.1)] a)

private theorem omitAt_mem_circle {t : ℕ} (z : Digits t) (a : Fin 3) :
    pairPoint t (omitAt z a) ∈ tripleCircle t z := by
  rw [mem_sphere', dist_eq_norm]
  change ‖digitSum (fullDigits z) - digitSum (pairDigits (omitAt z a))‖ = 1
  fin_cases a <;> simp [digitSum, fullDigits, pairDigits, omitAt]

/-- Each of the constructed unit circles has three distinct incident points in `points t`. -/
theorem rich_of_mem_circles {t : ℕ} {s : Sphere ℝ²} (hs : s ∈ circles t) :
    s.radius = 1 ∧ 3 ≤ {p ∈ (points t : Set ℝ²) | p ∈ s}.ncard := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hs
  refine ⟨rfl, ?_⟩
  let w : Fin 3 → ℝ² := fun a ↦ pairPoint t (omitAt z a)
  have hw : Function.Injective w := fun _ _ h ↦ congrArg Prod.fst ((pairPoint t).injective h)
  have h := Set.ncard_le_ncard_of_injOn (s := Set.univ)
    (t := {p ∈ (points t : Set ℝ²) | p ∈ tripleCircle t z}) w
    (fun a _ ↦ ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), omitAt_mem_circle z a⟩)
    hw.injOn ((points t).finite_toSet.sep _)
  simpa only [Set.ncard_univ, Nat.card_fin] using h

/-- The omitted-summand triangles all have the same orthocenter: their vertex sum is
exactly twice their circumcenter. -/
theorem witnesses_sum_of_mem_circles {t : ℕ} {s : Sphere ℝ²} (hs : s ∈ circles t) :
    s.radius = 1 ∧ ∃ p ∈ points t, ∃ q ∈ points t, ∃ r ∈ points t,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ∈ s ∧ q ∈ s ∧ r ∈ s ∧ p + q + r = (2 : ℕ) • s.center := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hs
  let w := fun a : Fin 3 ↦ pairPoint t (omitAt z a)
  have hw : Function.Injective w := fun _ _ h ↦ congrArg Prod.fst ((pairPoint t).injective h)
  have hP (a : Fin 3) : w a ∈ points t := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  refine ⟨rfl, w 0, hP 0, w 1, hP 1, w 2, hP 2, hw.ne (by decide), hw.ne (by decide),
    hw.ne (by decide), omitAt_mem_circle z 0, omitAt_mem_circle z 1, omitAt_mem_circle z 2, ?_⟩
  simp [w, pairPoint, omitAt, pairDigits, digitSum, tripleCircle, fullDigits, two_nsmul]
  abel

/-- Once finiteness is known, the construction bounds the actual `ncard` of the rich circles. -/
theorem le_rich_circle_ncard_of_finite (t : ℕ)
    (hfin : {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (points t : Set ℝ²) | p ∈ s}.ncard}.Finite) :
    t ^ 3 ≤ {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (points t : Set ℝ²) | p ∈ s}.ncard}.ncard := by
  rw [← card_circles t, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun _ hs ↦ rich_of_mem_circles hs) hfin

end

end Erdos104.PairSums

namespace Erdos104

/-- For every `t`, there are exactly `3 * t^2` points supporting at least `t^3` distinct
unit circles with at least three incident points each. -/
theorem exists_pairSums_unitCircles (t : ℕ) :
    ∃ (P : Finset ℝ²) (T : Finset (Sphere ℝ²)), P.card = 3 * t ^ 2 ∧ T.card = t ^ 3 ∧
      ∀ s ∈ T, s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard :=
  ⟨PairSums.points t, PairSums.circles t, PairSums.card_points t, PairSums.card_circles t,
    fun _ hs ↦ PairSums.rich_of_mem_circles hs⟩

end Erdos104
