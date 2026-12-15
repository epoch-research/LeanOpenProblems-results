import Submission.CounterexampleWork
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane

/-!
A common-pole incidence obstruction, and its application to the proposed
polar-line construction.  This is NOT a proof of Erdős 97 with arbitrary
source-dependent radii.  No admitted declaration from Submission.Spec is used.
-/

open EuclideanGeometry
open scoped EuclideanGeometry BigOperators InnerProductSpace

namespace Erdos97.PolarConstruction

/-- Double count all directed incidences from `S` to `A` whose target lies
on the circle centered at the source and passing through the common pole `o`.
If `o ∉ A`, every target has at most two source centers, because its
perpendicular bisector with `o` is a line and `A` is convex independent. -/
theorem common_pole_count (A S : Finset ℝ²) (o : ℝ²) (k : ℕ)
    (hS : S ⊆ A) (hA : ConvexIndep (A : Set ℝ²)) (ho : o ∉ A)
    (hk : ∀ p ∈ S, k ≤ (A.filter fun q ↦ dist p q = dist p o).card) :
    k * S.card ≤ 2 * A.card := by
  classical
  have column (q : ℝ²) (hq : q ∈ A) :
      (∑ p ∈ S, if dist p q = dist p o then (1 : ℕ) else 0) ≤ 2 := by
    rw [Finset.sum_boole]
    have hsub : (S.filter fun p ↦ dist p q = dist p o) ⊆
        (A.filter fun p ↦ dist p q = dist p o) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hp).2⟩
    have hqo : q ≠ o := by
      intro h
      apply ho
      simpa only [h] using hq
    exact (Finset.card_le_card hsub).trans
      (Erdos97.CounterexampleWork.equidistant_centres_card_le_two hA hqo)
  have row (p : ℝ²) (hp : p ∈ S) :
      k ≤ ∑ q ∈ A, if dist p q = dist p o then (1 : ℕ) else 0 := by
    rw [Finset.sum_boole]
    exact hk p hp
  have hcount : S.card * k ≤ A.card * 2 := by
    calc
      S.card * k = ∑ _p ∈ S, k := by simp
      _ ≤ ∑ p ∈ S, ∑ q ∈ A,
          if dist p q = dist p o then (1 : ℕ) else 0 := Finset.sum_le_sum row
      _ = ∑ q ∈ A, ∑ p ∈ S,
          if dist p q = dist p o then (1 : ℕ) else 0 := Finset.sum_comm
      _ ≤ ∑ _q ∈ A, (2 : ℕ) := Finset.sum_le_sum column
      _ = A.card * 2 := by simp
  simpa only [Nat.mul_comm] using hcount

/-- The vertices with four or more neighbors at the common-pole radius. -/
noncomputable def commonPoleBadFour (A : Finset ℝ²) (o : ℝ²) : Finset ℝ² := by
  classical
  exact A.filter fun p ↦ 4 ≤ (A.filter fun q ↦ dist p q = dist p o).card

/-- At most half the vertices can have a four-fan at the common-pole radius.
This bounds only that specific radius, not all radii in the original problem. -/
theorem common_pole_four_bound (A : Finset ℝ²) (o : ℝ²)
    (hA : ConvexIndep (A : Set ℝ²)) (ho : o ∉ A) :
    2 * (commonPoleBadFour A o).card ≤ A.card := by
  classical
  let S := commonPoleBadFour A o
  have hS : S ⊆ A := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have h4 : ∀ p ∈ S, 4 ≤ (A.filter fun q ↦ dist p q = dist p o).card := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hcount := common_pole_count A S o 4 hS hA ho h4
  change 2 * S.card ≤ A.card
  omega

/-- A finite nonempty convex-independent set avoiding `o` has a vertex with
at most two neighbors at the particular radius equal to its distance to `o`.
Other radii are not addressed. -/
theorem exists_common_pole_fan_le_two (A : Finset ℝ²) (o : ℝ²)
    (hne : A.Nonempty) (hA : ConvexIndep (A : Set ℝ²)) (ho : o ∉ A) :
    ∃ p ∈ A, (A.filter fun q ↦ dist p q = dist p o).card ≤ 2 := by
  classical
  by_contra! h
  have h3 : ∀ p ∈ A, 3 ≤ (A.filter fun q ↦ dist p q = dist p o).card := by
    intro p hp
    have hh := h p hp
    omega
  have hcount := common_pole_count A A o 3 (Finset.Subset.refl A) hA ho h3
  have hpos : 0 < A.card := Finset.card_pos.mpr hne
  omega

/-- Arithmetic escape used for four rectangular carrier lines.  The full
rectangle argument is described in README.md; this checks its strict estimate. -/
theorem rectangle_escape (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    t < (a^2 + t^2 + 2*b*t) / (2*a) := by
  have hpos : 0 < (t-a)^2 + 2*b*t := by
    by_cases hzero : t = 0
    · subst t
      have hsq : 0 < a^2 := sq_pos_of_pos ha
      nlinarith
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      have hprod : 0 < b*t := mul_pos hb htpos
      nlinarith [sq_nonneg (t-a)]
  have hden : 0 < 2*a := by positivity
  apply (lt_div_iff₀ hden).2
  nlinarith

/-- The perpendicular-bisector predicate is exactly the dot-product
condition from the proposed construction. -/
theorem mem_polar_bisector_iff_inner (p q : ℝ²) :
    q ∈ (AffineSubspace.perpBisector (0 : ℝ²) p : Set ℝ²) ↔
      2 * ⟪p, q⟫_ℝ = ⟪p, p⟫_ℝ := by
  change q ∈ AffineSubspace.perpBisector (0 : ℝ²) p ↔ _
  rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero']
  simp only [vsub_eq_sub, sub_zero, midpoint_eq_smul_add, zero_add, invOf_eq_inv,
    inner_sub_right, real_inner_smul_right]
  constructor <;> intro h <;> linarith

/-- Mathlib's unit inversion is precisely p/|p|². -/
theorem inversion_zero_one_formula (p : ℝ²) :
    inversion (0 : ℝ²) 1 p = (‖p‖ ^ 2)⁻¹ • p := by
  simp [inversion, dist_eq_norm]

/-- Unit inversion converts the original polar-line incidence into the
common-pole distance relation in the image. -/
theorem inverse_polar_iff (p q : ℝ²) (hp : p ≠ 0) (hq : q ≠ 0) :
    q ∈ (AffineSubspace.perpBisector (0 : ℝ²) p : Set ℝ²) ↔
      dist (inversion (0 : ℝ²) 1 p) (inversion 0 1 q) =
        dist (inversion 0 1 p) 0 := by
  have hR : (1 : ℝ) ≠ 0 := by norm_num
  have hpi : inversion (0 : ℝ²) 1 p ≠ 0 := by
    intro h
    exact hp ((inversion_eq_center hR).mp h)
  have hqi : inversion (0 : ℝ²) 1 q ≠ 0 := by
    intro h
    exact hq ((inversion_eq_center hR).mp h)
  have h := inversion_mem_perpBisector_inversion_iff
    (c := (0 : ℝ²)) (R := 1) (x := inversion 0 1 q) (y := inversion 0 1 p)
    hR hqi hpi
  have h' : q ∈ (AffineSubspace.perpBisector (0 : ℝ²) p : Set ℝ²) ↔
      dist (inversion (0 : ℝ²) 1 q) (inversion 0 1 p) =
        dist (inversion 0 1 p) 0 := by
    simpa only [inversion_inversion _ hR, SetLike.mem_coe] using h
  simpa only [dist_comm (inversion (0 : ℝ²) 1 q) (inversion 0 1 p)] using h'

/-- The finite set of points on the perpendicular bisector of zero and p. -/
noncomputable def polarFan (B : Finset ℝ²) (p : ℝ²) : Finset ℝ² := by
  classical
  exact B.filter (fun q ↦ q ∈ (AffineSubspace.perpBisector (0 : ℝ²) p : Set ℝ²))

/-- No nonempty set of nonzero source points whose inversion is convex
independent can have three (hence four) polar-line witnesses at every point. -/
theorem exists_polar_line_card_le_two (B : Finset ℝ²)
    (hne : B.Nonempty) (hzero : (0 : ℝ²) ∉ B)
    (hconv : ConvexIndep ((B.image (inversion (0 : ℝ²) 1) : Finset ℝ²) : Set ℝ²)) :
    ∃ p ∈ B, (polarFan B p).card ≤ 2 := by
  classical
  let I : ℝ² → ℝ² := inversion 0 1
  let A := B.image I
  have hR : (1 : ℝ) ≠ 0 := by norm_num
  have hinj : Function.Injective I := inversion_injective (0 : ℝ²) hR
  have hAne : A.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨I p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hAz : (0 : ℝ²) ∉ A := by
    intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    have hpz : p = 0 := (inversion_eq_center hR).mp he
    exact hzero (hpz ▸ hp)
  have hAcv : ConvexIndep (A : Set ℝ²) := by simpa [A, I] using hconv
  obtain ⟨a, ha, hcard⟩ := exists_common_pole_fan_le_two A 0 hAne hAcv hAz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  have hpz : p ≠ 0 := by
    intro h
    exact hzero (h ▸ hp)
  have himage :
      (B.filter fun q ↦ q ∈ (AffineSubspace.perpBisector (0 : ℝ²) p : Set ℝ²)).image I =
        A.filter (fun x ↦ dist (I p) x = dist (I p) 0) := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqB, hqpolar⟩ := Finset.mem_filter.mp hq
      have hqz : q ≠ 0 := by
        intro h
        exact hzero (h ▸ hqB)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hqB, rfl⟩, ?_⟩
      exact (inverse_polar_iff p q hpz hqz).mp hqpolar
    · intro hx
      obtain ⟨hxA, hdist⟩ := Finset.mem_filter.mp hx
      obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hxA
      have hqz : q ≠ 0 := by
        intro h
        exact hzero (h ▸ hqB)
      refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqB, ?_⟩, rfl⟩
      exact (inverse_polar_iff p q hpz hqz).mpr hdist
  refine ⟨p, hp, ?_⟩
  change (B.filter fun q ↦ q ∈ (AffineSubspace.perpBisector (0 : ℝ²) p : Set ℝ²)).card ≤ 2
  have hci := Finset.card_image_of_injective
    (B.filter fun q ↦ q ∈ (AffineSubspace.perpBisector (0 : ℝ²) p : Set ℝ²)) hinj
  rw [himage] at hci
  omega

/-- Dot-product form of the polar obstruction. -/
theorem exists_dot_polar_card_le_two (B : Finset ℝ²)
    (hne : B.Nonempty) (hzero : (0 : ℝ²) ∉ B)
    (hconv : ConvexIndep ((B.image (inversion (0 : ℝ²) 1) : Finset ℝ²) : Set ℝ²)) :
    ∃ p ∈ B, (B.filter fun q ↦ 2 * ⟪p, q⟫_ℝ = ⟪p, p⟫_ℝ).card ≤ 2 := by
  classical
  obtain ⟨p, hp, hcard⟩ := exists_polar_line_card_le_two B hne hzero hconv
  refine ⟨p, hp, ?_⟩
  have hf : (B.filter fun q ↦ 2 * ⟪p, q⟫_ℝ = ⟪p, p⟫_ℝ) = polarFan B p := by
    ext q
    simp only [polarFan, Finset.mem_filter]
    rw [mem_polar_bisector_iff_inner]
  simpa only [hf] using hcard

#print axioms rectangle_escape
#print axioms mem_polar_bisector_iff_inner
#print axioms inversion_zero_one_formula
#print axioms common_pole_four_bound
#print axioms exists_dot_polar_card_le_two
#print axioms common_pole_count
#print axioms exists_common_pole_fan_le_two
#print axioms inverse_polar_iff
#print axioms exists_polar_line_card_le_two

end Erdos97.PolarConstruction
