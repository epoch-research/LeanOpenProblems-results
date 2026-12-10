import FormalConjecturesUtil

/-!
# Exact coordinate criteria for finite integral-distance configurations

These criteria turn nonzero integer area and circle determinants, together with
integer squared-distance certificates, into the geometric predicates used by
Erdős problem 213.
-/

open EuclideanGeometry

namespace Erdos213.Config

/-- Squared Euclidean norm in plane coordinates. -/
def normSq (p : ℝ²) : ℝ := (p 0) ^ 2 + (p 1) ^ 2

/-- Twice the oriented area of a triangle. -/
def area (p q r : ℝ²) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

/-- The circle determinant after subtracting the first row from the other rows. -/
def circle (p q r s : ℝ²) : ℝ :=
  (q 0 - p 0) * ((r 1 - p 1) * (normSq s - normSq p) -
    (normSq r - normSq p) * (s 1 - p 1)) -
  (q 1 - p 1) * ((r 0 - p 0) * (normSq s - normSq p) -
    (normSq r - normSq p) * (s 0 - p 0)) +
  (normSq q - normSq p) * ((r 0 - p 0) * (s 1 - p 1) -
    (r 1 - p 1) * (s 0 - p 0))

lemma dist_sq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

lemma area_eq_zero_of_collinear {p q r : ℝ²}
    (h : Collinear ℝ ({p, q, r} : Set ℝ²)) : area p q r = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (k := ℝ)
    (by simp : p ∈ ({p, q, r} : Set ℝ²))).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp [area, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply]
  ring

lemma not_collinear_of_area_ne_zero {p q r : ℝ²} (h : area p q r ≠ 0) :
    ¬ Collinear ℝ ({p, q, r} : Set ℝ²) :=
  fun hc => h (area_eq_zero_of_collinear hc)

lemma normSq_sub_of_dist_eq {p q c : ℝ²} (h : dist p c = dist q c) :
    normSq p - normSq q =
      2 * c 0 * (p 0 - q 0) + 2 * c 1 * (p 1 - q 1) := by
  have hsq := congrArg (fun t : ℝ => t ^ 2) h
  rw [dist_sq, dist_sq] at hsq
  dsimp [normSq]
  nlinarith [hsq]

lemma circle_eq_zero_of_cospherical {p q r s : ℝ²}
    (h : Cospherical ({p, q, r, s} : Set ℝ²)) : circle p q r s = 0 := by
  obtain ⟨c, radius, hc⟩ := h
  have hp := hc p (by simp)
  have hq := normSq_sub_of_dist_eq ((hc q (by simp)).trans hp.symm)
  have hr := normSq_sub_of_dist_eq ((hc r (by simp)).trans hp.symm)
  have hs := normSq_sub_of_dist_eq ((hc s (by simp)).trans hp.symm)
  unfold circle
  rw [hq, hr, hs]
  ring

lemma not_cospherical_of_circle_ne_zero {p q r s : ℝ²} (h : circle p q r s ≠ 0) :
    ¬ Cospherical ({p, q, r, s} : Set ℝ²) :=
  fun hc => h (circle_eq_zero_of_cospherical hc)

/-- A finite, indexed coordinate certificate suffices for the set formulation. -/
theorem exists_configuration {n : ℕ} (p : Fin n → ℝ²)
    (hinj : Function.Injective p)
    (harea : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → area (p i) (p j) (p k) ≠ 0)
    (hcircle : ∀ i j k l,
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        circle (p i) (p j) (p k) (p l) ≠ 0)
    (hdist : ∀ i j, dist (p i) (p j) ∈ Set.range Int.cast) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast) := by
  refine ⟨Set.range p, Set.finite_range p, ?_, ?_, ?_, ?_⟩
  · simpa using Set.ncard_range_of_injective hinj
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ hij hjk hik
    exact not_collinear_of_area_ne_zero
      (harea i j k (fun h => hij (congrArg p h))
        (fun h => hik (congrArg p h)) (fun h => hjk (congrArg p h)))
  · rintro Q ⟨hsub, hcard⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
      Set.ncard_eq_four.mp hcard
    obtain ⟨i, rfl⟩ := hsub (by simp : a ∈ ({a, b, c, d} : Set ℝ²))
    obtain ⟨j, rfl⟩ := hsub (by simp : b ∈ ({p i, b, c, d} : Set ℝ²))
    obtain ⟨k, rfl⟩ := hsub (by simp : c ∈ ({p i, p j, c, d} : Set ℝ²))
    obtain ⟨l, rfl⟩ := hsub (by simp : d ∈ ({p i, p j, p k, d} : Set ℝ²))
    exact not_cospherical_of_circle_ne_zero
      (hcircle i j k l (fun h => hab (congrArg p h))
        (fun h => hac (congrArg p h)) (fun h => had (congrArg p h))
        (fun h => hbc (congrArg p h)) (fun h => hbd (congrArg p h))
        (fun h => hcd (congrArg p h)))
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ _
    exact hdist i j

end Erdos213.Config
