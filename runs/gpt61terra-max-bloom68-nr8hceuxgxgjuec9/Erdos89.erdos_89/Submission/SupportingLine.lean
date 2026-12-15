import Submission.Partial

/-!
# A supporting-line bound for planar distinct distances

A finite planar set with at least two points has a supporting line through
two of its points. Distances to those points determine any point of the
set, since the whole set lies in one of the closed half-planes. Counting
ordered pairs of distances therefore yields `n ≤ D² + 2`.

The supporting line is obtained by a lexicographic minimum and a minimum
finite slope. This elementary bound has square-root order, not the much larger
conjectured order.
-/

open scoped EuclideanGeometry

namespace Erdos89SupportingLine
noncomputable section

/-- Twice the signed area, positive on the left of the directed line. -/
def orientedArea (a b x : ℝ²) : ℝ :=
  (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)

lemma plane_dist_sq (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Coordinate form of uniqueness of the intersection of two circles on one side. -/
lemma coordinate_unique (p q x y X Y : ℝ)
    (hpq : 0 < p ^ 2 + q ^ 2)
    (ha : x ^ 2 + y ^ 2 = X ^ 2 + Y ^ 2)
    (hb : (x - p) ^ 2 + (y - q) ^ 2 = (X - p) ^ 2 + (Y - q) ^ 2)
    (hu : 0 ≤ p * y - q * x) (hv : 0 ≤ p * Y - q * X) : x = X ∧ y = Y := by
  -- The squared distance equations give the same projection onto `(p,q)`.
  have hdot : p * x + q * y = p * X + q * Y := by
    nlinarith only [ha, hb]
  -- Equal lengths and equal projections also give equal squared determinants.
  have hdet2 : (p * y - q * x) ^ 2 = (p * Y - q * X) ^ 2 := by
    calc
      (p * y - q * x) ^ 2 = (p ^ 2 + q ^ 2) * (x ^ 2 + y ^ 2) -
          (p * x + q * y) ^ 2 := by ring
      _ = (p ^ 2 + q ^ 2) * (X ^ 2 + Y ^ 2) - (p * X + q * Y) ^ 2 := by
        rw [ha, hdot]
      _ = (p * Y - q * X) ^ 2 := by ring
  -- The common closed-half-plane condition fixes the determinant's sign.
  have hdet := (sq_eq_sq₀ hu hv).mp hdet2
  have hdot0 : p * (x - X) + q * (y - Y) = 0 := by nlinarith only [hdot]
  have hdet0 : p * (y - Y) - q * (x - X) = 0 := by nlinarith only [hdet]
  have hx0 : (p ^ 2 + q ^ 2) * (x - X) = 0 := by
    calc
      _ = p * (p * (x - X) + q * (y - Y)) -
          q * (p * (y - Y) - q * (x - X)) := by ring
      _ = 0 := by rw [hdot0, hdet0]; ring
  have hy0 : (p ^ 2 + q ^ 2) * (y - Y) = 0 := by
    calc
      _ = q * (p * (x - X) + q * (y - Y)) +
          p * (p * (y - Y) - q * (x - X)) := by ring
      _ = 0 := by rw [hdot0, hdet0]; ring
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (ne_of_gt hpq)),
    sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left (ne_of_gt hpq))⟩

/-- Two points on the same closed side of a line are determined by distances to
    two distinct points of that line. -/
theorem distance_pair_injective_on_halfplane (a b u v : ℝ²) (hab : a ≠ b)
    (hu : 0 ≤ orientedArea a b u) (hv : 0 ≤ orientedArea a b v)
    (hda : dist u a = dist v a) (hdb : dist u b = dist v b) : u = v := by
  have hpq : 0 < (b 0 - a 0)^2 + (b 1 - a 1)^2 := by
    have h := sq_pos_of_pos (dist_pos.mpr hab.symm)
    simpa only [plane_dist_sq] using h
  have hnorm : (u 0 - a 0)^2 + (u 1 - a 1)^2 =
      (v 0 - a 0)^2 + (v 1 - a 1)^2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) hda
    simp only [plane_dist_sq] at h
    exact h
  have hnorm' : ((u 0 - a 0) - (b 0 - a 0))^2 +
      ((u 1 - a 1) - (b 1 - a 1))^2 =
      ((v 0 - a 0) - (b 0 - a 0))^2 +
      ((v 1 - a 1) - (b 1 - a 1))^2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) hdb
    simp only [plane_dist_sq] at h
    nlinarith only [h]
  obtain ⟨h0, h1⟩ := coordinate_unique
    (b 0 - a 0) (b 1 - a 1) (u 0 - a 0) (u 1 - a 1)
    (v 0 - a 0) (v 1 - a 1) hpq hnorm hnorm'
    (by simpa only [orientedArea] using hu) (by simpa only [orientedArea] using hv)
  apply PiLp.ext
  intro i
  fin_cases i
  · change u 0 = v 0
    linarith
  · change u 1 = v 1
    linarith

/-- Any finite planar set of at least two points has a supporting line
    containing two of the points. -/
theorem exists_supporting_edge (s : Finset ℝ²) (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ x ∈ s, 0 ≤ orientedArea a b x := by
  classical
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀, hminx⟩ := s.exists_min_image (fun x : ℝ² => x 0) hne
  -- First choose the lowest point among those with smallest first coordinate.
  let vertical := s.filter (fun x => x 0 = a₀ 0)
  have hv : vertical.Nonempty := ⟨a₀, by simp [vertical, ha₀]⟩
  obtain ⟨a, ha', hminy⟩ := vertical.exists_min_image (fun x : ℝ² => x 1) hv
  have ha : a ∈ s := (Finset.mem_filter.mp ha').1
  have hax : a 0 = a₀ 0 := (Finset.mem_filter.mp ha').2
  have haxmin : ∀ x ∈ s, a 0 ≤ x 0 := by
    intro x hx
    rw [hax]
    exact hminx x hx
  have haymin : ∀ x ∈ s, x 0 = a 0 → a 1 ≤ x 1 := by
    intro x hx hxa
    apply hminy x
    simp [vertical, hx, hxa, hax]
  let right := s.filter (fun x => a 0 < x 0)
  by_cases hr : right.Nonempty
  · -- The smallest finite slope gives a supporting edge.
    obtain ⟨b, hb', hmin⟩ := right.exists_min_image
      (fun p : ℝ² => (p 1 - a 1) / (p 0 - a 0)) hr
    have hb : b ∈ s := (Finset.mem_filter.mp hb').1
    have hba : 0 < b 0 - a 0 := sub_pos.mpr (Finset.mem_filter.mp hb').2
    refine ⟨a, ha, b, hb, ?_, ?_⟩
    · intro heq
      rw [heq] at hba
      linarith
    · intro x hx
      by_cases hxa : x 0 = a 0
      · have hy0 : 0 ≤ x 1 - a 1 := sub_nonneg.mpr (haymin x hx hxa)
        unfold orientedArea
        rw [hxa, sub_self, mul_zero, sub_zero]
        exact mul_nonneg (le_of_lt hba) hy0
      · have hxx : 0 < x 0 - a 0 := sub_pos.mpr
          (lt_of_le_of_ne (haxmin x hx) (Ne.symm hxa))
        have hx' : x ∈ right := Finset.mem_filter.mpr ⟨hx, sub_pos.mp hxx⟩
        have hslope : (b 1 - a 1) / (b 0 - a 0) ≤
            (x 1 - a 1) / (x 0 - a 0) := hmin x hx'
        have hcross := (div_le_div_iff₀ hba hxx).mp hslope
        unfold orientedArea
        nlinarith only [hcross]
  · -- If there is no point strictly to the right, all points are vertical.
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) a
    have hvertical : ∀ x ∈ s, x 0 = a 0 := by
      intro x hx
      have hle := haxmin x hx
      have hnot : ¬ a 0 < x 0 := by
        intro hc
        apply hr
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hc⟩⟩
      exact le_antisymm (le_of_not_gt hnot) hle
    refine ⟨a, ha, b, hb, hba.symm, ?_⟩
    intro x hx
    simp [orientedArea, hvertical x hx, hvertical b hb]

/-- A finite planar configuration admits two of its points such that the pair
    of distances to them determines every point in the configuration. -/
theorem exists_injective_distance_pair (s : Finset ℝ²) (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧
      (s : Set ℝ²).InjOn (fun x => (dist x a, dist x b)) := by
  obtain ⟨a, ha, b, hb, hab, hside⟩ := exists_supporting_edge s hs
  refine ⟨a, ha, b, hb, hab, ?_⟩
  intro u hu v hv heq
  exact distance_pair_injective_on_halfplane a b u v hab (hside u hu) (hside v hv)
    (congrArg Prod.fst heq) (congrArg Prod.snd heq)

/-- Every finite planar configuration with `D` nonzero distances satisfies
    `n ≤ D² + 2`. This elementary bound is substantially weaker than the
    Erdős distinct distances conjecture. -/
theorem plane_quadratic_bound (s : Finset ℝ²) :
    s.card ≤ (distinctDistances s)^2 + 2 := by
  classical
  by_cases hs : 2 ≤ s.card
  · obtain ⟨a, ha, b, hb, hab, hs_inj⟩ := exists_injective_distance_pair s hs
    -- The two endpoints are removed so that both distances are nonzero.
    let t := s \ {a, b}
    let ds := distanceSet s
    let f : ℝ² → ℝ × ℝ := fun x => (dist x a, dist x b)
    have hsub : ({a, b} : Finset ℝ²) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have htcard : t.card + 2 = s.card := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      simpa [t, Finset.card_pair hab] using h
    have hmap : ∀ x ∈ t, f x ∈ ds ×ˢ ds := by
      intro x hx
      have hxs : x ∈ s := (Finset.mem_sdiff.mp hx).1
      have hxnot : x ∉ ({a, b} : Finset ℝ²) := (Finset.mem_sdiff.mp hx).2
      have hxa : x ≠ a := by
        intro heq
        apply hxnot
        simp [heq]
      have hxb : x ≠ b := by
        intro heq
        apply hxnot
        simp [heq]
      apply Finset.mem_product.mpr
      constructor
      · exact (Erdos89Partial.distanceSet_mem_iff s (dist x a)).mpr
          ⟨x, hxs, a, ha, hxa, rfl⟩
      · exact (Erdos89Partial.distanceSet_mem_iff s (dist x b)).mpr
          ⟨x, hxs, b, hb, hxb, rfl⟩
    have hinj : (t : Set ℝ²).InjOn f := by
      intro u hu v hv heq
      exact hs_inj (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 heq
    have hc := Finset.card_le_card_of_injOn f hmap hinj
    rw [Finset.card_product] at hc
    change t.card ≤ distinctDistances s * distinctDistances s at hc
    rw [pow_two]
    omega
  · omega

/-- The bound also applies to the minimum distance count among `n` points. -/
theorem plane_minimum_quadratic_bound (n : ℕ) :
    n ≤ (minimalDistinctDistances ℝ² n)^2 + 2 := by
  obtain ⟨s, hs, hd⟩ := Erdos89Partial.minimum_attained (X := ℝ²) n
  have h := plane_quadratic_bound s
  simpa only [hs, hd] using h

/-- In particular, the minimum distance count is at least `√(n - 2)`. -/
theorem plane_minimum_sqrt_bound (n : ℕ) :
    Real.sqrt ((n : ℝ) - 2) ≤ (minimalDistinctDistances ℝ² n : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have h := plane_minimum_quadratic_bound n
    have hreal : (n : ℝ) ≤ (minimalDistinctDistances ℝ² n : ℝ)^2 + 2 := by
      exact_mod_cast h
    linarith

/-- The square-root bound also implies that, for every `C > 1`, eventually
    `√n ≤ C * D(n)`. -/
theorem plane_minimum_sqrt_eventually_le (C : ℝ) (hC : 1 < C) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (n : ℝ) ≤ C * (minimalDistinctDistances ℝ² n : ℝ) := by
  have hCpos : 0 < C := by linarith
  have hden : 0 < C^2 - 1 := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C^2 / (C^2 - 1))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlarge : 2 * C^2 < (n : ℝ) * (C^2 - 1) :=
    (div_lt_iff₀ hden).mp (hN.trans_le hnN)
  have hreal : (n : ℝ) ≤ (minimalDistinctDistances ℝ² n : ℝ)^2 + 2 := by
    exact_mod_cast (plane_minimum_quadratic_bound n)
  have hmul := mul_le_mul_of_nonneg_right hreal (sq_nonneg C)
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (le_of_lt hCpos) (Nat.cast_nonneg _)
  · nlinarith only [hlarge, hmul]

/-- An equilateral triangle witnesses three points with one distinct distance. -/
theorem equilateral_three_points :
    ∃ s : Finset ℝ², s.card = 3 ∧ distinctDistances s = 1 := by
  classical
  let a : ℝ² := !₂[(0 : ℝ), 0]
  let b : ℝ² := !₂[(1 : ℝ), 0]
  let c : ℝ² := !₂[(1 / 2 : ℝ), Real.sqrt 3 / 2]
  have hsqrt : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hab : dist a b = 1 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [plane_dist_sq]
    norm_num [a, b]
  have hac : dist a c = 1 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [plane_dist_sq]
    simp [a, c]
    nlinarith only [hsqrt]
  have hbc : dist b c = 1 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [plane_dist_sq]
    simp [b, c]
    nlinarith only [hsqrt]
  have habne : a ≠ b := by
    intro heq
    rw [heq, dist_self] at hab
    norm_num at hab
  have hacne : a ≠ c := by
    intro heq
    rw [heq, dist_self] at hac
    norm_num at hac
  have hbcne : b ≠ c := by
    intro heq
    rw [heq, dist_self] at hbc
    norm_num at hbc
  let s : Finset ℝ² := {a, b, c}
  have hcard : s.card = 3 := by simp [s, habne, hacne, hbcne]
  have hall : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → dist u v = 1 := by
    intro u hu v hv hne
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [dist_comm]
  have hds : distanceSet s = {1} := by
    ext r
    rw [Erdos89Partial.distanceSet_mem_iff]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, v, hv, hne, hd⟩
      rw [← hd]
      exact hall u hu v hv hne
    · intro hr
      subst r
      exact ⟨a, by simp [s], b, by simp [s], habne, hab⟩
  exact ⟨s, hcard, by simp [distinctDistances, hds]⟩

/-- The additive constant 2 in the bound is attained by the triangle. -/
theorem plane_quadratic_bound_attained :
    ∃ s : Finset ℝ², s.card = (distinctDistances s)^2 + 2 := by
  obtain ⟨s, hs, hd⟩ := equilateral_three_points
  exact ⟨s, by simp [hs, hd]⟩

end
end Erdos89SupportingLine
