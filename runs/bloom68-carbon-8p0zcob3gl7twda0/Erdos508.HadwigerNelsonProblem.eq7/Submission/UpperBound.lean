import FormalConjecturesUtil

/-!
# Isbell's 7-Coloring of the Euclidean Plane

Adapted from `HadwigerNelsonBounds` (Egor Lyfar, Apache 2.0) for `UnitDistancePlaneGraph Set.univ`.
Establishes `(UnitDistancePlaneGraph Set.univ).Colorable 7` and reduces `χ(ℝ²) = 7` to
`¬ (UnitDistancePlaneGraph Set.univ).Colorable 6`.
-/

namespace Erdos508.UpperBound

abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

noncomputable def isbellLatticeStep : ℝ := 3 / 4

noncomputable def isbellLatticePoint (i j : ℤ) : R2 :=
  WithLp.toLp 2
    ![(i : ℝ) * isbellLatticeStep + (j : ℝ) * (isbellLatticeStep / 2),
      (j : ℝ) * (isbellLatticeStep * Real.sqrt 3 / 2)]

@[simp] lemma isbellLatticePoint_zero (i j : ℤ) :
    (isbellLatticePoint i j) 0
      = (i : ℝ) * isbellLatticeStep + (j : ℝ) * (isbellLatticeStep / 2) := rfl

@[simp] lemma isbellLatticePoint_one (i j : ℤ) :
    (isbellLatticePoint i j) 1
      = (j : ℝ) * (isbellLatticeStep * Real.sqrt 3 / 2) := rfl

lemma sqrt_three_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

lemma isbellLatticePoint_dist_sq (i j i' j' : ℤ) :
    dist (isbellLatticePoint i j) (isbellLatticePoint i' j') ^ 2
      = isbellLatticeStep ^ 2 *
          (((i : ℝ) - i') ^ 2 + ((i : ℝ) - i') * ((j : ℝ) - j') + ((j : ℝ) - j') ^ 2) := by
  rw [PiLp.dist_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, isbellLatticePoint_zero, isbellLatticePoint_one,
    Real.dist_eq, sq_abs]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := sqrt_three_mul_self
  have h0 : ((i : ℝ) * isbellLatticeStep + (j : ℝ) * (isbellLatticeStep / 2)
            - ((i' : ℝ) * isbellLatticeStep + (j' : ℝ) * (isbellLatticeStep / 2)))
          = isbellLatticeStep * (((i : ℝ) - i') + ((j : ℝ) - j') / 2) := by ring
  have h1 : ((j : ℝ) * (isbellLatticeStep * Real.sqrt 3 / 2)
            - (j' : ℝ) * (isbellLatticeStep * Real.sqrt 3 / 2))
          = isbellLatticeStep * Real.sqrt 3 / 2 * ((j : ℝ) - j') := by ring
  rw [h0, h1]
  have h0sq : (isbellLatticeStep * (((i : ℝ) - i') + ((j : ℝ) - j') / 2)) ^ 2
            = isbellLatticeStep ^ 2 *
                (((i : ℝ) - i') ^ 2 + ((i : ℝ) - i') * ((j : ℝ) - j')
                  + ((j : ℝ) - j') ^ 2 / 4) := by ring
  have h1sq : (isbellLatticeStep * Real.sqrt 3 / 2 * ((j : ℝ) - j')) ^ 2
            = isbellLatticeStep ^ 2 * (Real.sqrt 3 * Real.sqrt 3) / 4
                * ((j : ℝ) - j') ^ 2 := by ring
  rw [h0sq, h1sq, hsq3]
  ring

lemma dist_point_lattice_sq_cart (p : R2) (i j : ℤ) :
    dist p (isbellLatticePoint i j) ^ 2
      = (p 0 - ((i : ℝ) * isbellLatticeStep + (j : ℝ) * (isbellLatticeStep / 2))) ^ 2
        + (p 1 - (j : ℝ) * (isbellLatticeStep * Real.sqrt 3 / 2)) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, isbellLatticePoint_zero, isbellLatticePoint_one,
    Real.dist_eq, sq_abs]

lemma Q_le_third_origin {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : 2 * α + β ≤ 1) (h2 : α + 2 * β ≤ 1) :
    α ^ 2 + α * β + β ^ 2 ≤ 1 / 3 := by
  nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg (α + β),
    sq_nonneg (α - β), sq_nonneg (1 - 3 * α - 3 * β), sq_nonneg (3 * α - 1),
    sq_nonneg (3 * β - 1), sq_nonneg (3 * α + 3 * β - 2), hα, hβ, h1, h2,
    mul_nonneg hα hβ,
    mul_nonneg hα (sub_nonneg.mpr h1),
    mul_nonneg hβ (sub_nonneg.mpr h2)]

private lemma cornerZeroZero_le_third {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hFirst : 2 * α + β ≤ 1) (hSecond : α + 2 * β ≤ 1) :
    α ^ 2 + α * β + β ^ 2 ≤ 1 / 3 :=
  Q_le_third_origin hα hβ hFirst hSecond

private lemma cornerZeroOne_lower_le_third {α β : ℝ}
    (hα : 0 ≤ α) (hDiagonal : α + β ≤ 1)
    (hFront : 1 ≤ α + 2 * β)
    (hOrder : α ≤ β) :
    α ^ 2 + α * (β - 1) + (β - 1) ^ 2 ≤ 1 / 3 := by
  have hIdentity :
      α ^ 2 + α * (β - 1) + (β - 1) ^ 2 =
        (1 - α - β) ^ 2 + (1 - α - β) * α + α ^ 2 := by ring
  rw [hIdentity]
  apply Q_le_third_origin <;> linarith

private lemma cornerOneZero_lower_le_third {α β : ℝ}
    (hβ : 0 ≤ β) (hDiagonal : α + β ≤ 1)
    (hFront : 1 ≤ 2 * α + β)
    (hOrder : β ≤ α) :
    (α - 1) ^ 2 + (α - 1) * β + β ^ 2 ≤ 1 / 3 := by
  have hIdentity :
      (α - 1) ^ 2 + (α - 1) * β + β ^ 2 =
        β ^ 2 + β * (1 - α - β) + (1 - α - β) ^ 2 := by ring
  rw [hIdentity]
  apply Q_le_third_origin <;> linarith

private lemma cornerOneOne_le_third {α β : ℝ}
    (hα : α < 1) (hβ : β < 1)
    (hFirst : 2 ≤ 2 * α + β) (hSecond : 2 ≤ α + 2 * β) :
    (α - 1) ^ 2 + (α - 1) * (β - 1) + (β - 1) ^ 2 ≤ 1 / 3 := by
  have hIdentity :
      (α - 1) ^ 2 + (α - 1) * (β - 1) + (β - 1) ^ 2 =
        (1 - α) ^ 2 + (1 - α) * (1 - β) + (1 - β) ^ 2 := by ring
  rw [hIdentity]
  apply Q_le_third_origin <;> linarith

private lemma cornerOneZero_upper_le_third {α β : ℝ}
    (hDiagonal : 1 ≤ α + β) (hα : α < 1)
    (hBack : α + 2 * β ≤ 2) (hOrder : β ≤ α) :
    (α - 1) ^ 2 + (α - 1) * β + β ^ 2 ≤ 1 / 3 := by
  have hIdentity :
      (α - 1) ^ 2 + (α - 1) * β + β ^ 2 =
        (α + β - 1) ^ 2 + (α + β - 1) * (1 - α) + (1 - α) ^ 2 := by ring
  rw [hIdentity]
  apply Q_le_third_origin <;> linarith

private lemma cornerZeroOne_upper_le_third {α β : ℝ}
    (hDiagonal : 1 ≤ α + β) (hβ : β < 1)
    (hOrder : α ≤ β) (hBack : 2 * α + β ≤ 2) :
    α ^ 2 + α * (β - 1) + (β - 1) ^ 2 ≤ 1 / 3 := by
  have hIdentity :
      α ^ 2 + α * (β - 1) + (β - 1) ^ 2 =
        (1 - β) ^ 2 + (1 - β) * (α + β - 1) + (α + β - 1) ^ 2 := by ring
  rw [hIdentity]
  apply Q_le_third_origin <;> linarith

lemma unitSquare_has_near_lattice_corner {α β : ℝ}
    (hαLower : 0 ≤ α) (hαUpper : α < 1)
    (hβLower : 0 ≤ β) (hβUpper : β < 1) :
    ∃ Δi Δj : ℤ,
      (α - (Δi : ℝ)) ^ 2 +
        (α - (Δi : ℝ)) * (β - (Δj : ℝ)) +
        (β - (Δj : ℝ)) ^ 2 ≤ 1 / 3 := by
  by_cases hFirst : 2 * α + β ≤ 1
  · by_cases hSecond : α + 2 * β ≤ 1
    · refine ⟨0, 0, ?_⟩
      simpa using cornerZeroZero_le_third hαLower hβLower hFirst hSecond
    · have hSecond' : 1 ≤ α + 2 * β := le_of_lt (not_le.mp hSecond)
      have hDiagonal : α + β ≤ 1 := by linarith
      have hOrder : α ≤ β := by linarith
      refine ⟨0, 1, ?_⟩
      simpa using cornerZeroOne_lower_le_third hαLower hDiagonal hSecond' hOrder
  · have hFirst' : 1 ≤ 2 * α + β := le_of_lt (not_le.mp hFirst)
    by_cases hTop : 2 ≤ 2 * α + β
    · by_cases hTopSecond : 2 ≤ α + 2 * β
      · refine ⟨1, 1, ?_⟩
        simpa using cornerOneOne_le_third hαUpper hβUpper hTop hTopSecond
      · have hTopSecond' : α + 2 * β ≤ 2 := le_of_lt (not_le.mp hTopSecond)
        have hDiagonal : 1 ≤ α + β := by linarith
        have hOrder : β ≤ α := by linarith
        refine ⟨1, 0, ?_⟩
        simpa using cornerOneZero_upper_le_third hDiagonal hαUpper hTopSecond' hOrder
    · have hTop' : 2 * α + β ≤ 2 := le_of_lt (not_le.mp hTop)
      by_cases hDiagonal : α + β ≤ 1
      · by_cases hSecond : α + 2 * β ≤ 1
        · have hOrder : β ≤ α := by linarith
          refine ⟨1, 0, ?_⟩
          simpa using cornerOneZero_lower_le_third hβLower hDiagonal hFirst' hOrder
        · have hSecond' : 1 ≤ α + 2 * β := le_of_lt (not_le.mp hSecond)
          by_cases hOrder : β ≤ α
          · refine ⟨1, 0, ?_⟩
            simpa using cornerOneZero_lower_le_third hβLower hDiagonal hFirst' hOrder
          · have hOrder' : α ≤ β := le_of_lt (not_le.mp hOrder)
            refine ⟨0, 1, ?_⟩
            simpa using cornerZeroOne_lower_le_third hαLower hDiagonal hSecond' hOrder'
      · have hDiagonal' : 1 ≤ α + β := le_of_lt (not_le.mp hDiagonal)
        by_cases hOrder : β ≤ α
        · have hBack : α + 2 * β ≤ 2 := by linarith
          refine ⟨1, 0, ?_⟩
          simpa using cornerOneZero_upper_le_third hDiagonal' hαUpper hBack hOrder
        · have hOrder' : α ≤ β := le_of_lt (not_le.mp hOrder)
          refine ⟨0, 1, ?_⟩
          simpa using cornerZeroOne_upper_le_third hDiagonal' hβUpper hOrder' hTop'

lemma exists_lattice_point_within_circumradius (p : R2) :
    ∃ (q : ℤ × ℤ), dist p (isbellLatticePoint q.1 q.2)
                    ≤ isbellLatticeStep / Real.sqrt 3 := by
  set a := isbellLatticeStep
  have ha_pos : 0 < a := by
    change (0 : ℝ) < isbellLatticeStep
    unfold isbellLatticeStep
    norm_num
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := sqrt_three_mul_self
  set s : ℝ := p 0 / a - p 1 / (a * Real.sqrt 3)
  set t : ℝ := 2 * p 1 / (a * Real.sqrt 3)
  have hp0_eq : p 0 = s * a + t * (a / 2) := by
    change p 0 = (p 0 / a - p 1 / (a * Real.sqrt 3)) * a
      + (2 * p 1 / (a * Real.sqrt 3)) * (a / 2)
    field_simp
    ring
  have hp1_eq : p 1 = t * (a * Real.sqrt 3 / 2) := by
    change p 1 = (2 * p 1 / (a * Real.sqrt 3)) * (a * Real.sqrt 3 / 2)
    field_simp
  set i₀ : ℤ := ⌊s⌋
  set j₀ : ℤ := ⌊t⌋
  set α : ℝ := s - (i₀ : ℝ)
  set β : ℝ := t - (j₀ : ℝ)
  have hα_lo : 0 ≤ α := by
    change 0 ≤ s - (i₀ : ℝ)
    have := Int.floor_le s
    linarith
  have hα_hi : α < 1 := by
    change s - (i₀ : ℝ) < 1
    have := Int.lt_floor_add_one s
    linarith
  have hβ_lo : 0 ≤ β := by
    change 0 ≤ t - (j₀ : ℝ)
    have := Int.floor_le t
    linarith
  have hβ_hi : β < 1 := by
    change t - (j₀ : ℝ) < 1
    have := Int.lt_floor_add_one t
    linarith
  have dist_sq_formula : ∀ (Δi Δj : ℤ),
      dist p (isbellLatticePoint (i₀ + Δi) (j₀ + Δj)) ^ 2
        = a ^ 2 * ((α - Δi) ^ 2 + (α - Δi) * (β - Δj) + (β - Δj) ^ 2) := by
    intro Δi Δj
    rw [dist_point_lattice_sq_cart p (i₀ + Δi) (j₀ + Δj)]
    rw [hp0_eq, hp1_eq]
    push_cast
    have hexpand :
        (s * a + t * (a / 2)
          - (((i₀ : ℝ) + (Δi : ℝ)) * a + ((j₀ : ℝ) + (Δj : ℝ)) * (a / 2))) ^ 2
        + (t * (a * Real.sqrt 3 / 2) - ((j₀ : ℝ) + (Δj : ℝ)) * (a * Real.sqrt 3 / 2)) ^ 2
        = a ^ 2 * ((s - i₀ - Δi) ^ 2 + (s - i₀ - Δi) * (t - j₀ - Δj)
            + (t - j₀ - Δj) ^ 2 / 4)
          + a ^ 2 * (Real.sqrt 3 * Real.sqrt 3) / 4 * (t - j₀ - Δj) ^ 2 := by ring
    rw [hexpand, hsq3]
    change a ^ 2 * ((s - (i₀ : ℝ) - Δi) ^ 2 +
        (s - (i₀ : ℝ) - Δi) * (t - (j₀ : ℝ) - Δj)
            + (t - (j₀ : ℝ) - Δj) ^ 2 / 4)
          + a ^ 2 * 3 / 4 * (t - (j₀ : ℝ) - Δj) ^ 2
        = a ^ 2 * (((s - (i₀ : ℝ)) - (Δi : ℝ)) ^ 2
            + ((s - (i₀ : ℝ)) - (Δi : ℝ)) * ((t - (j₀ : ℝ)) - (Δj : ℝ))
            + ((t - (j₀ : ℝ)) - (Δj : ℝ)) ^ 2)
    ring
  have finish : ∀ (Δi Δj : ℤ),
      ((α - Δi) ^ 2 + (α - Δi) * (β - Δj) + (β - Δj) ^ 2 ≤ 1 / 3) →
      dist p (isbellLatticePoint (i₀ + Δi) (j₀ + Δj)) ≤ a / Real.sqrt 3 := by
    intro Δi Δj hQ
    have hd_sq := dist_sq_formula Δi Δj
    have ha_sq_nn : 0 ≤ a ^ 2 := sq_nonneg _
    have hQ_nn : 0 ≤ (α - Δi) ^ 2 + (α - Δi) * (β - Δj) + (β - Δj) ^ 2 := by
      have h4Q : 4 * ((α - Δi) ^ 2 + (α - Δi) * (β - Δj) + (β - Δj) ^ 2)
          = (2 * (α - Δi) + (β - Δj)) ^ 2 + 3 * (β - Δj) ^ 2 := by ring
      nlinarith [sq_nonneg (2 * (α - Δi) + (β - Δj)), sq_nonneg (β - Δj), h4Q]
    have hd_sq_le : dist p (isbellLatticePoint (i₀ + Δi) (j₀ + Δj)) ^ 2
        ≤ a ^ 2 / 3 := by
      rw [hd_sq]
      nlinarith [ha_sq_nn, hQ, hQ_nn]
    have h_rhs_sq : (a / Real.sqrt 3) ^ 2 = a ^ 2 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (3 : ℝ) ≥ 0)]
    have h_rhs_nn : 0 ≤ a / Real.sqrt 3 := by positivity
    have : dist p (isbellLatticePoint (i₀ + Δi) (j₀ + Δj)) ^ 2
        ≤ (a / Real.sqrt 3) ^ 2 := by rw [h_rhs_sq]; exact hd_sq_le
    exact abs_le_of_sq_le_sq' this h_rhs_nn |>.2
  obtain ⟨Δi, Δj, hQuadratic⟩ :=
    unitSquare_has_near_lattice_corner hα_lo hα_hi hβ_lo hβ_hi
  exact ⟨(i₀ + Δi, j₀ + Δj), finish Δi Δj hQuadratic⟩

noncomputable def nearestLatticeIdx (p : R2) : ℤ × ℤ :=
  (exists_lattice_point_within_circumradius p).choose

lemma dist_le_voronoi_circumradius (p : R2) :
    dist p (isbellLatticePoint (nearestLatticeIdx p).1 (nearestLatticeIdx p).2)
      ≤ isbellLatticeStep / Real.sqrt 3 :=
  (exists_lattice_point_within_circumradius p).choose_spec

noncomputable def toFin7 (n : ℤ) : Fin 7 :=
  (ZMod.finEquiv 7).symm (n : ZMod 7)

noncomputable def isbellColor : R2 → Fin 7 :=
  fun p => toFin7 ((nearestLatticeIdx p).1 + 3 * (nearestLatticeIdx p).2)

private lemma sublattice_quadratic_form_ge_seven
    {di dj : ℤ} (hne : (di, dj) ≠ (0, 0))
    (hmod : (7 : ℤ) ∣ (di + 3 * dj)) :
    di ^ 2 + di * dj + dj ^ 2 ≥ 7 := by
  have hQ_nonneg : 0 ≤ di ^ 2 + di * dj + dj ^ 2 := by
    have h4Q_form : 4 * (di ^ 2 + di * dj + dj ^ 2)
        = (2 * di + dj) ^ 2 + 3 * dj ^ 2 := by ring
    have : 0 ≤ (2 * di + dj) ^ 2 + 3 * dj ^ 2 := by positivity
    linarith [this, h4Q_form]
  have hdvd_4Q : (7 : ℤ) ∣ (4 * (di ^ 2 + di * dj + dj ^ 2)) := by
    have hid : 4 * (di ^ 2 + di * dj + dj ^ 2)
        = (di + 3 * dj) * (4 * di - 8 * dj) + 7 * (4 * dj ^ 2) := by ring
    rw [hid]
    exact Dvd.dvd.add (Dvd.dvd.mul_right hmod _) (dvd_mul_right _ _)
  have hdvd_Q : (7 : ℤ) ∣ (di ^ 2 + di * dj + dj ^ 2) := by
    have h74 : IsCoprime (7 : ℤ) 4 := by decide
    exact h74.dvd_of_dvd_mul_left hdvd_4Q
  rcases hQ_nonneg.lt_or_eq with hpos | hzero
  · have : (7 : ℤ) ≤ di ^ 2 + di * dj + dj ^ 2 :=
      Int.le_of_dvd hpos hdvd_Q
    linarith
  · exfalso
    have hQ_eq : (di ^ 2 + di * dj + dj ^ 2) = 0 := hzero.symm
    have h4Q : 4 * (di ^ 2 + di * dj + dj ^ 2) = 0 := by linarith
    have h4Q_form : 4 * (di ^ 2 + di * dj + dj ^ 2)
        = (2 * di + dj) ^ 2 + 3 * dj ^ 2 := by ring
    rw [h4Q_form] at h4Q
    have h1 : (2 * di + dj) ^ 2 = 0 ∧ (3 : ℤ) * dj ^ 2 = 0 := by
      have hsq_nn : 0 ≤ (2 * di + dj) ^ 2 := sq_nonneg _
      have hd_nn : 0 ≤ (3 : ℤ) * dj ^ 2 := by positivity
      omega
    have hdj_zero : dj = 0 := by
      have : dj ^ 2 = 0 := by linarith [h1.2]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hdi_zero : di = 0 := by
      have h0 : 2 * di + dj = 0 := by
        have hsq : (2 * di + dj) ^ 2 = 0 := h1.1
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
      omega
    apply hne
    simp [hdi_zero, hdj_zero]

lemma dist_between_same_color_lattice_points
    {i j i' j' : ℤ} (hne : (i, j) ≠ (i', j'))
    (hsame : ((i + 3 * j) : ZMod 7) = ((i' + 3 * j') : ZMod 7)) :
    dist (isbellLatticePoint i j) (isbellLatticePoint i' j')
      ≥ isbellLatticeStep * Real.sqrt 7 := by
  have hmod : (7 : ℤ) ∣ ((i - i') + 3 * (j - j')) := by
    have hdiff_zero : (((i - i') + 3 * (j - j') : ℤ) : ZMod 7) = 0 := by
      push_cast
      have hs : ((i : ZMod 7) + 3 * (j : ZMod 7)) - ((i' : ZMod 7) + 3 * (j' : ZMod 7)) = 0 := by
        rw [sub_eq_zero]; exact hsame
      linear_combination hs
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hdiff_zero
  have hne' : (i - i', j - j') ≠ (0, 0) := by
    intro h
    apply hne
    have h1 : i - i' = 0 := (Prod.mk.injEq _ _ _ _).mp h |>.1
    have h2 : j - j' = 0 := (Prod.mk.injEq _ _ _ _).mp h |>.2
    have : i = i' := by omega
    have : j = j' := by omega
    simp_all
  have hQ_ge_7 : (7 : ℤ) ≤ (i - i') ^ 2 + (i - i') * (j - j') + (j - j') ^ 2 :=
    sublattice_quadratic_form_ge_seven hne' hmod
  have hQ_ge_7_real :
      (7 : ℝ) ≤
        ((i : ℝ) - i') ^ 2 +
          ((i : ℝ) - i') * ((j : ℝ) - j') +
          ((j : ℝ) - j') ^ 2 := by
    have h1 :
        ((7 : ℤ) : ℝ) ≤
          (((i - i') ^ 2 + (i - i') * (j - j') +
            (j - j') ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast hQ_ge_7
    have hcast : (((i - i') ^ 2 + (i - i') * (j - j') + (j - j') ^ 2 : ℤ) : ℝ)
        = ((i : ℝ) - i') ^ 2 + ((i : ℝ) - i') * ((j : ℝ) - j') + ((j : ℝ) - j') ^ 2 := by
      push_cast; ring
    rw [hcast] at h1
    exact_mod_cast h1
  have hdist_sq := isbellLatticePoint_dist_sq i j i' j'
  have hdist_nn : (0 : ℝ) ≤ dist (isbellLatticePoint i j) (isbellLatticePoint i' j') :=
    dist_nonneg
  have hsq_bound :
      (isbellLatticeStep * Real.sqrt 7) ^ 2
        ≤ dist (isbellLatticePoint i j) (isbellLatticePoint i' j') ^ 2 := by
    rw [hdist_sq]
    have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    have hsq7_eq : (isbellLatticeStep * Real.sqrt 7) ^ 2 = isbellLatticeStep ^ 2 * 7 := by
      have : (isbellLatticeStep * Real.sqrt 7) ^ 2
          = isbellLatticeStep ^ 2 * (Real.sqrt 7 * Real.sqrt 7) := by ring
      rw [this, hsq7]
    rw [hsq7_eq]
    have hstep_sq_nn : (0 : ℝ) ≤ isbellLatticeStep ^ 2 := sq_nonneg _
    nlinarith [hQ_ge_7_real, hstep_sq_nn]
  have ha_nn : (0 : ℝ) ≤ isbellLatticeStep := by unfold isbellLatticeStep; norm_num
  have h_step7_nn : 0 ≤ isbellLatticeStep * Real.sqrt 7 := by positivity
  have hkey : isbellLatticeStep * Real.sqrt 7
      ≤ dist (isbellLatticePoint i j) (isbellLatticePoint i' j') := by
    nlinarith [hsq_bound, hdist_nn, h_step7_nn,
      sq_nonneg (dist (isbellLatticePoint i j) (isbellLatticePoint i' j')
        - isbellLatticeStep * Real.sqrt 7),
      sq_nonneg (dist (isbellLatticePoint i j) (isbellLatticePoint i' j')
        + isbellLatticeStep * Real.sqrt 7)]
  linarith [hkey]

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_seven_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  have h2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith [h2, hpos]

lemma isbell_voronoi_diameter_lt_one :
    2 * (isbellLatticeStep / Real.sqrt 3) < 1 := by
  unfold isbellLatticeStep
  have hs3 : 0 < Real.sqrt 3 := sqrt_three_pos
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := sqrt_three_mul_self
  have hlt : Real.sqrt 3 < 2 := sqrt_three_lt_two
  have key : 2 * (3 / 4 / Real.sqrt 3) = Real.sqrt 3 / 2 := by
    have : (3 : ℝ) / 4 / Real.sqrt 3 = 3 / (4 * Real.sqrt 3) := by ring
    rw [this]
    field_simp
    nlinarith [hsq]
  rw [key]
  linarith [hlt]

lemma isbell_same_color_min_gt_one :
    isbellLatticeStep * (Real.sqrt 7 - 2 / Real.sqrt 3) > 1 := by
  unfold isbellLatticeStep
  have hs3 : 0 < Real.sqrt 3 := sqrt_three_pos
  have hs7 : 0 < Real.sqrt 7 := sqrt_seven_pos
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := sqrt_three_mul_self
  have hsq7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h2div3 : (2 : ℝ) / Real.sqrt 3 = 2 * Real.sqrt 3 / 3 := by
    field_simp
    nlinarith [hsq3]
  rw [h2div3]
  have hsq35 : (35 : ℝ) ^ 2 = 1225 := by norm_num
  have h16s3 : (16 * Real.sqrt 3) ^ 2 = 16 ^ 2 * 3 := by
    have : (16 * Real.sqrt 3) ^ 2 = 16 ^ 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
    rw [this, hsq3]
  have h35_gt : 35 > 16 * Real.sqrt 3 := by
    have hsq_le : (16 * Real.sqrt 3) ^ 2 < (35 : ℝ) ^ 2 := by
      rw [h16s3, hsq35]; norm_num
    have h16s3_pos : 0 < 16 * Real.sqrt 3 := by positivity
    nlinarith [hsq_le, h16s3_pos]
  have hsq3_pos : 0 < 4 + 2 * Real.sqrt 3 := by positivity
  have hsq_4_2s3 : (4 + 2 * Real.sqrt 3) ^ 2 = 28 + 16 * Real.sqrt 3 := by
    have : (4 + 2 * Real.sqrt 3) ^ 2
        = 16 + 16 * Real.sqrt 3 + 4 * (Real.sqrt 3 * Real.sqrt 3) := by ring
    rw [this, hsq3]; ring
  have h_3s7_sq : (3 * Real.sqrt 7) ^ 2 = 63 := by
    have : (3 * Real.sqrt 7) ^ 2 = 9 * (Real.sqrt 7 * Real.sqrt 7) := by ring
    rw [this, hsq7]; norm_num
  have h_3s7_gt : 3 * Real.sqrt 7 > 4 + 2 * Real.sqrt 3 := by
    have hsq_lt : (4 + 2 * Real.sqrt 3) ^ 2 < (3 * Real.sqrt 7) ^ 2 := by
      rw [hsq_4_2s3, h_3s7_sq]; linarith [h35_gt]
    have h3s7_pos : 0 < 3 * Real.sqrt 7 := by positivity
    nlinarith [hsq_lt, hsq3_pos, h3s7_pos]
  nlinarith [h_3s7_gt, hs3, hs7]

theorem isbell_ne_of_dist_eq_one {p q : R2} (hpq : dist p q = 1) :
    isbellColor p ≠ isbellColor q := by
  intro hsame
  set ip := (nearestLatticeIdx p).1 with hip_def
  set jp := (nearestLatticeIdx p).2 with hjp_def
  set iq := (nearestLatticeIdx q).1 with hiq_def
  set jq := (nearestLatticeIdx q).2 with hjq_def
  have hcolor : (((ip : ZMod 7)) + 3 * ((jp : ZMod 7))) =
                (((iq : ZMod 7)) + 3 * ((jq : ZMod 7))) := by
    have h' : ((ip + 3 * jp : ℤ) : ZMod 7) =
        ((iq + 3 * jq : ℤ) : ZMod 7) := by
      have transformed := congrArg (ZMod.finEquiv 7) hsame
      simpa [isbellColor, toFin7, hip_def, hjp_def, hiq_def, hjq_def] using
        transformed
    push_cast at h'
    exact h'
  have hp_close : dist p (isbellLatticePoint ip jp)
      ≤ isbellLatticeStep / Real.sqrt 3 := dist_le_voronoi_circumradius p
  have hq_close : dist q (isbellLatticePoint iq jq)
      ≤ isbellLatticeStep / Real.sqrt 3 := dist_le_voronoi_circumradius q
  by_cases hsame_cell : (ip, jp) = (iq, jq)
  · have hp_eq : isbellLatticePoint ip jp = isbellLatticePoint iq jq := by
      have h1 : ip = iq := (Prod.mk.injEq _ _ _ _).mp hsame_cell |>.1
      have h2 : jp = jq := (Prod.mk.injEq _ _ _ _).mp hsame_cell |>.2
      rw [h1, h2]
    have htri : dist p q
        ≤ dist p (isbellLatticePoint ip jp) + dist q (isbellLatticePoint iq jq) := by
      calc dist p q
          ≤ dist p (isbellLatticePoint iq jq) + dist (isbellLatticePoint iq jq) q :=
            dist_triangle _ _ _
        _ = dist p (isbellLatticePoint iq jq) + dist q (isbellLatticePoint iq jq) := by
            rw [dist_comm (isbellLatticePoint iq jq) q]
        _ = dist p (isbellLatticePoint ip jp) + dist q (isbellLatticePoint iq jq) := by
            rw [hp_eq]
    have hbound : dist p q ≤ 2 * (isbellLatticeStep / Real.sqrt 3) := by
      linarith [htri, hp_close, hq_close]
    have hlt : dist p q < 1 := lt_of_le_of_lt hbound isbell_voronoi_diameter_lt_one
    linarith [hlt, hpq]
  · have hne : (ip, jp) ≠ (iq, jq) := hsame_cell
    have hfar : dist (isbellLatticePoint ip jp) (isbellLatticePoint iq jq)
        ≥ isbellLatticeStep * Real.sqrt 7 :=
      dist_between_same_color_lattice_points hne hcolor
    have hrtri : dist (isbellLatticePoint ip jp) (isbellLatticePoint iq jq)
        ≤ dist (isbellLatticePoint ip jp) p
          + dist p q
          + dist q (isbellLatticePoint iq jq) := by
      have h1 : dist (isbellLatticePoint ip jp) (isbellLatticePoint iq jq)
          ≤ dist (isbellLatticePoint ip jp) p + dist p (isbellLatticePoint iq jq) :=
        dist_triangle _ _ _
      have h2 : dist p (isbellLatticePoint iq jq)
          ≤ dist p q + dist q (isbellLatticePoint iq jq) :=
        dist_triangle _ _ _
      linarith
    have hp_close' : dist (isbellLatticePoint ip jp) p
        ≤ isbellLatticeStep / Real.sqrt 3 := by
      rw [dist_comm]; exact hp_close
    have hbound : isbellLatticeStep * Real.sqrt 7
        ≤ 2 * (isbellLatticeStep / Real.sqrt 3) + dist p q := by
      linarith [hfar, hrtri, hp_close', hq_close]
    have hgap : isbellLatticeStep * Real.sqrt 7 - 2 * (isbellLatticeStep / Real.sqrt 3)
        = isbellLatticeStep * (Real.sqrt 7 - 2 / Real.sqrt 3) := by ring
    have hgt_one : isbellLatticeStep * Real.sqrt 7
        - 2 * (isbellLatticeStep / Real.sqrt 3) > 1 := by
      rw [hgap]; exact isbell_same_color_min_gt_one
    have hgt : dist p q > 1 := by linarith
    linarith [hgt, hpq]

noncomputable def univIsbellColoring :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).Coloring (Fin 7) :=
  SimpleGraph.Coloring.mk (fun x => isbellColor x.val)
    (fun {_ _} hadj => isbell_ne_of_dist_eq_one hadj)

theorem colorable_seven : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable 7 :=
  ⟨univIsbellColoring⟩

theorem chromaticNumber_le_seven :
    SimpleGraph.chromaticNumber (SimpleGraph.UnitDistancePlaneGraph Set.univ) ≤ 7 :=
  (SimpleGraph.chromaticNumber_le_iff_colorable (n := 7)).mpr colorable_seven

theorem chromaticNumber_eq_seven_iff_not_colorable_six :
    SimpleGraph.chromaticNumber (SimpleGraph.UnitDistancePlaneGraph Set.univ) = 7 ↔
      ¬ (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable 6 := by
  constructor
  · intro h h6
    have hle6 : SimpleGraph.chromaticNumber (SimpleGraph.UnitDistancePlaneGraph Set.univ) ≤ 6 :=
      (SimpleGraph.chromaticNumber_le_iff_colorable (n := 6)).mpr h6
    rw [h] at hle6
    norm_num at hle6
  · intro hnot6
    have hle7 : SimpleGraph.chromaticNumber (SimpleGraph.UnitDistancePlaneGraph Set.univ) ≤ 7 :=
      chromaticNumber_le_seven
    have hnotle6 : ¬ SimpleGraph.chromaticNumber (SimpleGraph.UnitDistancePlaneGraph Set.univ) ≤ 6 := by
      intro hle6
      exact hnot6 ((SimpleGraph.chromaticNumber_le_iff_colorable (n := 6)).mp hle6)
    rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hle7) with ⟨m, hm⟩
    rw [← hm] at hle7 hnotle6 ⊢
    norm_cast at hle7 hnotle6 ⊢
    omega

end Erdos508.UpperBound
