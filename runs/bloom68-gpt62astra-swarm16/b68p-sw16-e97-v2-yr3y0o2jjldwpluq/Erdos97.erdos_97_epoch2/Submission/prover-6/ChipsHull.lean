import FormalConjecturesUtil

/-! Radial support certificate for finite angle states; the positions of
states with the same radius are allowed to coincide. -/
open EuclideanGeometry
namespace ChipsHull
noncomputable section

def polar (r t : ℝ) : ℝ² := WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]
@[simp] theorem polar_zero (r t : ℝ) : polar r t 0 = r * Real.cos t := rfl
@[simp] theorem polar_one (r t : ℝ) : polar r t 1 = r * Real.sin t := rfl

theorem polar_dist_sq (r t s u : ℝ) :
    dist (polar r t) (polar s u) ^ 2 = r^2+s^2-2*r*s*Real.cos (u-t) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, polar_zero, polar_one, Real.cos_sub]
  linear_combination r^2 * (Real.sin_sq_add_cos_sq t) + s^2 * (Real.sin_sq_add_cos_sq u)

theorem radius_of_polar_eq {r t s u : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : polar r t = polar s u) : r = s := by
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [polar_zero, polar_one] at h0 h1
  have he : r^2 = s^2 := by
    linear_combination -r^2 * (Real.sin_sq_add_cos_sq t) + s^2 * (Real.sin_sq_add_cos_sq u) +
      congrArg (fun z : ℝ => z^2) h0 + congrArg (fun z : ℝ => z^2) h1
  nlinarith only [he, hr, hs, sq_nonneg (r-s)]

/-- The neighbors in `hW` have distinct radii, and so remain distinct
when images of the finite state space at a common point are merged. -/
theorem make {ι : Type*} [Fintype ι] [Nonempty ι] (R θ : ι → ℝ) (hr : ∀ i, 0 < R i)
    (hsupport : ∀ i j, R i ≠ R j → R j * Real.cos (θ j - θ i) < R i)
    (hW : ∀ i, ∃ s : Finset ι, 4 ≤ s.card ∧ Set.InjOn R s ∧
       ∀ j ∈ s, R i^2 + R j^2 - 2*R i*R j*Real.cos (θ j - θ i) = 1) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, (A.filter (fun q ↦ dist p q = 1)).card ≥ 4 := by
  classical
  let v := fun i ↦ polar (R i) (θ i)
  let A := Finset.univ.image v
  refine ⟨A, Finset.univ_nonempty.image v, ?_, ?_⟩
  · rintro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (show p ∈ A from hp)
    let L : ℝ² → ℝ := fun q ↦ Real.cos (θ i) * q 0 + Real.sin (θ i) * q 1
    have hL : IsLinearMap ℝ L := by
      constructor
      · intro x y; simp [L]; ring
      · intro c x; simp [L]; ring
    have hLv (j : ι) : L (v j) = R j * Real.cos (θ j - θ i) := by
      simp only [v, L, polar_zero, polar_one, Real.cos_sub]; ring
    have hLi : L (v i) = R i := by simpa using hLv i
    have hsub : ((A : Set ℝ²) \ {v i}) ⊆ {q | L q < L (v i)} := by
      rintro q ⟨hq, hne⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (show q ∈ A from hq)
      change L (v j) < L (v i)
      rw [hLi, hLv]
      by_cases he : R i = R j
      · have hd : 0 < dist (v i) (v j) ^ 2 := by
          apply sq_pos_of_pos; exact dist_pos.mpr fun e ↦ hne e.symm
        rw [show dist (v i) (v j) ^ 2 = _ from polar_dist_sq .., ←he] at hd
        rw [←he]
        by_contra! h
        nlinarith only [hd, mul_le_mul_of_nonneg_left h (hr i).le]
      · exact hsupport i j he
    exact fun h ↦ (lt_irrefl (L (v i))) (convexHull_min hsub (convex_halfSpace_lt hL _) h)
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s, hcard, hinj, he⟩ := hW i
    have hvs : Set.InjOn v s := fun j hj k hk h ↦ hinj hj hk (radius_of_polar_eq (hr j) (hr k) h)
    rw [← Finset.card_image_of_injOn hvs] at hcard
    refine hcard.trans (Finset.card_le_card ?_)
    rintro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ j, rfl⟩, ?_⟩
    have hd : dist (v i) (v j) ^ 2 = 1 := (polar_dist_sq ..).trans (he j hj)
    nlinarith only [hd, dist_nonneg (x := v i) (y := v j)]

end
end ChipsHull
