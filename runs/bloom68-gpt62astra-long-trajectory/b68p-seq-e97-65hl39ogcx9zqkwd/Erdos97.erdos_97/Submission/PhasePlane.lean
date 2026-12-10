import Submission.PhaseSeed
import Submission.PhaseStock
import Submission.PhaseGap

/-! The planar realization of the finite stock. The sign unfolds the two caps
onto opposite rays. The outward radial functional at each occurrence separates
it strictly from every other one. -/

noncomputable section
open EuclideanGeometry Real
namespace Erdos97.Counter

private def sideSign (l : Label) : ℝ := if rich l then 1 else -1

private def site (s : Seed) (p : Occ) : ℝ² :=
  !₂[sideSign p.1 * s.rad p.1 * cos p.2, sideSign p.1 * s.rad p.1 * sin p.2]

private def normal (p : Occ) : ℝ² →ₗ[ℝ] ℝ where
  toFun v := sideSign p.1 * (cos p.2 * v 0 + sin p.2 * v 1)
  map_add' v w := by simp only [PiLp.add_apply]; ring
  map_smul' c v := by simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

private theorem normal_site (s : Seed) (p q : Occ) :
    normal p (site s q) = sideSign p.1 * sideSign q.1 * (s.rad q.1 * cos (q.2 - p.2)) := by
  change sideSign p.1 * (cos p.2 * (sideSign q.1 * s.rad q.1 * cos q.2) +
    sin p.2 * (sideSign q.1 * s.rad q.1 * sin q.2)) = _
  rw [Real.cos_sub]; ring

private theorem normal_self (s : Seed) (p : Occ) : normal p (site s p) = s.rad p.1 := by
  rw [normal_site]; cases h : rich p.1 <;> simp [sideSign, h]

private theorem normal_lt (s : Seed) {p q : Occ} (hp : HasDigits p) (hq : HasDigits q)
    (hne : p ≠ q) : normal p (site s q) < normal p (site s p) := by
  rw [normal_site, normal_self]
  have ht : |q.2 - p.2| < 2 / 100 := calc
    _ ≤ |q.2| + |p.2| := abs_sub _ _
    _ < _ := by linarith only [angle_small hq, angle_small hp]
  have hpos (l : Label) : 0 < s.rad l := by linarith only [s.rad_gt l]
  by_cases hside : rich p.1 = rich q.1
  · have hprod : sideSign p.1 * sideSign q.1 = 1 := by
      unfold sideSign; rw [hside]; cases rich q.1 <;> norm_num
    rw [hprod, one_mul]
    by_cases hl : p.1 = q.1
    · have hd : 0 < |q.2 - p.2| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (Prod.ext hl h.symm)))
      have hc := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
        (show |q.2 - p.2| ≤ π by linarith only [ht, pi_gt_three]) hd
      rw [cos_zero, cos_abs] at hc
      rw [hl]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hc (hpos q.1)
    · exact radial_gap s hp hq hside hl
  · have hprod : sideSign p.1 * sideSign q.1 = -1 := by
      cases h₁ : rich p.1 <;> cases h₂ : rich q.1 <;> simp_all [sideSign]
    have hc : 0 < cos (q.2 - p.2) := cos_pos_of_mem_Ioo (by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp ht; constructor <;> linarith only [pi_gt_three, h₁, h₂])
    rw [hprod, neg_one_mul]
    linarith only [mul_pos (hpos q.1) hc, hpos p.1]

private theorem fwd_unit (s : Seed) {p q : Occ} (h : Fwd s p q) : dist (site s p) (site s q) = 1 := by
  rcases p with ⟨l, a⟩; rcases q with ⟨m, b⟩
  rcases h with ⟨i, e, rfl, rfl, hInc, hangle⟩
  change b - a = _ ∨ b - a = _ at hangle
  have hc : cos (b - a) = cos (s.ang (.inr e) - s.ang (.inl i)) := by
    rcases hangle with h | h
    · rw [h]
    · rw [h, cos_neg]
  have hbar := s.bar i e hInc
  rw [← hc, cos_sub] at hbar
  rw [← sq_eq_sq₀ dist_nonneg (zero_le_one : (0 : ℝ) ≤ 1), EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, one_pow]
  change (1 * s.rad (.inl i) * cos a - (-1) * s.rad (.inr e) * cos b)^2 +
    (1 * s.rad (.inl i) * sin a - (-1) * s.rad (.inr e) * sin b)^2 = 1
  linear_combination hbar + s.rad (.inl i)^2 * Real.sin_sq_add_cos_sq a +
    s.rad (.inr e)^2 * Real.sin_sq_add_cos_sq b

private theorem linked_unit (s : Seed) {p q : Occ} (h : Linked s p q) : dist (site s p) (site s q) = 1 := by
  rcases h with h | h
  · exact fwd_unit s h
  · rw [dist_comm]; exact fwd_unit s h

/-- Converting a stock into a convex-independent finset preserves its four
neighbors: even the two opposite choices at the same label are distinct. -/
private theorem realize (s : Seed) (T : Stock s) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ x ∈ A, 4 ≤ (A.filter fun y => dist x y = 1).card := by
  classical
  let A := T.pts.image (site s)
  have inj : Set.InjOn (site s) (T.pts : Set Occ) := by
    intro p hp q hq h
    by_contra hne
    exact (normal_lt s (T.digits p hp) (T.digits q hq) hne).ne (congrArg (normal p) h.symm)
  refine ⟨A, T.nonempty.image _, ?_, ?_⟩
  · intro x hx hmem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have sub : (A : Set ℝ²) \ {site s p} ⊆ {y | normal p y < normal p (site s p)} := by
      rintro _ ⟨hy, hn⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact normal_lt s (T.digits p hp) (T.digits q hq) (fun he => hn (by rw [← he]; rfl))
    exact (lt_irrefl (normal p (site s p))) (convexHull_min sub (convex_halfSpace_lt (normal p).isLinear _) hmem)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, finj, hf⟩ := T.four p hp
    let g : Fin 4 ↪ ℝ² := ⟨fun j => site s (f j), fun {i j} h =>
      finj (inj (hf i).1 (hf j).1 h)⟩
    have sub : Finset.univ.map g ⊆ A.filter (fun y => dist (site s p) y = 1) := by
      rintro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hf j).1, linked_unit s (hf j).2⟩
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card sub

/-- A finite convex-independent planar set of minimum unit-distance degree four. -/
theorem exists_four_unit : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ x ∈ A, 4 ≤ (A.filter fun y => dist x y = 1).card :=
  realize native (makeStock native)

end Erdos97.Counter
