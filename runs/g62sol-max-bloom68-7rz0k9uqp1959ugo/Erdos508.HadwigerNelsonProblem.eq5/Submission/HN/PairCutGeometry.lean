import Submission.HN.RimGeometry

/-! # Two-guard reciprocity in a rim window

A binary ceiling near a unit neighbor of `p` forbids a displacement in two open
cones between points of the two corresponding supports near `p`. The common
neighbor is constructed before taking open-color approximations; the strict
cone condition is what allows the construction to be used on the approximants.
-/

open Set Metric Complex ComplexConjugate
open scoped Topology

namespace HN.Rim.PairCut

noncomputable section

/-- The rotated coordinates in which the rim normal is the positive real direction. -/
def coords (p : ℂ) (a : Circle) (x : ℂ) : ℂ := (x - p) * conj (a : ℂ)

@[fun_prop] theorem continuous_coords (p : ℂ) (a : Circle) : Continuous (coords p a) := by
  unfold coords
  fun_prop

theorem coords_injective (p : ℂ) (a : Circle) : Function.Injective (coords p a) := by
  intro x y h
  unfold coords at h
  exact sub_left_injective (mul_right_cancel₀ (by simp : conj (a : ℂ) ≠ 0) h)

theorem coords_sub (p : ℂ) (a : Circle) (x y : ℂ) :
    coords p a y - coords p a x = (y - x) * conj (a : ℂ) := by
  unfold coords
  ring

/-- The two opposing cones about the rim tangent axis. -/
def tangentCone (a : Circle) (ε : ℝ) (d : ℂ) : Prop :=
  |(d * conj (a : ℂ)).re| < ε * |(d * conj (a : ℂ)).im|

theorem isOpen_tangentCone (a : Circle) (ε : ℝ) : IsOpen {d | tangentCone a ε d} := by
  unfold tangentCone
  apply isOpen_lt <;> fun_prop

private theorem im_ne_zero_of_cone {a : Circle} {ε : ℝ} {d : ℂ}
    (h : tangentCone a ε d) : (d * conj (a : ℂ)).im ≠ 0 := by
  intro hz
  simp only [tangentCone, hz, abs_zero, mul_zero] at h
  exact (abs_nonneg _).not_gt h

/-- The unit normal pointing toward `a` to a chord whose ratio of normal
component to tangent component is `t`. Using the ratio treats both orientations
of the tangent axis with the same formula. -/
def outwardNormal (a : Circle) (t : ℝ) : ℂ :=
  (a : ℂ) * (((√(1 + t ^ 2))⁻¹ : ℝ) : ℂ) * (1 - (t : ℂ) * I)

@[fun_prop] theorem continuous_outwardNormal (a : Circle) : Continuous (outwardNormal a) := by
  have h : Continuous (fun t : ℝ ↦ (√(1 + t ^ 2))⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro t
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  unfold outwardNormal
  exact (continuous_const.mul (Complex.continuous_ofReal.comp h)).mul (by fun_prop)

@[simp] theorem outwardNormal_zero (a : Circle) : outwardNormal a 0 = (a : ℂ) := by
  simp [outwardNormal]

theorem normSq_outwardNormal (a : Circle) (t : ℝ) : normSq (outwardNormal a t) = 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : (√(1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  have hne := (Real.sqrt_pos.2 hpos).ne'
  have hlast : normSq (1 - (t : ℂ) * I) = 1 + t ^ 2 := by
    simp [normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  rw [outwardNormal, normSq_mul, normSq_mul, Circle.normSq_coe, normSq_ofReal, hlast,
    one_mul]
  calc
    _ = (√(1 + t ^ 2))⁻¹ * (√(1 + t ^ 2))⁻¹ * (√(1 + t ^ 2)) ^ 2 := by rw [hs]
    _ = 1 := by field_simp

theorem norm_outwardNormal (a : Circle) (t : ℝ) : ‖outwardNormal a t‖ = 1 := by
  rw [Complex.norm_def, normSq_outwardNormal, Real.sqrt_one]

/-- The oriented normal used in the contact formula is perpendicular to the chord. -/
theorem outwardNormal_perp (a : Circle) (d : ℂ)
    (hd : (d * conj (a : ℂ)).im ≠ 0) :
    (d * conj (outwardNormal a ((d * conj (a : ℂ)).re / (d * conj (a : ℂ)).im))).re = 0 := by
  let z := d * conj (a : ℂ)
  set t := z.re / z.im
  have ht : z.re - z.im * t = 0 := by
    dsimp [t]
    field_simp [show z.im ≠ 0 from hd]; ring
  rw [outwardNormal, map_mul, map_mul, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc]
  change ((z * (((√(1 + t ^ 2))⁻¹ : ℝ) : ℂ)) * conj (1 - (t : ℂ) * I)).re = 0
  rw [show (z * (((√(1 + t ^ 2))⁻¹ : ℝ) : ℂ)) * conj (1 - (t : ℂ) * I) =
      (z * conj (1 - (t : ℂ) * I)) * (((√(1 + t ^ 2))⁻¹ : ℝ) : ℂ) by ring,
    Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hprod : (z * conj (1 - (t : ℂ) * I)).re = z.re - z.im * t := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hprod, ht, zero_mul]

/-- Midpoint plus `√(1 − |y − x|²/4)` times the outward unit normal.
We take the slope as a separate argument so this expression is continuous even
at the diagonal `(p,p)` when the slope is varied independently. -/
def commonNeighborAt (a : Circle) (x y : ℂ) (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (x + y) + (↑(√(1 - normSq (y - x) / 4)) : ℂ) * outwardNormal a t

@[fun_prop] theorem continuous_commonNeighborAt (a : Circle) :
    Continuous (fun z : (ℂ × ℂ) × ℝ ↦ commonNeighborAt a z.1.1 z.1.2 z.2) := by
  unfold commonNeighborAt
  fun_prop

@[simp] theorem commonNeighborAt_center (p : ℂ) (a : Circle) :
    commonNeighborAt a p p 0 = site p a := by
  rw [commonNeighborAt, sub_self, normSq_zero, outwardNormal_zero]
  simp [site, ← two_mul]

/-- The exact common unit neighbor on the side of the chord selected by `a`. -/
def commonNeighbor (a : Circle) (x y : ℂ) : ℂ :=
  let z := (y - x) * conj (a : ℂ)
  commonNeighborAt a x y (z.re / z.im)

theorem commonNeighbor_dist (a : Circle) {x y : ℂ} (hclose : dist x y ≤ 2)
    (hd : ((y - x) * conj (a : ℂ)).im ≠ 0) :
    dist (commonNeighbor a x y) x = 1 ∧ dist (commonNeighbor a x y) y = 1 := by
  let d := y - x
  let z := d * conj (a : ℂ)
  let t := z.re / z.im
  let n := outwardNormal a t
  let s := √(1 - normSq d / 4)
  have hd₂ : normSq d ≤ 4 := by
    rw [Complex.normSq_eq_norm_sq]
    have h : ‖d‖ ≤ 2 := by simpa only [d, ← dist_eq_norm, dist_comm y x] using hclose
    nlinarith [norm_nonneg d]
  have hs : s ^ 2 = 1 - normSq d / 4 := Real.sq_sqrt (by linarith)
  have hn : normSq n = 1 := normSq_outwardNormal a t
  have hdn : (d * conj n).re = 0 := outwardNormal_perp a d hd
  let u : ℂ := (↑(1 / 2 : ℝ) : ℂ) * d
  let v : ℂ := (s : ℂ) * n
  have hu : normSq u = normSq d / 4 := by
    dsimp only [u]
    rw [normSq_mul, normSq_ofReal]
    ring
  have hv : normSq v = 1 - normSq d / 4 := by
    dsimp only [v]
    rw [normSq_mul, normSq_ofReal, hn, mul_one, ← pow_two, hs]
  have huv : (v * conj u).re = 0 := by
    dsimp only [u, v]
    rw [map_mul, Complex.conj_ofReal,
      show (s : ℂ) * n * ((↑(1 / 2 : ℝ) : ℂ) * conj d) =
        (↑(s * (1 / 2 : ℝ)) : ℂ) * conj (d * conj n) by
          rw [map_mul, show conj (conj n) = n from star_star n, Complex.ofReal_mul]
          ring,
      Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, hdn, zero_mul, mul_zero, sub_zero]
  have hex : commonNeighbor a x y - x = v + u := by
    change (1 / 2 : ℂ) * (x + y) + v - x = v + u
    simp only [u, d, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hey : commonNeighbor a x y - y = v - u := by
    change (1 / 2 : ℂ) * (x + y) + v - y = v - u
    simp only [u, d, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  constructor
  · rw [dist_eq_norm, hex, Complex.norm_def, normSq_add, hv, hu, huv]
    ring_nf
    exact Real.sqrt_one
  · rw [dist_eq_norm, hey, Complex.norm_def, normSq_sub, hv, hu, huv]
    ring_nf
    exact Real.sqrt_one

/-- For roots in a sufficiently small ball and displacements in narrow tangent
cones, the exact common unit neighbor lies in the given open rim window. -/
theorem commonNeighbor_mem_window {p : ℂ} (a : Circle) {W : Set ℂ}
    (hW : IsOpen W) (haW : site p a ∈ W) :
    ∃ r > 0, ∃ ε > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r, tangentCone a ε (y - x) →
      commonNeighbor a x y ∈ W ∧
        dist (commonNeighbor a x y) x = 1 ∧ dist (commonNeighbor a x y) y = 1 := by
  let g (z : (ℂ × ℂ) × ℝ) := commonNeighborAt a z.1.1 z.1.2 z.2
  have hg : IsOpen (g ⁻¹' W) := hW.preimage (continuous_commonNeighborAt a)
  have hp : ((p,p), (0 : ℝ)) ∈ g ⁻¹' W := by
    simpa only [mem_preimage, g, commonNeighborAt_center] using haW
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hg _ hp
  refine ⟨min δ 1, lt_min hδ zero_lt_one, δ, hδ, ?_⟩
  intro x hx y hy hcone
  have hdx := mem_ball.mp hx
  have hdy := mem_ball.mp hy
  have hd := im_ne_zero_of_cone hcone
  let z := (y - x) * conj (a : ℂ)
  have ht : |z.re / z.im| < δ := by
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hd)]
    exact hcone
  refine ⟨@hball ((x,y), z.re / z.im) ?_, commonNeighbor_dist a ?_ hd⟩
  · rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff,
      Real.dist_eq, sub_zero]
    exact ⟨⟨hdx.trans_le (min_le_left _ _), hdy.trans_le (min_le_left _ _)⟩, ht⟩
  · have hx₁ := hdx.trans_le (min_le_right δ 1)
    have hy₁ := hdy.trans_le (min_le_right δ 1)
    linarith [dist_triangle_right x y p]

/-- Two-guard reciprocity: mixed support points in a root ball cannot have a
strictly tangent displacement, since two approximating open-color points would
have a common exact unit neighbor in the binary ceiling. -/
theorem two_guard_cone_free (P : Paint) {p : ℂ} {a : Circle} {i j : Label}
    (h : P.labels (site p a) ⊆ {i,j}) :
    ∃ r > 0, ∃ ε > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      x ∈ P.F i → y ∈ P.F j → ¬ tangentCone a ε (y - x) := by
  obtain ⟨W, hW, haW, hceil⟩ := ceiling_window P (site p a)
  obtain ⟨r, hr, ε, hε, hnear⟩ := commonNeighbor_mem_window a hW haW
  refine ⟨r, hr, ε, hε, ?_⟩
  intro x hx y hy hxi hyj hxy
  let O : Set (ℂ × ℂ) := (ball p r ×ˢ ball p r) ∩
    (fun z : ℂ × ℂ ↦ z.2 - z.1) ⁻¹' {d | tangentCone a ε d}
  have hO : IsOpen O := (isOpen_ball.prod isOpen_ball).inter
    ((isOpen_tangentCone a ε).preimage (continuous_snd.sub continuous_fst))
  have hcl : (x,y) ∈ closure (P.openColor i ×ˢ P.openColor j) := by
    rw [closure_prod_eq]
    exact ⟨hxi, hyj⟩
  obtain ⟨⟨u,v⟩, huv, huw⟩ := _root_.mem_closure_iff.mp hcl O hO ⟨⟨hx,hy⟩,hxy⟩
  obtain ⟨hw, du, dv⟩ := hnear u huv.1.1 v huv.1.2 huv.2
  obtain ⟨k, hk⟩ := P.cover (commonNeighbor a u v)
  have hk' := h (hceil _ hw ((P.mem_labels _ _).2 hk))
  rcases Finset.mem_insert.mp hk' with hki | hkj
  · exact P.no_contact huw.1 (hki ▸ hk) (by rwa [dist_comm])
  · exact P.no_contact huw.2 ((Finset.mem_singleton.mp hkj) ▸ hk) (by rwa [dist_comm])

/-- Quantitative form of fiber rigidity. This bound holds for *mixed* support
points, not only for points in the pair intersection itself. -/
theorem two_guard_lipschitz_bound (P : Paint) {p : ℂ} {a : Circle} {i j : Label}
    (h : P.labels (site p a) ⊆ {i,j}) :
    ∃ r > 0, ∃ L : NNReal, ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      x ∈ P.F i → y ∈ P.F j →
      dist (coords p a x).im (coords p a y).im ≤
        (L : ℝ) * dist (coords p a x).re (coords p a y).re := by
  obtain ⟨r, hr, ε, hε, hn⟩ := two_guard_cone_free P h
  refine ⟨r, hr, ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩, ?_⟩
  intro x hx y hy hxi hyj
  have hle := not_lt.mp (hn x hx y hy hxi hyj)
  change ε * |((y - x) * conj (a : ℂ)).im| ≤ |((y - x) * conj (a : ℂ)).re| at hle
  rw [mul_comm ε, ← le_div_iff₀ hε] at hle
  rw [dist_comm, Real.dist_eq, dist_comm (coords p a x).re, Real.dist_eq,
    ← Complex.sub_im, ← Complex.sub_re, coords_sub]
  change _ ≤ ε⁻¹ * _
  simpa only [div_eq_mul_inv, mul_comm] using hle

end
end HN.Rim.PairCut
