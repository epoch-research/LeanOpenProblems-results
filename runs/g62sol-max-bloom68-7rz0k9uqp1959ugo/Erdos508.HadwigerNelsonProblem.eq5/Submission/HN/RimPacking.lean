import Submission.HN.Core
import Submission.HN.RimExclusions
import Submission.HN.RimPackingGap
import Submission.HN.RimPackingReturn

/-! # Uniform packing of binary-covered unit rims

This formalizes `hn-open-normal/seam-winding.md`, §1, using the exact return map of
`hn-open-measure/fixed-rims.md`, §1. A contact with a source arc in a closed support
is treated by strict straddling, not by unit-independence of the closed support.
We work directly with the common closed trace of the two supports: its membership
is preserved in both directions by every transverse unit contact of covered rims.
-/

open Set Metric Filter Function
open scoped Topology

namespace HN.Paint

open HN.Rim HN.RimPacking

/-- The centers whose entire geometric unit rim lies in the same two closed supports. -/
def binaryRimCenters (P : Paint) (a b : Label) : Set ℂ :=
  {p | sphere p 1 ⊆ P.F a ∪ P.F b}

/-- The common closed support trace, in unit directions about `p`. -/
def binaryRimBoundary (P : Paint) (a b : Label) (p : ℂ) : Set Circle :=
  site p ⁻¹' (P.F a ∩ P.F b)

theorem mem_binaryRimCenters (P : Paint) {a b : Label} {p : ℂ} :
    p ∈ P.binaryRimCenters a b ↔ ∀ u : Circle, site p u ∈ P.F a ∪ P.F b := by
  change sphere p 1 ⊆ P.F a ∪ P.F b ↔ _
  rw [← range_site]
  exact range_subset_iff

theorem isClosed_binaryRimCenters (P : Paint) (a b : Label) :
    IsClosed (P.binaryRimCenters a b) := by
  have he : P.binaryRimCenters a b = ⋂ u : Circle, (fun p ↦ site p u) ⁻¹' (P.F a ∪ P.F b) := by
    ext p
    simp only [P.mem_binaryRimCenters, mem_iInter, mem_preimage]
  rw [he]
  exact isClosed_iInter fun u ↦ ((P.isClosed_F a).union (P.isClosed_F b)).preimage
    (continuous_id.add continuous_const)

theorem isClosed_binaryRimBoundary (P : Paint) (a b : Label) (p : ℂ) :
    IsClosed (P.binaryRimBoundary a b p) :=
  ((P.isClosed_F a).inter (P.isClosed_F b)).preimage (continuous_site p)

/-- A common arc would, by the exact hexagon step, exclude both supports at a covered site. -/
theorem binaryRimBoundary_interior_eq_empty (P : Paint) {a b : Label} {p : ℂ}
    (hp : p ∈ P.binaryRimCenters a b) : interior (P.binaryRimBoundary a b p) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  have h : ∀ᶠ v in 𝓝 u, v ∈ P.binaryRimBoundary a b p := mem_interior_iff_mem_nhds.mp hu
  have ha := adjacent_excludes P (h.mono fun _ hv ↦ hv.1)
  have hb := adjacent_excludes P (h.mono fun _ hv ↦ hv.2)
  exact (P.mem_binaryRimCenters.mp hp (rotate u)).elim ha hb

private theorem exists_site_not_mem_F (P : Paint) (p : ℂ) (a : Label) :
    ∃ u : Circle, site p u ∉ P.F a := by
  by_contra! h
  have he : ∀ᶠ u in 𝓝 (1 : Circle), site p u ∈ P.F a := Eventually.of_forall h
  exact adjacent_excludes P he (h (rotate 1))

private theorem binaryRimBoundary_compl_nonempty (P : Paint) (a b : Label) (p : ℂ) :
    (P.binaryRimBoundary a b p)ᶜ.Nonempty := by
  obtain ⟨u, hu⟩ := exists_site_not_mem_F P p a
  exact ⟨u, fun h ↦ hu h.1⟩

/-- On a covered rim, neither support can cover the rim alone. By connectedness the
closed binary traces meet. -/
theorem binaryRimBoundary_nonempty (P : Paint) {a b : Label} {p : ℂ}
    (hp : p ∈ P.binaryRimCenters a b) : (P.binaryRimBoundary a b p).Nonempty := by
  let A := site p ⁻¹' P.F a
  let B := site p ⁻¹' P.F b
  have hA : IsClosed A := (P.isClosed_F a).preimage (continuous_site p)
  have hB : IsClosed B := (P.isClosed_F b).preimage (continuous_site p)
  have hcover (u : Circle) : u ∈ A ∪ B := P.mem_binaryRimCenters.mp hp u
  by_contra h
  have hd : (univ : Set Circle) ⊆ A ∨ (univ : Set Circle) ⊆ B :=
    isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ A B hA hB
      (fun u _ ↦ hcover u) (by
        rw [univ_inter]
        exact not_nonempty_iff_eq_empty.mp h)
  rcases hd with hc | hc
  · obtain ⟨u, hu⟩ := exists_site_not_mem_F P p a
    exact hu (hc (mem_univ u))
  · obtain ⟨u, hu⟩ := exists_site_not_mem_F P p b
    exact hu (hc (mem_univ u))

/-- Closed binary boundary membership is preserved by any exact unit contact between
covered rims with center distance less than one. If the target misses one support,
a whole relative neighborhood lies in the other. Strict straddling from that
neighborhood then excludes its support at the source. Reverse the roles for the
opposite implication. -/
theorem binaryRimBoundary_contact_iff (P : Paint) {a b : Label} {p q : ℂ}
    (hp : p ∈ P.binaryRimCenters a b) (hq : q ∈ P.binaryRimCenters a b)
    (hpq : dist p q < 1) {u v : Circle} (huv : dist (site q v) (site p u) = 1) :
    u ∈ P.binaryRimBoundary a b p ↔ v ∈ P.binaryRimBoundary a b q := by
  have oneWay {x y : ℂ} {s t : Circle} (hxy : dist x y < 1)
      (hc : y ∈ P.binaryRimCenters a b) (hd : dist (site x s) (site y t) = 1)
      (hs : s ∈ P.binaryRimBoundary a b x) : t ∈ P.binaryRimBoundary a b y := by
    have hcenter : site x s ≠ y := by
      intro he
      have h := dist_site_root x s
      rw [he, dist_comm] at h
      linarith
    have htangent : site x s ≠ y + 2 * (t : ℂ) := by
      intro he
      have hr : dist (y + 2 * (t : ℂ)) y = 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
        norm_num
      have h := dist_triangle (site x s) x y
      rw [dist_site_root, he, hr] at h
      linarith
    have force {i j : Label} (hcover : ∀ w : Circle, site y w ∈ P.F i ∪ P.F j)
        (hj : site x s ∈ P.F j) : site y t ∈ P.F i := by
      by_contra hi
      have hn : ∀ᶠ w in 𝓝 t, site y w ∉ P.F i :=
        ((P.isClosed_F i).isOpen_compl.preimage (continuous_site y)).mem_nhds hi
      exact no_F_of_transverse P (hn.mono fun w hw ↦ (hcover w).resolve_left hw)
        hd hcenter htangent hj
    have hcov := P.mem_binaryRimCenters.mp hc
    exact ⟨force hcov hs.2, force (fun w ↦ (hcov w).symm) hs.1⟩
  exact ⟨oneWay hpq hq (by rwa [dist_comm]), oneWay (by rwa [dist_comm]) hp huv⟩

/-- Distinct centers with unit rims in a fixed union of two closed supports have
complex distance strictly greater than `1/20`. The result also allows equal labels,
when the cover of even one rim is impossible. -/
theorem binary_rim_centers_separated (P : Paint) {a b : Label} {p q : ℂ} (hpq : p ≠ q)
    (hp : p ∈ P.binaryRimCenters a b) (hq : q ∈ P.binaryRimCenters a b) :
    (1 / 20 : ℝ) < dist p q := by
  by_contra! hclose
  let d := dist q p
  have hd : 0 < d := dist_pos.mpr hpq.symm
  have hd' : d ≤ 1 / 20 := by unfold d; rwa [dist_comm]
  have hdabs : |d| ≤ 1 / 20 := by rwa [abs_of_pos hd]
  have hneg : |-d| ≤ 1 / 20 := by simpa using hdabs
  have hsmall : dist p q < 1 := hclose.trans_lt (by norm_num)
  let θ : Circle := ⟨(q - p) / (d : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, ← dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hd.le, div_self hd.ne']⟩
  have hdir : (θ : ℂ) * (d : ℂ) = q - p :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')
  have hqp : q = p + (θ : ℂ) * (d : ℂ) := by rw [hdir]; abel
  have hpq' : p = q + (θ : ℂ) * ((-d : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, mul_neg, hdir]
    abel
  let u : ℝ → Circle := fun t ↦ θ * Circle.exp t
  have hu : Continuous u := continuous_const.mul Circle.exp.continuous
  have hus : Surjective u := (Homeomorph.mulLeft θ).surjective.comp Circle.exp_surjective
  have hunit {x y : ℂ} {s : ℝ} (hy : y = x + (θ : ℂ) * (s : ℂ)) (hs : |s| ≤ 1 / 20) (t : ℝ) :
      dist (site y (u (crossAngle s t))) (site x (u t)) = 1 := by
    have he (r : ℝ) : (u r : ℂ) = (θ : ℂ) * (Circle.exp r : ℂ) := rfl
    rw [site, site, he, he, hy, dist_eq_norm]
    rw [show x + (θ : ℂ) * (s : ℂ) + (θ : ℂ) * (Circle.exp (crossAngle s t) : ℂ) -
        (x + (θ : ℂ) * (Circle.exp t : ℂ)) =
        (θ : ℂ) * ((s : ℂ) + (Circle.exp (crossAngle s t) : ℂ) - (Circle.exp t : ℂ)) by ring,
      norm_mul, Circle.norm_coe, one_mul, ← dist_eq_norm, crossAngle_unit hs]
  let B := u ⁻¹' P.binaryRimBoundary a b p
  have hB : IsClosed B := (P.isClosed_binaryRimBoundary a b p).preimage hu
  have hn : B.Nonempty := by
    obtain ⟨v, hv⟩ := P.binaryRimBoundary_nonempty hp
    obtain ⟨t, rfl⟩ := hus v
    exact ⟨t, hv⟩
  have hc : Bᶜ.Nonempty := by
    obtain ⟨v, hv⟩ := P.binaryRimBoundary_compl_nonempty a b p
    obtain ⟨t, rfl⟩ := hus v
    exact ⟨t, hv⟩
  have hper : Periodic (· ∈ B) (Real.pi / 3) := by
    intro t
    apply propext
    change u (t + Real.pi / 3) ∈ P.binaryRimBoundary a b p ↔ u t ∈ P.binaryRimBoundary a b p
    have he : u (t + Real.pi / 3) = rotate (u t) := by
      simp only [u, rotate_apply, hexStep, Circle.exp_add]
      ac_rfl
    rw [he]
    exact (P.binaryRimBoundary_contact_iff hp hp (by simp) (dist_adjacent p (u t))).symm
  have hpres (t : ℝ) : returnAngle d t ∈ B ↔ t ∈ B := by
    have h₁ := P.binaryRimBoundary_contact_iff hp hq hsmall (hunit hqp hdabs t)
    have h₂ := P.binaryRimBoundary_contact_iff hq hp (by rwa [dist_comm])
      (hunit hpq' hneg (crossAngle d t))
    have he : crossAngle (-d) (crossAngle d t) ∈ B ↔ t ∈ B := (h₁.trans h₂).symm
    unfold returnAngle
    have hshift := (hper.nsmul 2).sub_eq (crossAngle (-d) (crossAngle d t))
    rw [two_nsmul, ← two_mul] at hshift
    rwa [hshift]
  exact no_expanding_periodic_boundary hB hn hc (by positivity : 0 < Real.pi / 3) hper
    (continuous_returnAngle hdabs) hpres (returnAngle_expands hd hd')

/-- Geometric form of the separation theorem, with the full-rim cover as a subset hypothesis. -/
theorem dist_gt_of_binary_rim_cover (P : Paint) {a b : Label} {p q : ℂ} (hpq : p ≠ q)
    (hp : sphere p 1 ⊆ P.F a ∪ P.F b) (hq : sphere q 1 ⊆ P.F a ∪ P.F b) :
    (1 / 20 : ℝ) < dist p q :=
  P.binary_rim_centers_separated hpq hp hq

/-- There is no accumulation point of centers covered by the fixed pair of supports. -/
theorem no_accPt_binaryRimCenters (P : Paint) (a b : Label) (p : ℂ) :
    ¬ AccPt p (𝓟 (P.binaryRimCenters a b)) := by
  intro h
  have hp := (isClosed_iff_accPt.mp (P.isClosed_binaryRimCenters a b)) p h
  obtain ⟨q, hq, hqp⟩ := accPt_iff_nhds.mp h (ball p (1 / 20))
    (ball_mem_nhds p (by norm_num))
  exact (P.binary_rim_centers_separated hqp hq.2 hp).not_gt (mem_ball.mp hq.1)

/-- No sequence of distinct centers with unit rims contained in `F a ∪ F b`
can converge, for any fixed labels `a,b`. -/
theorem no_accumulating_binary_rim_centers (P : Paint) (a b : Label) {c : ℕ → ℂ}
    (hinj : Injective c) (hc : ∀ n, sphere (c n) 1 ⊆ P.F a ∪ P.F b) (p : ℂ) :
    ¬ Tendsto c atTop (𝓝 p) := by
  intro h
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp h (1 / 40) (by norm_num)).exists_forall_of_atTop
  have h₁ := hN N le_rfl
  have h₂ := hN (N + 1) (Nat.le_succ N)
  have hne : c N ≠ c (N + 1) := fun he ↦ Nat.ne_of_lt (Nat.lt_succ_self N) (hinj he)
  have hs := P.dist_gt_of_binary_rim_cover hne (hc N) (hc (N + 1))
  linarith [dist_triangle (c N) p (c (N + 1)), dist_comm p (c (N + 1))]

/-- Only finitely many centers in a compact patch can have the fixed binary rim cover. -/
theorem finite_binaryRimCenters_inter (P : Paint) (a b : Label) {K : Set ℂ}
    (hK : IsCompact K) : (K ∩ P.binaryRimCenters a b).Finite := by
  obtain ⟨T, hTsub, hT, hcover⟩ :=
    (hK.inter_right (P.isClosed_binaryRimCenters a b)).finite_cover_balls
      (show (0 : ℝ) < 1 / 20 by norm_num)
  refine hT.subset fun p hp ↦ ?_
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover hp)
  obtain ⟨hqT, hpball⟩ := mem_iUnion.mp hq
  have he : p = q := by
    by_contra hn
    exact (P.binary_rim_centers_separated hn hp.2 (hTsub hqT).2).not_gt (mem_ball.mp hpball)
  exact he.symm ▸ hqT

end HN.Paint
