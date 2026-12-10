import Mathlib

/-! Planar Jung bound. No compactness or attainment of the diameter of the input
is needed: Helly is applied to the *candidate-center disks*. -/
namespace HNSix.Jung
open Real EuclideanGeometry Metric Set
open scoped EuclideanGeometry

private lemma tripleAtAngle {a b c : ℂ} {D : ℝ} (hac : dist a c ≤ D)
    (hl : π / 3 ≤ ∠ a b c) :
    ∃ o : ℂ, dist a o ≤ D / √3 ∧ dist b o ≤ D / √3 ∧ dist c o ≤ D / √3 := by
  have h3 : 0 < √(3:ℝ) := by positivity
  by_cases ho : π / 2 ≤ ∠ a b c
  · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le ho
        (by linarith [angle_le_pi a b c, Real.pi_pos])
    have hcos := law_cos a b c
    have hmed := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq b a c
    rw [dist_comm b a, dist_comm b c] at hmed
    have hm : dist b (midpoint ℝ a c) ≤ dist a c / 2 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2 * dist a b * dist c b by positivity) hc, dist_nonneg (x := a) (y := c)]
    have hr : dist a c / 2 ≤ D / √3 := by
      apply (le_div_iff₀ h3).2
      have hs : √(3:ℝ) ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
      nlinarith [mul_le_mul_of_nonneg_left hs (dist_nonneg (x := a) (y := c))]
    refine ⟨midpoint ℝ a c, ?_, hm.trans hr, ?_⟩ <;>
      simpa [dist_left_midpoint, dist_right_midpoint, div_eq_inv_mul] using hr
  · have hn : ¬ Collinear ℝ ({a,b,c} : Set ℂ) := by
      rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
      rintro (rfl | rfl | h | h)
      · exact ho (angle_self_left _ _).ge
      · exact ho (angle_self_right _ _).ge
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    let t : Affine.Triangle ℝ ℂ := ⟨![a,b,c], affineIndependent_iff_not_collinear_set.2 hn⟩
    have hs : √3 / 2 ≤ Real.sin (∠ a b c) := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_not_ge ho) hl
    have hlaw : dist a c / Real.sin (∠ a b c) = 2 * t.circumradius :=
      t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by decide)
    have hd := (div_eq_iff (show Real.sin (∠ a b c) ≠ 0 by linarith)).mp hlaw
    have hr : t.circumradius ≤ D / √3 := (le_div_iff₀ h3).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hs t.circumradius_nonneg])
    exact ⟨_, (t.dist_circumcenter_eq_circumradius 0).trans_le hr,
      (t.dist_circumcenter_eq_circumradius 1).trans_le hr,
      (t.dist_circumcenter_eq_circumradius 2).trans_le hr⟩

/-- Three points, including collinear or coincident ones. -/
theorem triple {a b c : ℂ} {D : ℝ} (hab : dist a b ≤ D) (hbc : dist b c ≤ D)
    (hca : dist c a ≤ D) :
    ∃ o : ℂ, dist a o ≤ D / √3 ∧ dist b o ≤ D / √3 ∧ dist c o ≤ D / √3 := by
  have hor : π / 3 ≤ ∠ a b c ∨ π / 3 ≤ ∠ b c a ∨ π / 3 ≤ ∠ c a b := by
    by_cases h : b = a
    · subst b; left; rw [angle_self_left]; linarith [Real.pi_pos]
    · by_contra! hh; linarith [angle_add_angle_add_angle_eq_pi c h]
  rcases hor with h | h | h
  · exact tripleAtAngle ((dist_comm a c) ▸ hca) h
  · obtain ⟨o,hb,hc,ha⟩ := tripleAtAngle ((dist_comm b a) ▸ hab) h
    exact ⟨o,ha,hb,hc⟩
  · obtain ⟨o,hc,ha,hb⟩ := tripleAtAngle ((dist_comm c b) ▸ hbc) h
    exact ⟨o,ha,hb,hc⟩

/-- Sharp enclosing radius for an arbitrary planar set of pairwise distances at most `D`. -/
theorem enclosing {s : Set ℂ} {D : ℝ} (hd : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ D) :
    ∃ o : ℂ, s ⊆ closedBall o (D / √3) := by
  classical
  let F (a : s) := closedBall (a : ℂ) (D / √3)
  have three (a b c : s) := triple (hd _ a.2 _ b.2) (hd _ b.2 _ c.2) (hd _ c.2 _ a.2)
  obtain ⟨o, ho⟩ := Convex.helly_theorem_compact' (F := F) (𝕜 := ℝ)
      (fun _ => convex_closedBall _ _) (fun _ => isCompact_closedBall _ _) (by
    intro I hI
    rw [Complex.finrank_real_complex] at hI
    have : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
    rcases this with h | h | h | h
    · simp [Finset.card_eq_zero.mp h]
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
      obtain ⟨p,ha,-,-⟩ := three a a a
      exact ⟨p, by simpa [F, mem_closedBall, dist_comm p] using ha⟩
    · obtain ⟨a,b,-,rfl⟩ := Finset.card_eq_two.mp h
      obtain ⟨p,ha,hb,-⟩ := three a b b
      exact ⟨p, by simpa [F, mem_closedBall, dist_comm p] using And.intro ha hb⟩
    · obtain ⟨a,b,c,-,-,-,rfl⟩ := Finset.card_eq_three.mp h
      obtain ⟨p,ha,hb,hc⟩ := three a b c
      exact ⟨p, by simpa [F, mem_closedBall, dist_comm p] using And.intro ha ⟨hb,hc⟩⟩)
  refine ⟨o, fun a ha => ?_⟩
  rw [mem_closedBall, dist_comm]
  exact mem_iInter.mp ho (⟨a,ha⟩ : s)

/-- `Metric.diam` is real-valued, so its formulation needs boundedness. -/
theorem enclosing_of_diam {s : Set ℂ} (hs : Bornology.IsBounded s) {η : ℝ}
    (h : diam s ≤ 1 + η) : ∃ o : ℂ, s ⊆ closedBall o ((1 + η) / √3) :=
  enclosing (fun _ ha _ hb => (dist_le_diam_of_mem hs ha hb).trans h)

lemma radius_lt_578 {η : ℝ} (h : η ≤ 1 / 1000) : (1 + η) / √3 < 0.578 := by
  apply (div_lt_iff₀ (by positivity)).2
  have : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- Choose one representative per cluster, once for all edges. Membership of both
marks in both endpoint clusters transfers the enclosure to the two required lenses. -/
theorem representatives {V : Type*} (G : SimpleGraph V) {K : V → Set ℂ} {x : ℂ} {η : ℝ}
    (hη : η ≤ 1 / 1000) (hd : ∀ i, ∀ a ∈ K i, ∀ b ∈ K i, dist a b ≤ 1 + η)
    (hx : ∀ i, x ∈ K i) (he : ∀ {i j}, G.Adj i j → ∃ y, dist x y = 1 ∧ y ∈ K i ∩ K j) :
    ∃ p : V → ℂ, (∀ i, K i ⊆ closedBall (p i) ((1+η)/√3)) ∧ (∀ i, dist (p i) x ≤ 0.578) ∧
      ∀ {i j}, G.Adj i j → ∃ y, dist x y = 1 ∧ dist (p i) y ≤ 0.578 ∧ dist (p j) y ≤ 0.578 := by
  choose p hp using fun i => enclosing (hd i)
  have bound i z (hz : z ∈ K i) : dist (p i) z ≤ 0.578 := by
    rw [dist_comm]; exact (mem_closedBall.mp (hp i hz)).trans (radius_lt_578 hη).le
  refine ⟨p, hp, fun i => bound i x (hx i), fun {i j} hij => ?_⟩
  obtain ⟨y,hy,hi,hj⟩ := he hij
  exact ⟨y,hy,bound i y hi,bound j y hj⟩

end HNSix.Jung
