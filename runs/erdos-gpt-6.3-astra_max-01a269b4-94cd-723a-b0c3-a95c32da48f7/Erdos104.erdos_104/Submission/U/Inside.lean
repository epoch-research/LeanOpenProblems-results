import Submission.U.Motion

noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {x : Source h z} {k' : ℝ}

private lemma inner_intercept (hh : EquippedLab h C) {j : R} {y : Vec ι}
    (hy : h.Supp z j y) {p : Pt} (hp : ‖p‖ < radius a) : |p.2 - y h.m*p.1| < 1 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hp
  have hr : (a.K+4)*radius a = 1 := mul_inv_cancel₀ (by linarith [a.hk])
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  linarith only [hr, hp.2, P.radius_pos a, mul_le_mul (Lab.pole hh hy).2 hp.1.le
    (abs_nonneg _) (zero_le_one.trans a.hk)]

lemma Motion.inner (ht : 0 < τ) (hs : Sane h z) (g : Motion x k')
    (ho : ∃ (w : Crop z) (f : Pay), N.Shows g.Q w f)
    (hv : ∀ {j y b u}, h.Supp z j y → N.Spot h g.Q (y,b,u) → |b| < 1 → Spec a.s x.T k' j (y h.m) b u) :
    k' = 0 ∧ ∃ A r, Free h.m (loci h) A ∧ 0 < r ∧ Inner h g.Q A r := by
  obtain ⟨w,f,ho⟩ := ho
  obtain ⟨v,hvct,hvisit⟩ := U.field ht hs ho
  have hr := P.radius_pos a
  -- On the half-radius ball a spot evaluates without any cutoff.
  have he {y : Vec ι} {b : ℝ} {u : Code} (hu : N.Spot h g.Q (y,b,u))
      (q : Pt) (hq : ‖q‖ < radius a / 2) (hb : q.2 - y h.m*q.1 = b) :
      v q ⬝ᵥ y = ev u q.1 := by
    have hd : 2*‖q‖ / radius a ≤ 1 := (div_le_iff₀ hr).mpr (by linarith only [hq])
    have hc : fade a q = 1 := min_eq_left
      (le_max_of_le_right (by linarith only [hd] : 1 ≤ 2 - 2*‖q‖ / radius a))
    have hqv : N.Visit h g.Q y q (g.Q.ev u q) := ⟨u,by rwa [hb],rfl⟩
    rw [← ((hvisit q hq y _).mp hqv).2, g.eval, hc, one_mul]
  have hch : J.Chord a.s x.T k' h.m (loci h) (radius a / 2) v := by
    intro t ht' j hj p hp d hp₁ hp₂
    have hy := hs.thick t ht' j
    have hb := inner_intercept hs.eq hy (hp.trans (half_lt_self hr))
    obtain ⟨u,hu⟩ := N.spot_cover hs.eq g.Q hy (p.2 - t j h.m*p.1)
    -- The three points of the chord have the same intercept, hence use one code.
    have hdiff := hv hy hu hb hj p.1 d
    rw [show t j h.m*p.1 + (p.2 - t j h.m*p.1) = p.2 by ring] at hdiff
    rw [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      he hu _ hp₁ (by simp [dir]; ring), he hu _ hp rfl, he hu _ hp₂ (by simp [dir]; ring)]
    simpa only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, dir, smul_eq_mul, mul_one] using hdiff
  obtain ⟨hk,A,hA,hpoly⟩ := J.rigid (I.pencils ht hs) (half_pos hr) a.hs x.allowed hvct hch
  rw [show radius a / 2 / 2 = innerBall a by unfold innerBall; ring] at hpoly
  refine ⟨hk,A,innerBall a,hA,by unfold innerBall; positivity,?_⟩
  intro y b u hu hb
  obtain ⟨j,hj⟩ := ((N.spot_bound hs.eq g.Q).choose_spec.2 _ hu).2
  obtain ⟨t,ht',hjt⟩ := I.covers ht hs j y hj
  -- The line meets the inner ball on an open interval about X = 0.
  let q := fun X : ℝ => (X,y h.m*X+b)
  have hq : Continuous q := by unfold q; fun_prop
  have h₀ : ‖q 0‖ < innerBall a := by simpa [q, Prod.norm_def] using hb
  have hnear : ∀ᶠ X in 𝓝 (0:ℝ), ‖q X‖ < innerBall a :=
    (hq.norm.tendsto 0).eventually (gt_mem_nhds h₀)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  suffices ev u = fun X => affine h.m A y b (q X) from fun X => congrFun this X
  refine U.code_interval (ev_poly u) (poly_affine h.m A y b) (x := 0) hδ ?_
  intro X hX
  have hp := hsmall (show dist X 0 < δ by rwa [Real.dist_eq])
  have hb' : (q X).2 - y h.m*(q X).1 = b := add_sub_cancel_left _ _
  have ha := J.affine_poly hA ht' j (q X)
  rw [hjt, hb'] at ha
  have hp' : ‖q X‖ < radius a / 2 := hp.trans (by unfold innerBall; linarith only [hr])
  rw [ha, ← hpoly _ hp]
  exact (he hu _ hp' hb').symm

end Erdos104.U
