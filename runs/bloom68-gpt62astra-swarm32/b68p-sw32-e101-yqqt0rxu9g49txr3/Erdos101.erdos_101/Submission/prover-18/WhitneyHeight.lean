import Submission.WhitneyAssembly

/-! Turn the area-smallness of a Lipschitz height majorant into the net, large-disk,
and uniform-height conditions of `finite_patch`. -/

namespace E101WhitneyAssembly
noncomputable section
open Set Metric MeasureTheory E101Whitney Erdos101.ConeLens
open scoped InnerProductSpace NNReal

/-- Finite regular patch using only a Lipschitz majorant of the rank distance to the
true marks and one area bound. Constants `η,θ` depend on the lower angle `δ` alone. -/
theorem height_patch (δ : ℝ) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ η > (0:ℝ), ∃ θ > (0:ℝ),
      ∀ {D G : Set Plane} {f F : Plane → Plane} {k t K hmin : ℝ} {z : Plane} (h : Plane → ℝ),
      IsClosed G → G.Nonempty → G ⊆ D → closedBall z (8*t) ⊆ D → InjOn f G → AngleOn D G f δ k →
      (∀ w, ∀ a ∈ G, 0 ≤ ⟪w-f a,F w-a⟫_ℝ) →
      0 < t → 0 ≤ K → 2*K ≤ t → 0 < hmin → k ≤ η*(hmin/8) →
      (∀ x, hmin ≤ h x) → LipschitzWith (1/2 : ℝ≥0) h →
      (∀ x ∈ closedBall z (32*t), (100/η)*infDist x G ≤ h x) →
      volume.real (ball z (34*t) ∩ {x | K < h x}) ≤ (θ^2*t^2)*Real.pi →
      ∃ (o : Plane) (H : ℝ), 0 < H ∧ ∃ Q : Finset Plane,
        (Q : Set Plane) ⊆ G ∩ closedBall z (9*t) ∧ θ^2*t^2 ≤ (2*K)^2*Q.card ∧
        (∀ q ∈ Q, f q ∈ ball o H) ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (θ*H*hmin)/t ≤ dist (f a) (f b)) := by
  obtain ⟨η,hη,_,s,hs,main⟩ := finite_patch δ hδ h₁
  let θ := min s (1/2)
  have hθ : 0<θ := lt_min hs (by norm_num)
  have θs : θ ≤ s := min_le_left ..
  have θ1 : θ ≤ 1/2 := min_le_right ..
  refine ⟨η,hη,θ,hθ,?_⟩
  intro D G f F k t K hmin z h hcl ne gD sD inj ang mon ht hK hKt hm hk floor lip major small
  let bad := ball z (34*t) ∩ {x | K<h x}
  have fin : volume bad ≠ ⊤ := measure_ne_top_of_subset (s:=ball z (34*t)) inter_subset_left
    (isBounded_ball.measure_lt_top.ne)
  have hL (a b : Plane) : h a - h b ≤ dist a b / 2 := by
    have e := lip.dist_le_mul a b
    simp only [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at e
    linarith only [(le_abs_self _).trans e]
  have hiHt {i} (hi : i ∈ closedBall z (32*t)) : h i ≤ t := by
    by_contra! hn
    have bi : ball i t ⊆ bad := by
      intro y hy
      have hy' := mem_ball.mp hy
      have hi' := mem_closedBall.mp hi
      refine ⟨mem_ball.mpr ?_,?_⟩
      · linarith only [dist_triangle y i z,hy',hi',ht]
      · have := hL i y; rw [dist_comm i y] at this
        change K < h y; linarith only [hn,this,hy',hKt]
    have b := (measureReal_mono (μ:=volume) bi fin).trans small
    rw [area_ball _ _ ht.le] at b
    have aux := le_of_mul_le_mul_right b Real.pi_pos
    have bb : 1 ≤ θ^2 := le_of_mul_le_mul_right (by simpa only [one_mul] using aux : 1*t^2 ≤ θ^2*t^2) (sq_pos_of_pos ht)
    nlinarith [mul_nonneg (show 0≤1/2-θ by linarith) (show 0≤1/2+θ by linarith)]
  have near {x} (hx : x ∈ closedBall z (32*t)) : ∃ p∈G, ‖x-p‖ ≤ η*(h x/100) := by
    obtain ⟨p,hg,hp⟩ := hcl.exists_infDist_eq_dist ne x
    refine ⟨p,hg,?_⟩
    rw [← dist_eq_norm,←hp]
    have e := mul_le_mul_of_nonneg_left (major x hx) hη.le
    field_simp [hη.ne'] at e
    linarith only [e]
  have pos (x) : 0 < h x := hm.trans_le (floor x)
  have sub : closedBall z (8*t) ⊆ closedBall z (32*t) := closedBall_subset_closedBall (by linarith)
  have net : Net G z (32*t) (η*t) := by
    intro x hx
    have hx' : x ∈ closedBall z (32*t) := by simpa only [mem_closedBall,dist_eq_norm] using hx
    obtain ⟨p,pg,hp⟩ := near hx'
    exact ⟨p,pg,hp.trans (mul_le_mul_of_nonneg_left (by linarith only [hiHt hx',ht]) hη.le)⟩
  have loc {i} (hi : i∈closedBall z (8*t)) : Net G i (8*h i) (η*(h i/8)) := by
    intro x hx
    rw [←dist_eq_norm] at hx
    have hx' : x ∈ closedBall z (32*t) := mem_closedBall.mpr (by
      linarith only [dist_triangle x i z,mem_closedBall.mp hi,hiHt (sub hi),hx,ht])
    obtain ⟨p,pg,hp⟩ := near hx'
    exact ⟨p,pg,hp.trans (mul_le_mul_of_nonneg_left (by linarith only [hL x i,hx,pos i]) hη.le)⟩
  have large (i) (hi : i∈closedBall z (8*t)) (hk : 2*K < h i) : ball i (h i) ⊆ bad := by
    intro y hy
    have hy' := mem_ball.mp hy
    refine ⟨mem_ball.mpr ?_,?_⟩
    · linarith only [dist_triangle y i z,mem_closedBall.mp hi,hiHt (sub hi),hy',ht]
    · have := hL i y; rw [dist_comm i y] at this
      change K<h y; linarith only [hk,this,hy']
  have ss : θ^2*t^2 ≤ s^2*t^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ.le θs 2) (sq_nonneg t)
  obtain ⟨o,H,hH,Q,hQ,nQ,ballQ,distQ⟩ := main h gD sD inj ang mon ht (mul_nonneg (by norm_num) hK) hm hk
    (fun i hi ↦ ⟨floor i,hiHt (sub hi)⟩) net (fun _ ↦ loc) fin large
    (small.trans (mul_le_mul_of_nonneg_right ss Real.pi_pos.le))
  refine ⟨o,H,hH,Q,hQ,ss.trans nQ,ballQ,fun a ha b hb ne ↦ le_trans ?_ (distQ a ha b hb ne)⟩
  gcongr

end
end E101WhitneyAssembly
