import Submission.RootDef

/-! # Transporting the shell gain to a rectangle of initial primes -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

/-- The transport scale is eventually below the uniform lower bound on `log (width X R S)`. -/
private lemma face_scale (E B : ℝ) : ∀ᶠ X : ℝ in atTop,
    E * (2*B*log (log X)) ≤ 0.4 * log X := by
  have h : ∀ᶠ t : ℝ in atTop, E * (2*B) * (log t / t) ≤ 0.4 :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (E * (2*B))).eventually_le_const
      (by norm_num)
  filter_upwards [tendsto_log_atTop.eventually h,
    tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with X hX hpos
  rw [← mul_div_assoc] at hX
  rw [← mul_assoc]
  exact (div_le_iff₀ hpos).mp hX

/-- Restoring the two prime densities costs a factor of four in the leading constant. -/
private lemma face_bound {X R S J c δ A : ℝ} (h : Layout X R S) (he : 0 ≤ log (log X))
    (hJ : 0 ≤ J) (hA : 4*J ≤ c*δ*A) :
    (J * X * log (log X) / (log X)^2) * (block R).card / R * (block S).card / S ≤
      c * (δ*A*log (log X) * (block R).card * (block S).card) * width X R S /
        (log (width X R S))^2 := by
  let W := log (log X) * (block R).card * (block S).card * width X R S
  have hW : 0 ≤ W := by
    have hw := h.hy
    unfold W
    positivity
  have hy := h.hlive.pos
  calc
    _ = 4*J * W / (log X)^2 := by unfold W width; ring
    _ ≤ 4*J * W / (log (width X R S))^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hy.le h.hhi 2)
    _ ≤ c*δ*A * W / (log (width X R S))^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA hW) (sq_nonneg _)
    _ = _ := by unfold W; ring

/-- Choose the shell gain before fixing the scale, then apply `Route` to the
common subtree rooted at each admissible rectangle. -/
theorem face (hl : LayoutLaw) (hc : Common) (hs : Shell) (hr : Route) : Face := by
  obtain ⟨D, E, c, hD, _, hc0, hroute⟩ := hr
  obtain ⟨δ, hδ, hshell⟩ := hs
  intro K J hK hJ
  obtain ⟨A, hA, hAJ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (eventually_ge_atTop (4*J / (c*δ)))).exists
  have hbig : 4*J ≤ c*δ*A := (div_le_iff₀' (mul_pos hc0 hδ)).mp hAJ
  obtain ⟨B, hB, hsB⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hshell A D K hA hD hK)).exists
  have he : Tendsto (fun X : ℝ ↦ log (log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hL : Tendsto (fun X : ℝ ↦ 2*B*log (log X)) atTop atTop :=
    he.const_mul_atTop (by positivity)
  filter_upwards [hl, hsB, he.eventually_ge_atTop 0, hL.eventually_ge_atTop (2*K),
    face_scale E B, hL.eventually hroute] with X hlX hsX he0 hLK hscale hrX
  intro a G hG R S hR hS hRl hRu hSl hSu
  have h := hlX R S hR hS hRl hRu hSl hSu
  have hcarry := hc X R S K (2*B*log (log X)) a G h hG hLK
  have hband := hsX R S h a G hG
  have hA0 := zero_lt_one.trans_le hA
  have hroot := hrX _ _ _ _ h.hy h.hlive h.hcut (hscale.trans h.hlo)
    hcarry (by positivity) hband
  rw [rect_root] at hroot
  exact (face_bound h he0 (zero_le_one.trans hJ) hbig).trans hroot

end E970.Tree
