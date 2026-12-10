import Submission.Sel.SharpTerminal

/-! A three-coloring of the mask of any lifted pure selector is impossible at an
isolated switch whose two indicated translates are off the boundary. No regularity
of the coloring and no nullness or finiteness assumption on the boundary is needed. -/
namespace HNSel
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Sharp

lemma no_three_normal {s : Pure} {b : Bool} (hs : Switch s 0 b) (h₁ : sharpKappa ∉ s.border)
    (h₂ : 2*sharpKappa ∉ s.border) (c : ℂ → Fin 3) : ¬ProperThree s.mask c := by
  intro hc
  have W : ∀ᶠ k : ℝ in 𝓝 0, ∀ i, 0<dot (mark i*inward k) (off i) := by
    apply eventually_all.mpr; intro i
    have H : Continuous (fun k => dot (mark i*inward k) (off i)) := by
      simp only [dot,inward,Complex.mul_re,Complex.mul_im]; fun_prop
    apply (H.tendsto 0).eventually (lt_mem_nhds ?_)
    have hi := mul_neg_of_pos_of_neg Rpos (geometry i).2
    simp only [dot,inward,Complex.mul_re,Complex.mul_im,mul_zero,sub_zero,zero_add] at hi ⊢; linarith
  obtain ⟨k,hk,C,hR⟩ := four_rays hs hc _ W
  have rays (i : Fin 3) := hR (mark i) (by fin_cases i <;> tri_index <;> simp)
  have per (i : Fin 3) : ∃ e : ℝ, e ≠ 0 ∧ ∀ᶠ z in 𝓝 (X i), 0<e*gap (mark i) z →
      z ∈ s.mask ∧ ∃ q ∈ s.mask, c q=C ∧ ‖z-q‖=1 := by
    obtain ⟨e,he,hM⟩ := one_circle_choice (a_switch hs i) (good_d h₁ h₂ i) (by rw [ph_a,ph_d]; exact (geometry i).1)
    rw [ph_sum,ph_a] at hM
    have hN : ∀ᶠ z in 𝓝 (mark i+off i), 0<e*gap (mark i) z → ∃ q ∈ s.mask, c q=C ∧ ‖z-q‖=1 := by
      rcases lt_or_gt_of_ne he with h|h
      · exact ray_neighbor (off_unit i) (rays i).1 (mul_pos_of_neg_of_neg h (geometry i).2)
      · exact ray_neighbor (off_unit i) (rays i).2 (mul_pos h (hk i))
    rw [show mark i+off i=X i by dsimp [off]; abel] at hN
    exact ⟨e,he,by filter_upwards [hM,hN] with z h h' hz using ⟨interior_subset (h hz),h' hz⟩⟩
  choose e he hU using per
  obtain ⟨V,w,hV⟩ := velocities e
  let pose (t : ℝ) (z : ℂ) := 1+(t:ℂ)*V+phase (t*w)*(z-1)
  have hz (z : ℂ) : pose 0 z=z := by simp [pose]
  have hder (z : ℂ) : HasDerivAt (fun t => pose t z) (V+(w:ℂ)*Complex.I*(z-1)) 0 := by
    have h := ((ph_strict (0*w)).hasDerivAt.scomp 0 ((hasDerivAt_id (0:ℝ)).mul_const w)).mul_const (z-1)
    simpa [pose,Complex.real_smul,Pi.add_def] using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const V |>.const_add 1).add h
  have hpos (i : Fin 3) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<e i*gap (mark i) (pose t (X i)) := by
    apply right_pos ((gap_deriv (hder _) _).const_mul (e i))
    · rw [hz]; change e i*(Complex.normSq (off i)-1)=0; simp [off_unit]
    · rw [hz]; change 0<e i*(2*dot _ (off i)); rw [hV]; nlinarith [sq_pos_of_ne_zero (he i)]
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, pose t (X i) ∈ s.mask ∧ ∃ q ∈ s.mask, c q=C ∧ ‖pose t (X i)-q‖=1 := by
    apply eventually_all.mpr; intro i
    have H : Tendsto (fun t => pose t (X i)) (𝓝 0) (𝓝 (X i)) := by simpa only [hz] using (hder (X i)).continuousAt.tendsto
    filter_upwards [(H.eventually (hU i)).filter_mono nhdsWithin_le_nhds,hpos i] with t ht hh using ht hh
  obtain ⟨t,ht⟩ := hf.exists
  let col (i : Fin 3) := c (pose t (X i))
  have notC (i : Fin 3) : col i ≠ C := by obtain ⟨q,hq,hc',hedge⟩ := (ht i).2; exact hc' ▸ hc (ht i).1 hq hedge
  have pair (i j : Fin 3) (hi : i≠j) : col i ≠ col j := by
    apply hc (ht i).1 (ht j).1
    rw [show pose t (X i)-pose t (X j)=phase (t*w)*(X i-X j) by unfold pose; ring,norm_mul,ph_norm,one_mul,triangle_edges i j hi]
  have h01 := pair 0 1 (by decide); have h02 := pair 0 2 (by decide); have h12 := pair 1 2 (by decide)
  have := notC 0; have := notC 1; have := notC 2; omega

end Sharp
open Sharp

/-- Sharp/isolated switch theorem. The constant is definitionally half the argument of
`5 + i√11`. The graph has all unit edges and the conclusion holds for any coloring. -/
theorem no_three_sharp (s : Pure) (x : ℝ) (hx : x ∈ s.border)
    (hi : ∃ r > 0, ∀ y ∈ Metric.ball x r, y ∈ s.border → y=x)
    (h1 : x+sharpKappa ∉ s.border) (h2 : x+2*sharpKappa ∉ s.border)
    (c : ℂ → Fin 3) : ¬ProperThree s.mask c := by
  let u := shifted s x
  have hx' : (0:ℝ) ∈ u.border := by simpa only [u,shifted_border,add_zero] using hx
  have hi' : ∃ r > 0, ∀ y ∈ Metric.ball 0 r, y ∈ u.border → y=0 := by
    obtain ⟨r,hr,h⟩ := hi; refine ⟨r,hr,fun y hy hb => ?_⟩
    have hdist : dist (x+y) x = dist y 0 := by simp [Real.dist_eq]
    have H := h (x+y) (by rwa [mem_ball,hdist]) hb; linarith
  obtain ⟨b,hS⟩ := switch_of_isolated hx' hi'
  intro hc
  apply no_three_normal hS h1 h2 (fun z => c (phase x*z))
  intro z hz q hq hd; apply hc (shifted_mem hz) (shifted_mem hq)
  rw [← mul_sub,norm_mul,ph_norm,one_mul,hd]

end
end HNSel
