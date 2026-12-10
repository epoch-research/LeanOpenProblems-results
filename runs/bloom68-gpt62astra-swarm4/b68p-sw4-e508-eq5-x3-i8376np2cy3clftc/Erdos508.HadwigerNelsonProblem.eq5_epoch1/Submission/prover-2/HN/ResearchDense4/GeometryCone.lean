import Submission.HN.ResearchDense4.GeometryCircle

/-! Explicit witnesses near a shrinking chord, and strict crossing of a straight segment.
These statements are purely Euclidean, independent of any chart. -/
namespace HN4
open Set Filter
open scoped Topology
noncomputable section

/-- Unnormalized real scalar product in plane coordinates. -/
def planeDot (u v : Plane) : ℝ := u.re*v.re + u.im*v.im

theorem not_orthogonal_to_both {u v w : Plane} (huv : planeCross u v ≠ 0) (hw : w ≠ 0) :
    planeDot u w ≠ 0 ∨ planeDot v w ≠ 0 := by
  have h := nonparallel_at_least_one huv (mul_ne_zero hw Complex.I_ne_zero)
  simpa [planeDot,planeCross,Complex.mul_im,Complex.mul_re] using h

/-- Arbitrarily close to a unit vector there is a nonparallel unit vector. -/
theorem exists_nearby_unit_nonparallel {u : Plane} (hu : ‖u‖ = 1)
    {N : Set Plane} (hN : N ∈ 𝓝 u) : ∃ v ∈ N, ‖v‖ = 1 ∧ planeCross u v ≠ 0 := by
  have h0 : dist 0 u = 1 := by simpa using hu
  obtain ⟨v,hv,h0v,hne,hlt⟩ := unit_neighbor_perturb h0 hN
  refine ⟨v,hv,by simpa using h0v,?_⟩
  intro he
  apply unit_triangle_transverse h0 h0v hne hlt
  rw [Complex.div_im, ← sub_div]
  suffices he' : (0-u).im * (v-u).re - (0-u).re * (v-u).im = 0 by rw [he',zero_div]
  simp only [zero_sub,Complex.neg_im,Complex.neg_re,Complex.sub_re,Complex.sub_im]
  unfold planeCross at he; linear_combination he

private def chordCoord (t : ℝ) : Plane := ⟨t/2, -Real.sqrt (1-(t/2)^2)⟩
private lemma continuous_chordCoord : Continuous chordCoord := by
  unfold chordCoord; simp only [Complex.mk_eq_add_mul_I]; fun_prop
private lemma chordCoord_zero : chordCoord 0 = -Complex.I := by
  simp [chordCoord,Complex.mk_eq_add_mul_I]
private lemma chordCoord_norms {t : ℝ} (ht : |t| < 2) :
    ‖chordCoord t‖ = 1 ∧ ‖chordCoord t - (t:ℂ)‖ = 1 := by
  have h : 0 ≤ 1-(t/2)^2 := by
    obtain ⟨ha,hb⟩ := abs_lt.mp ht
    nlinarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  · simp [Complex.sq_norm,chordCoord,Complex.normSq_mk,← sq,Real.sq_sqrt h]
  · simp only [Complex.sq_norm,chordCoord,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    nlinarith only [Real.sq_sqrt h]

/-- A small chord with direction near `I*u` has a unit-circle intersection near `p+u`,
even though the limiting chord has length zero. The signed parameter `t` covers both
halves of the cone. The distinctness and `<2` conclusions also give transversality. -/
theorem near_tangent_chord_witness {p u : Plane} {N : Set Plane} (hN : N ∈ 𝓝 (p+u)) :
    ∃ δ > (0:ℝ), ∀ {x w : Plane} {t : ℝ}, dist x p < δ → |t| < δ →
      dist w (Complex.I*u) < δ → ‖w‖ = 1 → t ≠ 0 →
      ∃ s ∈ N, dist s x = 1 ∧ dist s (x + (t:ℂ)*w) = 1 ∧
        x ≠ x + (t:ℂ)*w ∧ dist x (x + (t:ℂ)*w) < 2 := by
  let g (c : Plane × ℝ × Plane) := c.1 + c.2.2*chordCoord c.2.1
  have hg : Continuous g := continuous_fst.add
    ((continuous_snd.comp continuous_snd).mul (continuous_chordCoord.comp (continuous_fst.comp continuous_snd)))
  let base : Plane × ℝ × Plane := (p,0,Complex.I*u)
  have h₀ : g base = p+u := by
    change p+(Complex.I*u)*chordCoord 0 = _
    rw [chordCoord_zero,show (Complex.I*u)* -Complex.I = -(Complex.I^2)*u by ring,Complex.I_sq]; ring
  rw [← h₀] at hN
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hg.continuousAt.preimage_mem_nhds hN)
  refine ⟨min ε 2,lt_min hε (by norm_num),?_⟩
  intro x w t hx ht hw hn hne
  have ht' : |t| < 2 := ht.trans_le (min_le_right ..)
  have hdist : dist (x,t,w) base < ε := by
    simp only [base,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨hx.trans_le (min_le_left ..),ht.trans_le (min_le_left ..),hw.trans_le (min_le_left ..)⟩
  have hwz : w ≠ 0 := fun e => by simp [e] at hn
  have hf : dist x (x+(t:ℂ)*w) = |t| := by
    rw [dist_comm,Complex.dist_eq,add_sub_cancel_left,norm_mul,Complex.norm_real,hn,
      mul_one,Real.norm_eq_abs]
  obtain ⟨h0,h1⟩ := chordCoord_norms ht'
  refine ⟨g (x,t,w),hball (Metric.mem_ball.mpr hdist),?_,?_,?_,hf.trans_lt ht'⟩
  · change dist (x+w*chordCoord t) x = 1
    rw [Complex.dist_eq,add_sub_cancel_left,norm_mul,h0,hn,one_mul]
  · change dist (x+w*chordCoord t) (x+(t:ℂ)*w) = 1
    rw [Complex.dist_eq,show (x+w*chordCoord t)-(x+(t:ℂ)*w) = w*(chordCoord t-(t:ℂ)) by ring,
      norm_mul,hn,h1,one_mul]
  · apply dist_ne_zero.mp
    rwa [hf,abs_ne_zero]

/-- Nonorthogonal crossing of a straight line through one point of the unit circle. -/
theorem line_straddles_unit {z p v : Plane} (hpz : dist z p = 1) (hdot : planeDot v (p-z) ≠ 0) :
    (∃ᶠ t : ℝ in 𝓝 0, dist z (p+(t:ℂ)*v) < 1) ∧
      (∃ᶠ t : ℝ in 𝓝 0, 1 < dist z (p+(t:ℂ)*v)) := by
  let g (t : ℝ) := 2*planeDot v (p-z) + t*Complex.normSq v
  have hc : Continuous g := by unfold g; fun_prop
  have h0 : g 0 ≠ 0 := by simp [g,hdot]
  have hsq (t : ℝ) : dist z (p+(t:ℂ)*v) ^ 2 = 1+t*g t := by
    have hbase := congrArg (·^2) hpz
    rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply] at hbase
    simp only [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,g,planeDot,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at hbase ⊢
    linear_combination hbase
  have hang {t : ℝ} (hs : t*g t < 0) : dist z (p+(t:ℂ)*v) < 1 :=
    (sq_lt_one_iff₀ dist_nonneg).mp (by linarith only [hs,hsq t])
  have hwide {t : ℝ} (hs : 0 < t*g t) : 1 < dist z (p+(t:ℂ)*v) :=
    (one_lt_sq_iff₀ dist_nonneg).mp (by linarith only [hs,hsq t])
  rcases lt_or_gt_of_ne h0 with h | h
  · have he : ∀ᶠ t in 𝓝 0, g t < 0 := hc.continuousAt.tendsto.eventually (eventually_lt_nhds h)
    exact ⟨((frequently_gt_nhds 0).and_eventually he).mono fun _ ⟨h₁,h₂⟩ =>
        hang (mul_neg_of_pos_of_neg h₁ h₂),
      ((frequently_lt_nhds 0).and_eventually he).mono fun _ ⟨h₁,h₂⟩ =>
        hwide (mul_pos_of_neg_of_neg h₁ h₂)⟩
  · have he : ∀ᶠ t in 𝓝 0, 0 < g t := hc.continuousAt.tendsto.eventually (eventually_gt_nhds h)
    exact ⟨((frequently_lt_nhds 0).and_eventually he).mono fun _ ⟨h₁,h₂⟩ =>
        hang (mul_neg_of_neg_of_pos h₁ h₂),
      ((frequently_gt_nhds 0).and_eventually he).mono fun _ ⟨h₁,h₂⟩ =>
        hwide (mul_pos h₁ h₂)⟩

/-- A punctured double cone, parametrized by signed radius times a unit direction close
to its axis. The same parameter bounds its angular aperture and radial extent. -/
def puncturedDoubleCone (p v : Plane) (δ : ℝ) : Set Plane :=
  {z | ∃ (t : ℝ) (w : Plane), t ≠ 0 ∧ |t| < δ ∧ ‖w‖ = 1 ∧ dist w v < δ ∧ z = p+(t:ℂ)*w}

theorem puncturedDoubleCone_mono {p v : Plane} {r s : ℝ} (h : r ≤ s) :
    puncturedDoubleCone p v r ⊆ puncturedDoubleCone p v s := by
  rintro z ⟨t,w,h0,ht,hw,hv,rfl⟩
  exact ⟨t,w,h0,ht.trans_le h,hw,hv.trans_le h,rfl⟩

theorem puncturedDoubleCone_subset_ball {p v : Plane} {δ : ℝ} :
    puncturedDoubleCone p v δ ⊆ Metric.ball p δ := by
  rintro z ⟨t,w,_,ht,hw,_,rfl⟩
  simpa [Metric.mem_ball,Complex.dist_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,hw] using ht

@[simp] theorem puncturedDoubleCone_neg (p v : Plane) (δ : ℝ) :
    puncturedDoubleCone p (-v) δ = puncturedDoubleCone p v δ := by
  have h (u : Plane) : puncturedDoubleCone p (-u) δ ⊆ puncturedDoubleCone p u δ := by
    rintro z ⟨t,w,h0,ht,hw,hd,rfl⟩
    refine ⟨-t,-w,neg_ne_zero.mpr h0,by simpa using ht,by simpa using hw,?_,by simp⟩
    simpa only [← dist_neg_neg w (-u),neg_neg] using hd
  exact subset_antisymm (h v) (by simpa using h (-v))

end
end HN4
