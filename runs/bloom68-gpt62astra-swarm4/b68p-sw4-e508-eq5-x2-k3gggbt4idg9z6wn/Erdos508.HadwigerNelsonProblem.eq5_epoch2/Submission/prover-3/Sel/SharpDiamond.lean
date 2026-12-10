import Submission.Sel.SharpLocal

/-! A rigid open diamond forces local constancy without any regularity of the coloring. -/
namespace HNSel.Sharp
open Set Filter Metric
open scoped Topology
noncomputable section

structure Diamond (u v : ℂ) : Prop where
  left : ‖u‖ = 1
  right : ‖v‖ = 1
  base : ‖u-v‖ = 1

def Placed (U : Set ℂ) (p u v : ℂ) := p ∈ U ∧ p+u ∈ U ∧ p+v ∈ U ∧ p+(u+v) ∈ U

lemma Diamond.rotate {u v : ℂ} (h : Diamond u v) {w : ℂ} (hw : ‖w‖ = 1) : Diamond (w*u) (w*v) := by
  constructor <;> simp [← mul_sub,norm_mul,hw,h.left,h.right,h.base]

lemma Diamond.eq_color {U : Set ℂ} {c : ℂ → Fin 3} {p u v : ℂ} (h : Diamond u v)
    (hp : Placed U p u v) (hc : ProperThree U c) : c p = c (p+(u+v)) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hp
  have A := hc h₁ h₀ (by simpa using h.left)
  have B := hc h₂ h₀ (by simpa using h.right)
  have C := hc h₃ h₁ (by simpa [add_assoc] using h.right)
  have D := hc h₃ h₂ (by simpa [add_comm u v,add_assoc] using h.left)
  have E := hc h₁ h₂ (by simpa using h.base)
  omega

lemma Diamond.tip_ne {u v : ℂ} (h : Diamond u v) : u+v ≠ 0 := by
  intro hh; have H : v = -u := by linear_combination hh
  have := h.base; rw [H,sub_neg_eq_add,← two_mul,norm_mul,h.left] at this; norm_num at this

/-- Four equality steps. Two fixed outgoing angles and two independently varied
return angles give an open neighborhood of the initial tip by `sum_chart`. -/
theorem Diamond.local_color {U : Set ℂ} {c : ℂ → Fin 3} {p u v : ℂ} (h : Diamond u v)
    (hp : Placed (interior U) p u v) (hc : ProperThree U c) : ∀ᶠ q in 𝓝 p, c q = c p := by
  let V := u+v
  let shift (a : ℝ) := phase a * V
  have hs : Continuous shift := ph_cont.mul continuous_const
  have hz : shift 0 = V := by simp [shift]
  have W : ∀ᶠ w : ℂ × ℝ in 𝓝 (p,0), c w.1 = c (w.1+shift w.2) := by
    have geom (u : ℂ) : Tendsto (fun w : ℂ × ℝ => w.1+phase w.2*u) (𝓝 (p,0)) (𝓝 (p+u)) := by
      have H : Continuous (fun w : ℂ × ℝ => w.1+phase w.2*u) := by fun_prop
      simpa using H.tendsto (p,0)
    filter_upwards [(continuous_fst.tendsto (p,(0:ℝ))).eventually (mem_interior_iff_mem_nhds.mp hp.1),
      (geom u).eventually (mem_interior_iff_mem_nhds.mp hp.2.1),
      (geom v).eventually (mem_interior_iff_mem_nhds.mp hp.2.2.1),
      (geom V).eventually (mem_interior_iff_mem_nhds.mp hp.2.2.2)] with w h₀ h₁ h₂ h₃
    simpa [shift,V,mul_add] using (h.rotate (ph_norm w.2)).eq_color
      (p := w.1) ⟨h₀,h₁,h₂,by change w.1+phase w.2*V ∈ U at h₃; simpa [V,mul_add] using h₃⟩ hc
  obtain ⟨r,hr,hW⟩ := Metric.mem_nhds_iff.mp W
  have useW (q : ℂ) (a : ℝ) (hq : q ∈ ball p r) (ha : a ∈ ball 0 r) : c q = c (q+shift a) :=
    hW ((show (q,a) ∈ ball (p,0) r by rw [← ball_prod_same]; exact ⟨hq,ha⟩))
  let t := min r Real.pi / 2
  have ht : 0<t := half_pos (lt_min hr Real.pi_pos)
  have htr : t<r := by dsimp [t]; linarith [min_le_left r Real.pi]
  have htp : t<Real.pi := by dsimp [t]; linarith [min_le_right r Real.pi,Real.pi_pos]
  have htB : t ∈ ball (0:ℝ) r := by simpa [Real.dist_eq,abs_of_pos ht] using htr
  let q (j : ℝ × ℝ) := p+shift 0-shift j.1
  let z (j : ℝ × ℝ) := q j + shift t-shift j.2
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hz' : Continuous z := by dsimp [z]; fun_prop
  have hQ : q (0,t) = p := by simp [q]
  have hZ : z (0,t) = p := by simp [z,hQ]
  have hh : ∀ᶠ j in 𝓝 (0,t), c (z j) = c p := by
    filter_upwards [(hq.tendsto (0,t)).eventually (isOpen_ball.mem_nhds (show q (0,t) ∈ ball p r by rw [hQ]; exact mem_ball_self hr)),
      (hz'.tendsto (0,t)).eventually (isOpen_ball.mem_nhds (show z (0,t) ∈ ball p r by rw [hZ]; exact mem_ball_self hr)),
      (continuous_fst.tendsto (0,t)).eventually (ball_mem_nhds 0 hr),
      (continuous_snd.tendsto (0,t)).eventually (isOpen_ball.mem_nhds htB)] with j hj hk ha hb
    have A := useW p 0 (mem_ball_self hr) (mem_ball_self hr)
    have B := useW (q j) j.1 hj ha
    have C := useW (q j) t hj htB
    have D := useW (z j) j.2 hk hb
    simp only [q,sub_add_cancel] at B
    rw [show z j + shift j.2 = q j + shift t by dsimp [z]; abel] at D
    exact D.trans (C.symm.trans (B.trans A.symm))
  have nd : det (phase 0) (phase t) ≠ 0 := by simpa [det] using (Real.sin_pos_of_pos_of_lt_pi ht htp).ne'
  let f (w : ℂ) := p+shift 0+shift t-w*V
  have hh' : ∀ᶠ w in 𝓝 (phase 0+phase t), c (f w) = c p := by
    rw [← sum_chart 0 t nd,eventually_map]
    convert hh using 1; ext j
    rw [show f (phase j.1+phase j.2) = z j by dsimp [f,z,q,shift]; ring]
  let g (w : ℂ) := (p+shift 0+shift t-w)/V
  have hn : V ≠ 0 := h.tip_ne
  have hgp : g p = phase 0+phase t := by dsimp [g,shift]; field_simp; ring
  have hg : Continuous g := by dsimp [g]; fun_prop
  filter_upwards [(hg.tendsto p).eventually (hgp ▸ hh')] with w hw
  rwa [show f (g w) = w by dsimp [f,g]; field_simp; ring] at hw

end
end HNSel.Sharp
