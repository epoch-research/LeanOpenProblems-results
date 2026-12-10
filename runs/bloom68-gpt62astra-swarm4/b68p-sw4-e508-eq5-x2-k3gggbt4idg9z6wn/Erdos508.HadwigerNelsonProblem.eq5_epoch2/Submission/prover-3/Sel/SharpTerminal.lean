import Submission.Sel.SharpRays

/-! Terminal triangle: exact Moser marks, independent power velocities, and IVT
unit neighbors on actual positive-length monochromatic rays. -/
namespace HNSel
open ComplexConjugate
noncomputable section

def sharpKappa : ℝ := Complex.arg ((5:ℂ)+(Real.sqrt 11:ℂ)*Complex.I)/2

namespace Sharp
open Set Filter Metric
open scoped Topology

def N : ℝ := Real.sqrt 11
def eta : ℂ := ⟨5/6,N/6⟩
lemma Npos : 0<N := by dsimp [N]; positivity
@[simp] lemma Nsq : N^2=11 := by norm_num [N]
lemma Nbounds : 3<N ∧ N<4 := by constructor <;> nlinarith [Nsq,Npos]
lemma eta_unit : ‖eta‖=1 := by rw [norm_one_iff_sq]; norm_num [eta,Complex.normSq_apply]; nlinarith [Nsq]
lemma ph_2k : phase (2*sharpKappa)=eta := by
  let G := (5:ℂ)+(N:ℂ)*Complex.I
  have eq : G=(6:ℂ)*eta := by apply Complex.ext <;> norm_num [eta,G,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
  have hg : ‖G‖=6 := by rw [eq,norm_mul,eta_unit]; norm_num
  have H := ph_arg G; rw [hg,eq] at H
  rw [show 2*sharpKappa = G.arg by dsimp [G,N,sharpKappa]; ring]
  rw [← eq] at H; rw [eq] at H ⊢; exact mul_left_cancel₀ (by norm_num : (6:ℂ) ≠ 0) H
lemma ph_k : phase sharpKappa = ⟨R*N/6,R/6⟩ := by
  have hh : 0 ≤ sharpKappa := by unfold sharpKappa; apply div_nonneg _ (by norm_num); rw [Complex.arg_nonneg_iff]; simp [Complex.add_im,Complex.mul_im]
  have hπ : sharpKappa ≤ Real.pi/2 := by unfold sharpKappa; linarith [Complex.arg_le_pi ((5:ℂ)+(Real.sqrt 11:ℂ)*Complex.I)]
  have hcos := congrArg Complex.re ph_2k
  simp only [ph_re,eta,Real.cos_two_mul] at hcos
  have hc : 0 ≤ Real.cos sharpKappa := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hπ⟩
  have hs : 0 ≤ Real.sin sharpKappa := Real.sin_nonneg_of_mem_Icc ⟨hh,by linarith [Real.pi_pos]⟩
  apply Complex.ext
  · rw [ph_re]; apply (sq_eq_sq₀ hc (by dsimp; positivity [Rpos,Npos])).mp
    change _=(R*N/6)^2; rw [div_pow,mul_pow,Rsq,Nsq]; nlinarith
  · rw [ph_im]; apply (sq_eq_sq₀ hs (by dsimp; positivity [Rpos])).mp
    change _=(R/6)^2; rw [div_pow,Rsq]; nlinarith [Real.sin_sq_add_cos_sq sharpKappa]

/-- D, E, T in the source, with P=1, Q=ζ. -/
def X (i : Fin 3) : ℂ := ![1+eta*zeta,1-eta,1+eta*(zeta-1)] i
def mark (i : Fin 3) : ℂ := ![1,1,zeta] i
def off (i : Fin 3) : ℂ := X i-mark i
def aAng (i : Fin 3) : ℝ := ![0,0,sixth+sixth] i
def dAng (i : Fin 3) : ℝ := ![2*sharpKappa+(sixth+sixth),2*sharpKappa+Real.pi,sharpKappa+((sixth+sixth)+(sixth+sixth))] i
macro "tri_index" : tactic => `(tactic| norm_num [X,off,mark,dAng,aAng,Fin.reduceFinMk,Matrix.cons_val_succ,Matrix.cons_val_zero])
lemma ph_a (i : Fin 3) : phase (aAng i)=mark i := by fin_cases i <;> tri_index; exact ph_two
lemma ph_d (i : Fin 3) : phase (dAng i)=off i := by
  fin_cases i <;> tri_index
  · rw [ph_add,ph_2k,ph_two]
  · rw [ph_add,ph_2k,ph_pi]; ring
  · rw [ph_add,ph_add (sixth+sixth),ph_k,ph_two,ze_sq]
    apply Complex.ext <;> dsimp [eta] <;> hex_coords <;> ring_nf <;> norm_num <;> ring
lemma ph_sum (i : Fin 3) : phase (aAng i)+phase (dAng i)=X i := by rw [ph_a,ph_d,off]; abel
lemma good_d {s : Pure} (h₁ : sharpKappa ∉ s.border) (h₂ : 2*sharpKappa ∉ s.border) (i : Fin 3) : dAng i ∉ s.border := by
  have step (x : ℝ) (h : x ∉ s.border) : x+sixth ∉ s.border := by
    obtain ⟨b,hb⟩ := pure_of_good h; have hh := (arc_step s b x).mpr hb
    intro hx; cases b <;> exact hx (by first | exact Or.inl hh | exact Or.inr hh)
  have z := step _ (step _ h₂); have q := step _ (step _ (step _ (step _ h₁)))
  fin_cases i <;> tri_index
  · simpa [add_assoc] using z
  · convert step _ z using 2; unfold sixth; ring
  · simpa [add_assoc] using q
lemma a_switch {s : Pure} {b : Bool} (hs : Switch s 0 b) (i : Fin 3) : Switch s (aAng i) b := by
  have h := switch_next (switch_next hs); fin_cases i <;> tri_index <;> first | exact hs | simpa using h
lemma off_unit (i : Fin 3) : Complex.normSq (off i)=1 := ph_d i ▸ ph_sq _

lemma geometry (i : Fin 3) : det (mark i) (off i) ≠ 0 ∧ dot (mark i) (off i) < 0 := by
  have hr : 5<R*N ∧ R*N<6 := by
    have h : (R*N)^2=33 := by rw [mul_pow,Rsq,Nsq]; norm_num
    constructor <;> nlinarith [mul_pos Rpos Npos]
  fin_cases i <;> tri_index <;> dsimp [eta] <;> hex_coords <;> (try constructor) <;> ring_nf <;> norm_num <;> nlinarith [Rsq,Nsq,Rbounds.1,Rbounds.2,Nbounds.1,Nbounds.2]

lemma triangle_edges (i j : Fin 3) (h : i≠j) : ‖X i-X j‖=1 := by
  apply norm_one_iff_sq.mpr
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (tri_index; dsimp [eta]; hex_coords; ring_nf; norm_num <;> ring)

def rotRow (i : Fin 3) := dot (Complex.I*(X i-1)) (off i)
lemma rot_rows : rotRow 0 = 0 ∧ rotRow 1 = 0 ∧ rotRow 2 = N/2 := by
  unfold rotRow; refine ⟨?_,?_,?_⟩ <;> tri_index <;> dsimp [eta] <;> hex_coords <;> ring_nf <;> norm_num <;> ring
lemma trans_det : det (off 0) (off 1)=R/2 := by tri_index; dsimp [eta]; hex_coords; ring_nf; norm_num <;> ring
/-- The scaled Jacobian has determinant `sqrt 3 * sqrt 11 / 4`, with these rows
in the order D,E,T. We solve the linear system rather than invert a nonlinear pose chart. -/
lemma velocities (e : Fin 3 → ℝ) : ∃ V : ℂ, ∃ w : ℝ, ∀ i,
    dot (V+(w:ℂ)*Complex.I*(X i-1)) (off i) = e i := by
  let A := off 0; let B := off 1
  let D := det A B
  have hD : D≠0 := by change det (off 0) (off 1) ≠ 0; rw [trans_det]; positivity [Rpos]
  let V : ℂ := ⟨(e 0*B.im-e 1*A.im)/D,(A.re*e 1-B.re*e 0)/D⟩
  let w := (e 2-dot V (off 2))/(N/2)
  have h (i : Fin 3) : dot (V+(w:ℂ)*Complex.I*(X i-1)) (off i)=dot V (off i)+w*rotRow i := by simp [rotRow,dot,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]; ring
  refine ⟨V,w,fun i => ?_⟩; rw [h]; fin_cases i
  · change dot V A+w*rotRow 0=e 0; rw [rot_rows.1]; change dot V A+w*0 = _; simp [V,dot]; field_simp; dsimp [D,det]; ring
  · change dot V B+w*rotRow 1=e 1; rw [rot_rows.2.1]; change dot V B+w*0 = _; simp [V,dot]; field_simp; dsimp [D,det]; ring
  · change dot V (off 2)+w*rotRow 2=e 2; rw [rot_rows.2.2]; dsimp [w]; field_simp [Npos.ne']; ring

/-- A one-sided ray gives actual distance-one neighbors of every sufficiently
nearby site on the specified strict side. No regularity whatsoever is used on `c`. -/
lemma ray_neighbor {U : Set ℂ} {c : ℂ → Fin 3} {C : Fin 3} {a d v : ℂ} {e : ℝ}
    (hu : Complex.normSq d=1) (hr : Ray U c C a v) (hv : 0<e*dot v d) :
    ∀ᶠ z in 𝓝 (a+d), 0<e*gap a z → ∃ q ∈ U, c q=C ∧ ‖z-q‖=1 := by
  obtain ⟨r,hr',hR⟩ := (nhdsGT_basis_Ioc (0:ℝ)).mem_iff.mp hr
  have hg : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), 0<e*(2*dot v d-t*Complex.normSq v) := by
    have H : Continuous (fun t : ℝ => e*(2*dot v d-t*Complex.normSq v)) := by fun_prop
    exact (H.tendsto 0).eventually (lt_mem_nhds (by nlinarith))
  obtain ⟨t,ht,hl,hu'⟩ := (hg.filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT hr')).exists
  have hn : e*gap (a+(t:ℂ)*v) (a+d)<0 := by
    rw [gap,show a+d-(a+(t:ℂ)*v) = d+((-t:ℝ):ℂ)*v by push_cast; ring,sq_add_scaled,hu]; nlinarith [mul_pos hl ht]
  have hf : Continuous (fun z => e*gap (a+(t:ℂ)*v) z) := continuous_const.mul (gap_cont _)
  filter_upwards [(hf.tendsto (a+d)).eventually (gt_mem_nhds hn)] with z hz h'
  let f (s : ℝ) := e*gap (a+(s:ℂ)*v) z
  have hcont : Continuous f := by unfold f gap; fun_prop
  have hpos : 0<f 0 := by simpa [f] using h'
  obtain ⟨s,hs,hfs⟩ := intermediate_value_Icc' hl.le hcont.continuousOn (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨hz.le,hpos.le⟩)
  have hsp : 0<s := lt_of_le_of_ne hs.1 (fun H => hpos.ne' (H ▸ hfs))
  obtain ⟨hm,hc⟩ := hR (show s ∈ Ioc 0 r from ⟨hsp,hs.2.trans hu'.le⟩)
  refine ⟨_,hm,hc,norm_one_iff_sq.mpr ?_⟩
  change e*(Complex.normSq (z-(a+(s:ℂ)*v))-1)=0 at hfs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfs).resolve_left (left_ne_zero_of_mul hv.ne'))

end Sharp
end
end HNSel
