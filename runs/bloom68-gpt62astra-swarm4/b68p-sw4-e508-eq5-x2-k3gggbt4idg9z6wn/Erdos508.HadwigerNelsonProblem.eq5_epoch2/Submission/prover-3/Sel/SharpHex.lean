import Submission.Sel.SharpDiamond

/-! Hexagonal symmetries, the exact local sector test and a polar unit-sum chart. -/
namespace HNSel.Sharp
open Set Filter Metric ComplexConjugate
open scoped Topology
noncomputable section

def omega : ℂ := ⟨1/2, Real.sqrt 3/2⟩
def zeta : ℂ := omega-1
def R : ℝ := Real.sqrt 3
lemma Rpos : 0 < R := by unfold R; positivity
@[simp] lemma Rsq : R^2=3 := by norm_num [R]
lemma Rbounds : 1<R ∧ R<2 := by constructor <;> nlinarith [Rsq,Rpos]
lemma sqrt_R : Real.sqrt 3 = R := rfl
macro "hex_coords" : tactic => `(tactic| norm_num [zeta,omega,gap,det,dot,Complex.normSq_apply,
  Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
  sqrt_R] )
lemma ph_six : phase sixth = omega := by apply Complex.ext <;> simp [sixth,omega,Real.cos_pi_div_three,Real.sin_pi_div_three]
lemma ph_two : phase (sixth+sixth) = zeta := by rw [ph_add,ph_six]; apply Complex.ext <;> hex_coords <;> ring_nf <;> norm_num
lemma ph_neg (a : ℝ) : phase (-a) = conj (phase a) := by apply Complex.ext <;> simp
lemma ph_pi : phase Real.pi = -1 := by apply Complex.ext <;> simp
lemma om_unit : ‖omega‖ = 1 := ph_six ▸ ph_norm _
lemma ze_unit : ‖zeta‖ = 1 := ph_two ▸ ph_norm _
lemma ze_sq : zeta*zeta = conj zeta := by apply Complex.ext <;> hex_coords <;> ring_nf <;> norm_num
lemma om_ze : omega*zeta = -1 := by apply Complex.ext <;> hex_coords <;> ring_nf <;> norm_num
lemma ze_conj : zeta*conj zeta = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,ze_unit]; norm_num
lemma om_conj : omega*conj omega = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,om_unit]; norm_num
lemma om_diamond : Diamond zeta omega := ⟨ze_unit,om_unit,by simp [zeta]⟩
lemma tilted_diamond : Diamond zeta (-1) := ⟨ze_unit,by simp,by simpa [zeta] using om_unit⟩
lemma norm_one_iff_sq {z : ℂ} : ‖z‖=1 ↔ Complex.normSq z=1 := by rw [← Complex.sq_norm]; constructor <;> intro h <;> nlinarith [norm_nonneg z]

lemma switch_prev {s : Pure} {a : ℝ} {b : Bool} (hs : Switch s a b) : Switch s (a-sixth) (!b) := by
  have h : Continuous (fun t : ℝ => t+sixth) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t+sixth) (𝓝 (a-sixth)) (𝓝 a) := by simpa using h.tendsto (a-sixth)
  filter_upwards [ht.eventually hs] with u hu
  constructor
  · intro h; exact (arc_step s (!b) u).mp (by simpa using hu.1 (show a<u+sixth by linarith))
  · intro h; simpa using (arc_step s b u).mp (hu.2 (by linarith))

lemma mask_rotate {s : Pure} {z : ℂ} (hz : z ∈ s.mask) : omega*z ∈ s.mask := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hz
  rw [← ph_six,mul_add,mul_comm (phase sixth) (phase a),mul_comm (phase sixth),← ph_add,← ph_add]
  exact ⟨b+sixth,(s.flip_pos _).mpr hb,a+sixth,(s.flip_neg _).mpr ha,add_comm ..⟩
lemma mask_rotate₂ {s : Pure} {z : ℂ} (hz : z ∈ s.mask) : zeta*z ∈ s.mask := by
  simpa only [← mul_assoc,← ph_six,← ph_add,ph_two] using mask_rotate (mask_rotate hz)
lemma rotProper {s : Pure} {c : ℂ → Fin 3} (hc : ProperThree s.mask c) :
    ProperThree s.mask (fun z => c (zeta*z)) := fun _ hx _ hy hd => hc (mask_rotate₂ hx) (mask_rotate₂ hy)
      (by rw [← mul_sub,norm_mul,ze_unit,hd,one_mul])

def pull (s : Pure) (f : ℝ ≃ₜ ℝ) (hf : ∀ x, f (x+sixth) = f x+sixth ∨ f (x+sixth) = f x-sixth) : Pure where
  pos := f ⁻¹' s.pos
  neg := f ⁻¹' s.neg
  pos_open := s.pos_open.preimage f.continuous
  neg_open := s.neg_open.preimage f.continuous
  disjoint_sets := disjoint_left.mpr fun _ h g => disjoint_left.mp s.disjoint_sets h g
  flip_pos x := by change f (x+sixth) ∈ s.pos ↔ f x ∈ s.neg; rcases hf x with h|h <;> rw [h]; exact s.flip_pos _; simpa using (s.flip_neg (f x-sixth)).symm
  flip_neg x := by change f (x+sixth) ∈ s.neg ↔ f x ∈ s.pos; rcases hf x with h|h <;> rw [h]; exact s.flip_neg _; simpa using (s.flip_pos (f x-sixth)).symm
  pos_eq := by conv_lhs => rw [s.pos_eq]; rw [preimage_compl,f.preimage_closure]
  neg_eq := by conv_lhs => rw [s.neg_eq]; rw [preimage_compl,f.preimage_closure]

def shifted (s : Pure) (x : ℝ) := pull s (Homeomorph.addLeft x) (fun t => Or.inl (add_assoc ..).symm)
def mirror (s : Pure) := pull s (Homeomorph.neg ℝ) (fun t => Or.inr (by change -(t+sixth) = -t-sixth; ring))
lemma shifted_border (s : Pure) (x t : ℝ) : t ∈ (shifted s x).border ↔ x+t ∈ s.border := Iff.rfl
lemma shifted_mem {s : Pure} {x : ℝ} {z : ℂ} (hz : z ∈ (shifted s x).mask) : phase x*z ∈ s.mask := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hz; exact ⟨x+a,ha,x+b,hb,by rw [ph_add,ph_add,mul_add]⟩
lemma mirror_mem (s : Pure) (z : ℂ) : z ∈ (mirror s).mask ↔ conj z ∈ s.mask := by
  constructor <;> rintro ⟨a,ha,b,hb,hz⟩
  · exact ⟨-a,ha,-b,hb,by rw [← hz,map_add,ph_neg,ph_neg]⟩
  · refine ⟨-a,?_, -b,?_, ?_⟩
    · change - -a ∈ s.pos; simpa using ha
    · change - -b ∈ s.neg; simpa using hb
    · rw [ph_neg,ph_neg,← map_add,hz]; simp
lemma mirror_switch {s : Pure} {b : Bool} (hs : Switch s 0 b) : Switch (mirror s) 0 (!b) := by
  have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hh (v : Bool) (u : ℝ) : u ∈ arc (mirror s) v ↔ -u ∈ arc s v := by cases v <;> rfl
  filter_upwards [ht.eventually hs] with u hu
  simp only [hh,Bool.not_not]; exact ⟨fun h => hu.2 (by linarith),fun h => hu.1 (by linarith)⟩

def Out (h : ℂ) := 0 < Complex.normSq h + h.re - R*h.im ∧ 0 < Complex.normSq h + h.re + R*h.im
def Inw (h : ℂ) := Complex.normSq h + h.re - R*h.im < 0 ∧ Complex.normSq h + h.re + R*h.im < 0
lemma out_conj (h : ℂ) : Out (conj h) ↔ Out h := by simp [Out]; constructor <;> intro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma local_hex {s : Pure} {b : Bool} (hs : Switch s 0 b) :
    ∀ᶠ h in 𝓝 (0:ℂ), Out h ∨ Inw h → 1+h ∈ interior s.mask := by
  have ha : Switch s (-sixth) (!b) := by simpa using switch_prev hs
  have hd : Switch s sixth (!b) := by simpa using switch_next hs
  have ht : det (phase (-sixth)) (phase sixth) ≠ 0 := by rw [ph_neg,ph_six]; hex_coords; nlinarith [Rpos]
  have hp : phase (-sixth)+phase sixth=1 := by rw [ph_neg,ph_six]; apply Complex.ext <;> hex_coords
  have H := two_circles ha hd ht
  rw [hp,ph_neg,ph_six] at H
  have tend : Tendsto (fun h : ℂ => 1+h) (𝓝 0) (𝓝 1) := by simpa using (show Continuous (fun h : ℂ => 1+h) by fun_prop).tendsto 0
  filter_upwards [tend.eventually H] with h H hh
  have g₁ : gap (conj omega) (1+h) = Complex.normSq h + h.re + R*h.im := by hex_coords; ring_nf; norm_num <;> ring
  have g₂ : gap omega (1+h) = Complex.normSq h + h.re - R*h.im := by hex_coords; ring_nf; norm_num <;> ring
  apply H; rw [g₁,g₂]; rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩; exact mul_pos h₂ h₁; exact mul_pos_of_neg_of_neg h₂ h₁

lemma ph_arg (z : ℂ) : (‖z‖:ℂ)*phase z.arg = z := Complex.norm_mul_exp_arg_mul_I _
lemma ph_split (a b : ℝ) : phase (a+b)+phase (a-b) = ((2*Real.cos b:ℝ):ℂ)*phase a := by
  rw [sub_eq_add_neg,ph_add,ph_add,← mul_add,mul_comm]; congr 1
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,ph_re,ph_im,Real.cos_neg,Real.sin_neg,Complex.ofReal_re,Complex.ofReal_im] <;> ring
lemma polar_sum {z : ℂ} (h : ‖z‖ ≤ 2) : phase (z.arg+Real.arccos (‖z‖/2)) + phase (z.arg-Real.arccos (‖z‖/2)) = z := by
  rw [ph_split, Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith),show 2*(‖z‖/2)=‖z‖ by ring, ph_arg]

/-- The cusp at the double endpoint. Every point near `2*phase a` which is strictly
inside the unit circle centered at `phase a` has its two angles on opposite sides. -/
theorem cusp {s : Pure} {a : ℝ} {b : Bool} (hs : Switch s a b) :
    ∀ᶠ w : ℂ in 𝓝 2, gap 1 w < 0 → phase a*w ∈ interior s.mask := by
  let A (w : ℂ) := w.arg
  let B (w : ℂ) := Real.arccos (‖w‖/2)
  have hA : Tendsto A (𝓝 2) (𝓝 0) := by
    have h := Complex.continuousAt_arg (x := (2:ℂ)) (by simp [Complex.slitPlane]); simpa [A] using h.tendsto
  have hB : Tendsto B (𝓝 2) (𝓝 0) := by
    have H : Continuous B := by dsimp [B]; fun_prop
    convert H.tendsto 2 using 2; norm_num [B]
  have hu : Tendsto (fun z => a+(A z+B z)) (𝓝 2) (𝓝 a) := by simpa using (tendsto_const_nhds (x := a)).add (hA.add hB)
  have hv : Tendsto (fun z => a+(A z-B z)) (𝓝 2) (𝓝 a) := by simpa using (tendsto_const_nhds (x := a)).add (hA.sub hB)
  filter_upwards [hu.eventually hs,hv.eventually hs, hB.eventually (gt_mem_nhds (show 0<Real.pi/2 by linarith [Real.pi_pos])), eventually_ne_nhds (show (2:ℂ) ≠ 0 by norm_num)] with z hu hv hsmall hn hgap
  have hr := norm_pos_iff.mpr hn
  have hp : ‖z‖^2 < 2*z.re := by simp [gap,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hgap; rw [Complex.sq_norm,Complex.normSq_apply]; nlinarith
  have hz : ‖z‖ < 2 := by
    by_contra! hh; nlinarith [Complex.re_le_norm z, mul_nonneg hr.le (sub_nonneg.mpr hh)]
  have hcos : Real.cos (B z) < Real.cos (A z) := by dsimp [A,B]; rw [Complex.cos_arg hn, Real.cos_arccos (by linarith) (by linarith),lt_div_iff₀ hr]; nlinarith
  have hlt : |A z| < B z := Real.strictAntiOn_cos.lt_iff_gt (by exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩) (by exact ⟨abs_nonneg _,abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩⟩) |>.mp (by simpa using hcos)
  have hoff := abs_lt.mp hlt
  have hsum : phase (a+(A z+B z))+phase (a+(A z-B z)) = phase a*z := by rw [ph_add a,ph_add a,← mul_add,polar_sum hz.le]
  rw [← hsum]; apply inner_regular (hu.1 (by linarith)) (hv.2 (by linarith))
  have hh (u v : ℝ) : det (phase u) (phase v) = Real.sin (v-u) := by simp [det,Real.sin_sub]; ring
  rw [hh,show a+(A z-B z)-(a+(A z+B z)) = -(2*B z) by ring,Real.sin_neg]; exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [abs_nonneg (A z)]) (by linarith)).ne'

end
end HNSel.Sharp
