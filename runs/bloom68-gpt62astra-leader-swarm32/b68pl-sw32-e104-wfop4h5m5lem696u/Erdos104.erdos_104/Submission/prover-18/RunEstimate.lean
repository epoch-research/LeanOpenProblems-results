import Submission.RunProfile

/-! Endpoint density of a near-modal run with a common root-relative spill budget. -/
namespace Erdos104.RunExits.Profile
noncomputable section
variable (P Q : Profile)

private theorem keep_dim {x x' : ℕ} {e : ℝ} (hx : x'≤x) (h : drop x x' ≤ e) :
    (1-e)*x ≤ (x':ℝ) := by
  have H := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg x : 0≤(x:ℝ)); rw [drop_sub hx] at H; linarith

lemma keep_dims (h : P.Inside Q) : let r := 1-P.loss Q
    r*P.a≤(Q.a:ℝ) ∧ r*P.b≤(Q.b:ℝ) ∧ r*P.c≤(Q.c:ℝ) :=
  ⟨keep_dim h.1 (P.le_loss Q).1,keep_dim h.2.1 (P.le_loss Q).2.1,keep_dim h.2.2.1 (P.le_loss Q).2.2⟩

lemma keep_size (h : P.Inside Q) : (1-P.loss Q)*P.size ≤ (Q.size:ℝ) := by
  obtain ⟨a,b,c⟩ := P.keep_dims Q h; obtain ⟨u,v,w⟩ := Q.size_bounds
  rcases max_choice P.a (max P.b P.c) with he|he <;> rw [size,he]
  · exact a.trans (Nat.cast_le.mpr u)
  rcases max_choice P.b P.c with hf|hf <;> rw [hf]
  · exact b.trans (Nat.cast_le.mpr v)
  · exact c.trans (Nat.cast_le.mpr w)

lemma subvolume (h : P.Inside Q) : Q.vol ≤ (1-P.loss Q)*P.vol := by
  have eqd {i j : ℕ} (h' : j ≤ i) : (1-drop i j)*i=(j:ℝ) := by rw [sub_mul,drop_sub h']; ring
  obtain ⟨ha,hb,hc,_⟩ := h
  have bound {a b c x y z : ℝ} (t : ℝ) (e:(1-t)*a=x)
      (hxy : y≤b) (hxz : z≤c) (hp : 0≤x) (hpy : 0≤y) (hpz : 0≤z) : x*y*z ≤ (1-t)*(a*b*c) := by
    rw [← mul_assoc,← mul_assoc,e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxy hp) hxz hpz (mul_nonneg hp (hpy.trans hxy))
  rcases max_choice (drop P.a Q.a) (max (drop P.b Q.b) (drop P.c Q.c)) with hh|hh <;> rw [loss,hh]
  · exact bound _ (eqd ha) (Nat.cast_le.mpr hb) (Nat.cast_le.mpr hc) (by positivity) (by positivity) (by positivity)
  rcases max_choice (drop P.b Q.b) (drop P.c Q.c) with hh|hh <;> rw [hh]
  · convert bound _ (eqd hb) (Nat.cast_le.mpr hc) (Nat.cast_le.mpr ha) (by positivity) (by positivity) (by positivity) using 1 <;> unfold vol <;> ring
  · convert bound _ (eqd hc) (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb) (by positivity) (by positivity) (by positivity) using 1 <;> unfold vol <;> ring

lemma kept_volume_pos (h : P.Inside Q) (hD : 0<P.density) (he : P.loss Q < 1) : 0<Q.vol := by
  obtain ⟨a,b,c⟩ := P.keep_dims Q h
  obtain ⟨pa,pb,pc⟩ := P.dims_pos hD
  have h' : 0 < 1-P.loss Q := sub_pos.mpr he
  have ha : (0:ℝ)<Q.a := (mul_pos h' (by exact_mod_cast pa)).trans_le a
  have hb : (0:ℝ)<Q.b := (mul_pos h' (by exact_mod_cast pb)).trans_le b
  have hc : (0:ℝ)<Q.c := (mul_pos h' (by exact_mod_cast pc)).trans_le c
  unfold vol; positivity

private lemma ratio_cubic {u D D' e ω : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e) (he' : e≤1/2) (hD : 0≤D) (hw : 0≤ω)
    (h1 : 1-u ≤ e/6+ω) (h2 : D*u^3 ≤ D'*(1-e)) :
    D + D*e/2 - 6*D*ω ≤ D' := by
  have hcu : 1-3*(1-u) ≤ u^3 := by nlinarith only [mul_nonneg (sq_nonneg (u-1)) (by linarith : 0≤u+2)]
  have h3 : D*(1-e/2-3*ω) ≤ D'*(1-e) := (mul_le_mul_of_nonneg_left (by linarith only [h1,hcu]) hD).trans h2
  apply le_of_mul_le_mul_right (a:=1-e) _ (by linarith)
  refine le_trans ?_ h3
  nlinarith only [mul_nonneg hD (sq_nonneg e), mul_nonneg (mul_nonneg hD hw) (by linarith : 0≤1-2*e)]

/-- Quantified whole-run density gain. All constants are independent of the run length.
`γ` bounds total exceptional spills divided by the *original* squared width. -/
theorem gain {d : ℕ} {δ γ : ℝ} (hd : P.Caps d) (hn : P.Inside Q) (hδ : 0<δ) (hD : δ ≤ P.density)
    (hg : 0≤γ) (hb : (P.m:ℝ) - Q.m ≤ d*P.pairLoss Q + γ * P.size^2)
    (he : P.loss Q ≤ 1/2) (hsm : 18*(d:ℝ)^3*P.loss Q ≤ δ) :
    P.density + δ*P.loss Q/2 - (6*(d:ℝ)^5/δ)*γ ≤ Q.density := by
  let e := P.loss Q; let m := (P.m : ℝ); let m' := (Q.m : ℝ)
  let ω := γ * (d:ℝ)^2/δ
  have hm : 0 < m := by dsimp [m]; exact_mod_cast P.m_pos (hδ.trans_le hD)
  have he0 : 0≤e := P.loss_nonneg Q hn
  have hω : 0≤ω := by dsimp [ω]; positivity
  have hf : δ*P.size^2 ≤ (d:ℝ)^2*m := (mul_le_mul_of_nonneg_right hD (sq_nonneg _)).trans (P.scaled_mass hd)
  have hL : m-m' ≤ (3*(d:ℝ)*e^2+γ)*P.size^2 := by
    have hz := mul_le_mul_of_nonneg_left (P.pairLoss_le Q hn) (Nat.cast_nonneg d : 0≤(d:ℝ))
    dsimp only [e,m,m']; linarith only [hb,hz]
  have h1 : 1-m'/m ≤ e/6+ω := by
    apply le_of_mul_le_mul_right (a:=m) _ hm
    rw [sub_mul,div_mul_cancel₀ _ hm.ne',one_mul]
    apply le_of_mul_le_mul_left (a:=δ) _ hδ
    have hpos : 0 ≤ 3*(d:ℝ)*e^2 + γ := by positivity
    have hmax := mul_le_mul_of_nonneg_left hf hpos
    have hcoef := mul_le_mul_of_nonneg_right hsm (mul_nonneg he0 hm.le)
    have hωeq : ω*δ = γ*(d:ℝ)^2 := div_mul_cancel₀ _ hδ.ne'
    calc δ*(m-m') ≤ δ*((3*d*e^2+γ)*P.size^2) := mul_le_mul_of_nonneg_left hL hδ.le
         _ ≤ (3*d*e^2+γ)*((d:ℝ)^2*m) := by linarith only [hmax]
         _ ≤ δ*((e/6+ω)*m) := by change 18*(d:ℝ)^3*e * (e*m) ≤ _ at hcoef; linear_combination hcoef/6 - m * hωeq
  have uvol := P.vol_pos (hδ.trans_le hD)
  have vvol := P.kept_volume_pos Q hn (hδ.trans_le hD) (by linarith)
  have eqr : P.density*(m'/m)^3 = Q.density*(Q.vol/P.vol)^2 := by
    change (m^3/P.vol^2)*(m'/m)^3=(m'^3/Q.vol^2)*(Q.vol/P.vol)^2
    field_simp [hm.ne',uvol.ne',vvol.ne']
  have vr : Q.vol/P.vol ≤ 1-e := (div_le_iff₀ uvol).mpr (P.subvolume Q hn)
  have h2 : P.density*(m'/m)^3 ≤ Q.density*(1-e) := by
    rw [eqr]; apply mul_le_mul_of_nonneg_left _ Q.density_nonneg
    have hsq := pow_le_pow_left₀ (div_nonneg vvol.le uvol.le) vr 2
    nlinarith only [hsq, mul_nonneg he0 (by linarith : 0≤1-e)]
  have hr := ratio_cubic (u:=m'/m) (D:=P.density) (D':=Q.density) (e:=e) (ω:=ω)
    (div_nonneg (Nat.cast_nonneg _) hm.le) he0 he P.density_nonneg hω h1 h2
  have hd1 := mul_le_mul_of_nonneg_right hD he0
  have hd2 := mul_le_mul_of_nonneg_right (P.ceiling hd) hω
  have hh : (6*(d:ℝ)^5/δ)*γ = 6*(d:ℝ)^3*ω := by dsimp [ω]; ring
  rw [hh]; dsimp only [e] at hd1 hd2 hr ⊢; linarith

end
end Erdos104.RunExits.Profile
