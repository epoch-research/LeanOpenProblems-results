import Submission.SAT.Patch

/-! # Exact realization in the complex Euclidean plane -/
namespace SAT

noncomputable def embed (p : Quad) : ℂ :=
  ⟨(p.a + p.b*Real.sqrt 33)/12, (p.c*Real.sqrt 3 + p.d*Real.sqrt 11)/12⟩

noncomputable def radialDet (z w : ℂ) : ℝ := z.re*w.im - z.im*w.re

private lemma sqrt_prod : Real.sqrt 33 = Real.sqrt 3 * Real.sqrt 11 := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]; norm_num

private lemma independent (a b : ℤ) (h : (a : ℝ) + (b : ℝ)*Real.sqrt 33 = 0) : a = 0 ∧ b = 0 := by
  have hi : Irrational (Real.sqrt 33) := by norm_num
  by_cases hb : b = 0
  · subst b; simpa using h
  · exfalso; apply hi.ne_rational (-a) b
    apply (eq_div_iff (by exact_mod_cast hb : (b:ℝ) ≠ 0)).mpr
    push_cast; linarith

theorem embed_add (p q : Quad) : embed (p+q) = embed p + embed q := by
  change embed ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩ = _
  apply Complex.ext <;> simp [embed] <;> ring

theorem embed_sub (p q : Quad) : embed (p-q) = embed p - embed q := by
  change embed ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩ = _
  apply Complex.ext <;> simp [embed] <;> ring

/-- The rational and `√33` coefficients of the squared norm. -/
theorem norm_identity (p : Quad) : 144*‖embed p‖^2 = (normNum p : ℝ) + 2*(normRad p : ℝ)*Real.sqrt 33 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [embed,normNum,normRad,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,sqrt_prod]
  ring_nf
  norm_num [Real.sq_sqrt]; ring

/-- The two integer coefficients of the radial determinant. -/
theorem det_identity (p q : Quad) : 144*radialDet (embed p) (embed q) =
    (det₃ p q : ℝ)*Real.sqrt 3 + (det₁₁ p q : ℝ)*Real.sqrt 11 := by
  simp only [radialDet, embed, det₃, det₁₁, Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sqrt_prod]
  ring_nf
  norm_num [Real.sq_sqrt]; ring

theorem unit_iff (p : Quad) : IsUnit p ↔ ‖embed p‖ = 1 := by
  have h := norm_identity p
  constructor
  · rintro ⟨h₁,h₂⟩; rw [h₁,h₂] at h; push_cast at h; nlinarith [norm_nonneg (embed p)]
  · intro hn; rw [hn] at h
    have hi := independent (normNum p - 144) (2*normRad p) (by push_cast; linarith)
    exact ⟨by omega,by omega⟩

theorem det_zero_iff (p q : Quad) : radialDet (embed p) (embed q) = 0 ↔
    det₃ p q = 0 ∧ det₁₁ p q = 0 := by
  have h := det_identity p q
  constructor
  · intro hd; rw [hd, mul_zero] at h
    have e : (3*(det₃ p q : ℝ)) + (det₁₁ p q : ℝ)*Real.sqrt 33 = 0 := by
      rw [sqrt_prod]
      have hh := congrArg (· * Real.sqrt 3) h
      have h₃ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      linear_combination -hh - (det₃ p q : ℝ)*h₃
    have hi := independent (3*det₃ p q) (det₁₁ p q) (by push_cast; exact e)
    exact ⟨by omega,hi.2⟩
  · rintro ⟨h₁,h₂⟩; rw [h₁,h₂] at h; push_cast at h; linarith

/-- The relation checked at every certificate edge is exactly the geometric one. -/
theorem edge_iff (p q : Quad) : Edge p q ↔
    dist (embed p) (embed q) = 1 ∧ radialDet (embed p) (embed q) ≠ 0 := by
  rw [Edge, unit_iff, embed_sub, dist_eq_norm]
  exact and_congr_right fun _ => (det_zero_iff p q).symm.not

/-- The positive sixty-degree turn and the positive small turn through `h`. -/
noncomputable def sixty : ℂ := ⟨1/2, Real.sqrt 3/2⟩
noncomputable def eta : ℂ := ⟨Real.sqrt 33/6, Real.sqrt 3/6⟩

theorem sixty_eq_exp : sixty = Complex.exp (((Real.pi/3 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · exact ((Complex.exp_ofReal_mul_I_re _).trans Real.cos_pi_div_three).symm
  · exact ((Complex.exp_ofReal_mul_I_im _).trans Real.sin_pi_div_three).symm

private theorem next_coeffs : ∀ (s : Fin 3) (j : Fin 6),
    let p := ring s j; let q := ring s (j+1)
    2*q.a = p.a-3*p.c ∧ 2*q.b = p.b-p.d ∧ 2*q.c = p.a+p.c ∧ 2*q.d = 3*p.b+p.d := by decide

theorem embed_ring_step (s : Fin 3) (j : Fin 6) : embed (ring s (j+1)) = sixty * embed (ring s j) := by
  let p := ring s j; let q := ring s (j+1)
  obtain ⟨ha,hb,hc,hd⟩ := next_coeffs s j
  have ha' : 2*(q.a : ℝ) = p.a-3*p.c := by exact_mod_cast ha
  have hb' : 2*(q.b : ℝ) = p.b-p.d := by exact_mod_cast hb
  have hc' : 2*(q.c : ℝ) = p.a+p.c := by exact_mod_cast hc
  have hd' : 2*(q.d : ℝ) = 3*p.b+p.d := by exact_mod_cast hd
  have ea : (q.a : ℝ) = (p.a-3*(p.c:ℝ))/2 := by linarith only [ha']
  have eb : (q.b : ℝ) = (p.b-(p.d:ℝ))/2 := by linarith only [hb']
  have ec : (q.c : ℝ) = (p.a+(p.c:ℝ))/2 := by linarith only [hc']
  have ed : (q.d : ℝ) = (3*p.b+(p.d:ℝ))/2 := by linarith only [hd']
  change embed q = sixty * embed p
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,embed,sixty,ea,eb,ec,ed,sqrt_prod] <;>
    ring_nf <;> norm_num [Real.sq_sqrt] <;> ring

theorem embed_ring (s : Fin 3) (j : Fin 6) : embed (ring s j) = sixty^j.val * embed (seed s) := by
  induction j using Fin.induction with
  | zero => simp [ring]
  | succ i ih =>
    have e : i.succ = i.castSucc+1 := Fin.ext (by change i.val+1=(i.val+1)%6; omega)
    rw [e,embed_ring_step,ih,← e]
    simp [pow_succ]; ring

theorem embed_seed : ∀ s : Fin 3,
    embed (seed s) = if s = 0 then star eta else if s = 1 then 1 else eta := by
  intro s; fin_cases s <;> apply Complex.ext <;> norm_num [embed,seed,eta] <;> ring

theorem norm_eta : ‖eta‖ = 1 := by
  have e : embed (seed 2) = eta := embed_seed 2
  rw [← e,← unit_iff]; decide

private theorem eta_mul_star : eta * star eta = 1 := by
  change eta * (starRingEnd ℂ) eta = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_eta]; norm_num

/-- In copy `t` the ring position is *exactly* the `k=t+s` slot; this also
proves the position equalities used in `Glued`. Off-ring equalities need not
be identified. -/
theorem ring_orientation (t : Fin 2) (s : Fin 3) (j : Fin 6) :
    eta^(t.val+1) * embed (ring s j) = sixty^j.val * eta^(t.val+s.val) := by
  rw [embed_ring, embed_seed]
  have h : ∀ s : Fin 3, eta * (if s = 0 then star eta else if s = 1 then 1 else eta) = eta^s.val := by
    intro s; fin_cases s
    · change eta * star eta = eta^0; rw [pow_zero]; exact eta_mul_star
    · simp
    · simp [pow_two]
  rw [pow_add, pow_add, pow_one]; linear_combination (eta^t.val * sixty^j.val) * h s

/-- The angle `h` in radians. The order bounds put `3h` strictly before
one more sixty-degree turn. -/
noncomputable def hAngle : ℝ := eta.arg

theorem eta_eq_exp : eta = Complex.exp ((hAngle : ℂ)*Complex.I) := by
  simpa [hAngle,norm_eta] using (Complex.norm_mul_exp_arg_mul_I eta).symm

private lemma cos_h : Real.cos hAngle = Real.sqrt 33/6 := by
  have hn : eta ≠ 0 := by intro hz; simpa [hz] using norm_eta
  change Real.cos eta.arg = eta.re
  rw [Complex.cos_arg hn,norm_eta,div_one]

theorem cos_two_h : Real.cos (2*hAngle) = 5/6 := by
  rw [Real.cos_two_mul,cos_h]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]

theorem hAngle_bounds : Real.pi/12 < hAngle ∧ hAngle < Real.pi/9 := by
  have hz : 0 ≤ hAngle := Complex.arg_nonneg_iff.mpr (by change 0 ≤ Real.sqrt 3/6; positivity)
  have hpi : hAngle ≤ Real.pi := Complex.arg_le_pi _
  have hp := Real.pi_pos
  have hs3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs33 := Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)
  have hh : hAngle < Real.pi/6 := by
    by_contra! hf
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ Real.pi/6) hpi hf
    rw [cos_h, Real.cos_pi_div_six] at hc
    have H : Real.sqrt 33 ≤ 3*Real.sqrt 3 := by linarith
    have H' := mul_self_le_mul_self (Real.sqrt_nonneg 33) H
    nlinarith only [H',hs3,hs33]
  constructor
  · by_contra! hf
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*hAngle)
      (by linarith : Real.pi/6 ≤ Real.pi) (by linarith only [hf] : 2*hAngle ≤ Real.pi/6)
    rw [cos_two_h,Real.cos_pi_div_six] at hc
    nlinarith [Real.sqrt_nonneg 3]
  · by_contra! hf
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ Real.pi/3)
      (by linarith : 3*hAngle ≤ Real.pi) (by linarith only [hf] : Real.pi/3 ≤ 3*hAngle)
    rw [Real.cos_pi_div_three,Real.cos_three_mul,cos_h] at hc
    nlinarith [congrArg (· * Real.sqrt 33) hs33,Real.sqrt_nonneg 33]

/-- Rigid rotation of the radial determinant. -/
theorem det_mul (r z w : ℂ) : radialDet (r*z) (r*w) = ‖r‖^2 * radialDet z w := by
  simp only [radialDet,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem edge_iff_rotated (r : ℂ) (hr : ‖r‖ = 1) (p q : Quad) : Edge p q ↔
    dist (r*embed p) (r*embed q) = 1 ∧ radialDet (r*embed p) (r*embed q) ≠ 0 := by
  simp only [edge_iff, dist_eq_norm, ← mul_sub, norm_mul, det_mul, hr, one_mul,one_pow]

/-- A palette pulled back from actual positions automatically satisfies the gluing hypothesis,
allowing an arbitrary transformation common to both copies inside `L`. -/
theorem glued_of_positions (L : ℂ → Color → Prop) :
    Glued (fun t p c => L (eta^(t.val+1)*embed p) c) := by
  intro s j c
  simp only [ring_orientation]; rw [show (0 : Fin 2).val + s.succ.val = (1 : Fin 2).val + s.castSucc.val by
    change 0+(s.val+1) = 1+s.val; omega]

#print axioms edge_iff
#print axioms ring_orientation
end SAT
