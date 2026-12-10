import Submission.LineQuartic

/-! # Recovering both sites from an irreducible chord-pair composition -/
noncomputable section
open Polynomial
namespace Erdos104.LineQuartic

variable {F : Type*} [Field F] [CharZero F]

private def Q (a b c : F) : F[X] := C a * X^4 + C b * X^2 + C c

private lemma assoc_shifted {s t a b c a' b' c' : F} (ha : a ≠ 0)
    (h : Associated (taylor s (Q a b c)) (taylor t (Q a' b' c'))) :
    s=t ∧ ∃ r : F, r ≠ 0 ∧ a*r=a' ∧ b*r=b' ∧ c*r=c' := by
  obtain ⟨U,h⟩ := h
  let r := (U : F[X]).coeff 0
  have hUr : (U : F[X])=C r := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit U.isUnit)
  have hr : r ≠ 0 := by intro e; apply U.ne_zero; rw [hUr,e,map_zero]
  rw [hUr] at h
  have hh := congrArg (Polynomial.taylor (-t)) h
  simp only [taylor_mul,taylor_C,taylor_taylor,neg_add_cancel,taylor_zero] at hh
  have h3 := congrArg (fun P : F[X] => P.coeff 3) hh
  generalize hk : -t+s=k at h3
  simp only [Q,coeff_mul_C,map_add,taylor_mul,taylor_C,taylor_X_pow,
    coeff_add,coeff_C_mul,coeff_X_add_C_pow,coeff_C,coeff_X_pow] at h3
  norm_num [Nat.choose,ha,hr] at h3
  have hst : s=t := by linear_combination hk + h3
  subst t
  rw [neg_add_cancel,taylor_zero] at hh
  refine ⟨rfl,r,hr,?_,?_,?_⟩
  · simpa [Q,coeff_mul_C,coeff_X_pow] using congrArg (fun P : F[X] => P.coeff 4) hh
  · simpa [Q,coeff_mul_C,coeff_X_pow] using congrArg (fun P : F[X] => P.coeff 2) hh
  · simpa [Q,coeff_mul_C,coeff_X_pow] using congrArg (fun P : F[X] => P.coeff 0) hh

private abbrev i := algebraMap ℂ[X] (RatFunc ℂ)

def HH (u v s w : ℝ) := (H (u:ℂ) v s w).map i

private lemma HH_expr (u v s w : ℝ) : HH u v s w = taylor (i (-C (s:ℂ)))
    (Q (i (E₂ (u:ℂ) v s w)) (i (E₁ (u:ℂ) v s w)) (i (E₀ (u:ℂ) v s w))) := by
  change ((Polynomial.taylor _ (core (u:ℂ) v s w)).map i) = _
  rw [map_taylor]; simp [core,Q]

private def B (u v : ℂ) : ℂ[X] := (C 4 - A u v) * A u v

/-- The x-discriminant square class contains the first argument's two nonreal poles. -/
private lemma discr_squareclass (u v s w : ℝ) (hd : s ≠ u) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : RatFunc ℂ, g ≠ 0 ∧
      (i (E₁ (u:ℂ) v s w)) ^2 - 4 * i (E₂ (u:ℂ) v s w)*i (E₀ (u:ℂ) v s w) =
        g^2 * i (B (u:ℂ) v) := by
  let g := C (4*((s:ℂ)-u)*v) * f (u:ℂ) v w
  refine ⟨i g, ?_, ?_⟩
  · apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
    have hA : A (u:ℂ) v ≠ 0 := by
      have h : (A (u:ℂ) v).natDegree=2 := by unfold A; compute_degree!
      intro e; simp [e] at h
    have hd' : (s:ℂ) - u ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hd
    have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
    have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw
    exact mul_ne_zero (C_ne_zero.mpr <| mul_ne_zero (mul_ne_zero (by norm_num) hd') hv')
      (mul_ne_zero (C_ne_zero.mpr <| mul_ne_zero (by norm_num) (pow_ne_zero _ hw')) hA)
  · simpa only [map_sub,map_mul,map_pow,map_ofNat,g,B] using congrArg i (disc_factor (u:ℂ) v s w)

private lemma recover_first_aux {u v s w U V S W : ℝ}
    (hd : s ≠ u) (hv : v ≠ 0) (hw : w ≠ 0) (hD : S ≠ U) (hV : V ≠ 0) (hW : W ≠ 0)
    {r : RatFunc ℂ}
    (h2 : i (E₂ (u:ℂ) v s w)*r=i (E₂ (U:ℂ) V S W))
    (h1 : i (E₁ (u:ℂ) v s w)*r=i (E₁ (U:ℂ) V S W))
    (h0 : i (E₀ (u:ℂ) v s w)*r=i (E₀ (U:ℂ) V S W)) : u=U ∧ v^2 ≤ V^2 := by
  obtain ⟨g,hg,hh⟩ := discr_squareclass u v s w hd hv hw
  obtain ⟨G,hG,hH⟩ := discr_squareclass U V S W hD hV hW
  let D := B (u:ℂ) v
  let D' := B (U:ℂ) V
  have he : r^2*g^2*i D = G^2*i D' := by
    rw [mul_assoc,← hh,← hH,← h2,← h1,← h0]; ring
  have he'sq : (r*g*i D/G)^2 = i (D*D') := by
    rw [map_mul,div_pow,div_eq_iff (pow_ne_zero 2 hG)]
    linear_combination i D * he
  let z : ℂ := u+v*Complex.I
  have ha : (A (u:ℂ) v).eval z=0 := by simp [A,z,mul_pow,Complex.I_sq]
  have hz : D.eval z=0 := by simp [D,B,ha]
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv
  have hzD : D.derivative.eval z ≠ 0 := by
    simp [D,B,derivative_mul,A,derivative_pow,z,mul_pow,Complex.I_sq,hv',Complex.I_ne_zero]
  have hD' : D'.eval z=0 := by
    by_contra h
    exact not_sq_of_simple z (show (D*D').eval z=0 by simp [hz])
      (show (D*D').derivative.eval z ≠ 0 by simpa [derivative_mul,hz] using mul_ne_zero hzD h) _ he'sq
  have hass : (A (U:ℂ) V).eval z=0 ∨ (A (U:ℂ) V).eval z=4 := by
    simp only [D',B,eval_mul,eval_sub,eval_C,mul_eq_zero,sub_eq_zero] at hD'
    exact hD'.elim (fun h ↦ Or.inr h.symm) Or.inl
  have hi : ((A (U:ℂ) V).eval z).im=2*(u-U)*v := by
    simp [A,z,pow_two,Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im]; ring
  have hu : u=U := by
    have h := hass.elim (fun h => congrArg Complex.im h) (fun h => by simpa using congrArg Complex.im h)
    rw [hi] at h; simp at h
    exact sub_eq_zero.mp (h.resolve_right hv)
  subst U
  have hr : ((A (u:ℂ) V).eval z).re = V^2-v^2 := by
    simp [A,z,mul_pow,Complex.I_sq,← Complex.ofReal_pow]; ring
  refine ⟨rfl,?_⟩
  rcases hass with h | h <;> rw [h] at hr <;> norm_num at hr <;> linarith

private lemma assoc_params {u v s w U V S W : ℝ}
    (hd : s ≠ u) (hv : v ≠ 0) (hw : w ≠ 0) (hD : S ≠ U) (hV : V ≠ 0) (hW : W ≠ 0)
    (h : Associated (HH u v s w) (HH U V S W)) :
    s=S ∧ u=U ∧ v^2 ≤ V^2 ∧
    E₂ (u:ℂ) v s w * E₁ (U:ℂ) V S W = E₂ (U:ℂ) V S W * E₁ (u:ℂ) v s w := by
  rw [HH_expr,HH_expr] at h
  have ha : i (E₂ (u:ℂ) v s w) ≠ 0 := by
    apply (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr
    obtain ⟨ξ,_,hξ⟩ := lead_times_const_simple u v s w hd hv hw
    intro e; simp [e] at hξ
  obtain ⟨hs,r,_,h2,h1,h0⟩ := assoc_shifted ha h
  replace hs : s=S := by
    replace hs := RatFunc.algebraMap_injective ℂ hs
    simpa using hs
  obtain ⟨hu,hvV⟩ := recover_first_aux hd hv hw hD hV hW h2 h1 h0
  refine ⟨hs,hu,hvV,?_⟩
  apply RatFunc.algebraMap_injective ℂ
  change i _ = i _
  rw [map_mul,map_mul,← h2,← h1]; ring

/-- Unlike their projections to either axis, distinct proper sites never give the same
positive-height composition (up to the usual rational coefficient scaling). -/
lemma params_of_associated {u v s w U V S W : ℝ}
    (hd : s ≠ u) (hv : 0 < v) (hw : 0 < w) (hD : S ≠ U) (hV : 0 < V) (hW : 0 < W)
    (h : Associated (HH u v s w) (HH U V S W)) : u=U ∧ v=V ∧ s=S ∧ w=W := by
  obtain ⟨hs,hu,hVle,hct⟩ := assoc_params hd hv.ne' hw.ne' hD hV.ne' hW.ne' h
  have hVge := (assoc_params hD hV.ne' hW.ne' hd hv.ne' hw.ne' h.symm).2.2.1
  have hvV : v=V := by nlinarith
  subst U; subst S; subst V
  let z : ℂ := u+v*Complex.I
  have ha : (A (u:ℂ) v).eval z=0 := by simp [A,z,mul_pow,Complex.I_sq]
  have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have he (c:ℂ) : (E₂ (u:ℂ) v s c).eval z = (4*(v:ℂ)^2)^2 := by simp [E₂,e,b,ha]
  have h1 (c:ℂ) : (E₁ (u:ℂ) v s c).eval z = 2*c^2*(4*(v:ℂ)^2)^2 := by simp [E₁,f,ha,he]
  have hct := congrArg (Polynomial.eval z) hct
  simp only [eval_mul,he,h1] at hct
  have hn : (4*(v:ℂ)^2)^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv'))
  replace hct := mul_left_cancel₀ hn hct
  replace hct := mul_right_cancel₀ hn hct
  replace hct := mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0) hct
  replace hct : W^2=w^2 := by exact_mod_cast hct
  exact ⟨rfl,rfl,rfl,by nlinarith⟩

end Erdos104.LineQuartic
