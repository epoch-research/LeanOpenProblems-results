import Submission.J.Base
noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {S : Set (TrioV ι)} {m o : ι}
variable {s k r c : ℝ} {f : FieldV ι} {t : Tune} {u v : Vec ι}

private lemma deriv_dot {g h : ℝ → Vec ι} {g' h' : Vec ι} {a : ℝ}
    (dg : HasDerivAt g g' a) (dh : HasDerivAt h h' a) :
    HasDerivAt (fun x => g x ⬝ᵥ h x) (g' ⬝ᵥ h a + g a ⬝ᵥ h') a := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A := fun i x => g x i * h x i)
    (fun i _ => (hasDerivAt_pi.mp dg i).fun_mul (hasDerivAt_pi.mp dh i))

private lemma deriv_dot_const {g : ℝ → Vec ι} {g' : Vec ι} {a : ℝ}
    (dg : HasDerivAt g g' a) (z : Vec ι) :
    HasDerivAt (fun x => g x ⬝ᵥ z) (g' ⬝ᵥ z) a := by
  simpa only [dotProduct_zero, add_zero] using deriv_dot dg (hasDerivAt_const a z)

private lemma central_second (K B C : ℝ) :
    deriv (deriv (fun x : ℝ => K * (x^2 * B + x^4 * C))) 0 = K * (2 * B) := by
  have d : deriv (fun x : ℝ => K * (x^2 * B + x^4 * C)) =
      fun x => K * (2 * x * B + 4 * x^3 * C) := by
    funext x
    have dx := hasDerivAt_id' x
    exact ((((dx.fun_pow 2).mul_const B).add ((dx.fun_pow 4).mul_const C)).const_mul K).deriv.trans
      (by norm_num)
  rw [d]
  have dx := hasDerivAt_id' (0 : ℝ)
  exact ((((dx.const_mul 2).mul_const B).add (((dx.fun_pow 3).const_mul 4).mul_const C)).const_mul K).deriv.trans
    (by norm_num)

theorem symbol (hf : ContDiff ℝ 2 f) (hc : Chord s t k m S r f)
    (p : Pt) (hp : ‖p‖ < r) : Symbol s m S t k p (DD f p) := by
  intro x hx j hj
  let w := dir (x j m)
  let γ := fun (v : Pt) (a : ℝ) => p + a • v
  have dγ (v : Pt) (a : ℝ) : HasDerivAt (γ v) v a := by
    simpa only [one_smul] using ((hasDerivAt_id' a).smul_const v).const_add p
  have near (v : Pt) : ∀ᶠ a in 𝓝 (0 : ℝ), ‖γ v a‖ < r :=
    (dγ v 0).continuousAt.norm.eventually (gt_mem_nhds (by simpa [γ] using hp))
  let L := fun a => (f (γ w a) - (2:ℝ) • f p + f (γ (-w) a)) ⬝ᵥ x j
  have he : L =ᶠ[𝓝 0] fun a => k * centralDiff s t j (x j m) p a := by
    filter_upwards [near w, near (-w)] with a ha hb
    simp only [L, γ, smul_neg, ← sub_eq_add_neg] at hb ⊢
    exact hc x hx j hj p hp a ha hb
  let V := fun (v : Pt) (a : ℝ) => D₁ f (γ v a) v
  let L' := fun a => (V w a + V (-w) a) ⬝ᵥ x j
  have df (v : Pt) (a : ℝ) : HasDerivAt (fun b => f (γ v b)) (V v a) a :=
    ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt a (dγ v a)
  have dL : deriv L = L' := funext fun a =>
    (deriv_dot_const (((df w a).sub_const ((2:ℝ) • f p)).fun_add (df (-w) a)) (x j)).deriv
  have dV (v : Pt) : HasDerivAt (V v) (DD f p v v) 0 := by
    have hd : Differentiable ℝ (D₁ f) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    simpa only [V, γ, Function.comp_apply, zero_smul, add_zero, map_zero] using
      ((hd _).hasFDerivAt.comp_hasDerivAt 0 (dγ v 0)).clm_apply (hasDerivAt_const 0 v)
  have h := he.deriv.deriv_eq
  unfold centralDiff at h
  rw [dL, show deriv L' 0 = _ from (deriv_dot_const ((dV w).fun_add (dV (-w))) (x j)).deriv,
    central_second] at h
  simp only [map_neg, neg_apply, neg_neg, add_dotProduct] at h
  change DD f p w w ⬝ᵥ x j = _
  linarith only [h]

private lemma moving_base (hf : ContDiff ℝ 2 f) (hr : 0 < r) (hg : Segment s 0 r u v f)
    (p : Pt) (hp : ‖p‖ < r) (e : Pt) :
    Taylor f 0 p ⬝ᵥ pencil u v e = -(DD f 0 e p ⬝ᵥ pencil u v p) := by
  let q := fun a : ℝ => a • e
  have dq : HasDerivAt q e 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const e
  have q₀ : q 0 = 0 := zero_smul _ _
  have df : HasDerivAt (fun a => f (q a)) (D₁ f 0 e) 0 := by
    rw [← q₀]
    exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt 0 dq
  have dD : HasDerivAt (fun a => D₁ f (q a)) (DD f 0 e) 0 := by
    have hd : Differentiable ℝ (D₁ f) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    rw [← q₀]
    exact (hd _).hasFDerivAt.comp_hasDerivAt 0 dq
  have dT : HasDerivAt (fun a => Taylor f (q a) p) (-(DD f 0 e p)) 0 := by
    apply ((df.const_sub (f p)).fun_sub (dD.clm_apply (dq.const_sub p))).congr_deriv
    simp only [q₀, sub_zero, map_neg]
    abel
  have dZ : HasDerivAt (fun a => pencil u v (p - q a)) (-(pencil u v e)) 0 := by
    have d := hasDerivAt_id' (0:ℝ)
    simp only [pencil, q, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    apply ((((d.mul_const e.1).const_sub p.1).smul_const u).fun_add
      (((d.mul_const e.2).const_sub p.2).smul_const v)).congr_deriv
    simp only [one_mul, neg_smul]
    abel
  have he : (fun a => Taylor f (q a) p ⬝ᵥ pencil u v (p - q a)) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    have hn : ‖q 0‖ < r := by simpa [q₀] using hr
    filter_upwards [dq.continuousAt.norm.eventually (gt_mem_nhds hn)] with a ha
    simp [hg p hp (q a) ha]
  have h := (deriv_dot dT dZ).unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq he)
  simp only [q₀, sub_zero, neg_dotProduct, dotProduct_neg] at h
  linarith only [h]

theorem remainder (hf : ContDiff ℝ 2 f) (hr : 0 < r) (hg : Segment s 0 r u v f)
    (hs : ∀ w, DD f 0 w w ⬝ᵥ pencil u v w = 0)
    (p : Pt) (hp : ‖p‖ < r) (e : Pt) :
    (Taylor f 0 p - (1/2 : ℝ) • DD f 0 p p) ⬝ᵥ pencil u v e = 0 := by
  have symm : DD f 0 p e = DD f 0 e p :=
    (hf.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) p e
  have Za : pencil u v (p + e) = pencil u v p + pencil u v e := by
    simp only [pencil, Prod.fst_add, Prod.snd_add, add_smul]; abel
  have Zb : pencil u v (p - e) = pencil u v p - pencil u v e := by
    simp only [pencil, Prod.fst_sub, Prod.snd_sub, sub_smul]; abel
  have ha := hs (p + e)
  have hb := hs (p - e)
  rw [Za, dotProduct_add] at ha
  rw [Zb, dotProduct_sub] at hb
  simp only [map_add, map_sub, add_apply, sub_apply, symm, add_dotProduct, sub_dotProduct] at ha hb
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, moving_base hf hr hg p hp e]
  linarith only [ha, hb, hs e]

end Erdos104.J
