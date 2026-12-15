import Submission.J.Base

noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {s r c : ℝ} {f : FieldV ι} {u v : Vec ι}

private lemma same_deriv {F G D : ℝ → ℝ}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (D t) t)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (D t) t) (h₀ : F 0 = G 0)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : F x = G x := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt (fun y => F y - G y) 0 t :=
    ((hF t ht).fun_sub (hG t ht)).congr_deriv (sub_self _)
  have hb := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun y => F y - G y) (C := 0) (fun t ht => (h t ht).differentiableAt)
    (fun t ht => by simp [(h t ht).deriv]) (Set.left_mem_Icc.mpr zero_le_one) hx
  simpa [h₀, sub_eq_zero] using hb

private lemma quartic (F V : ℝ → ℝ) (K a b : ℝ)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (V t) t)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt V (K * (a + t*b)^2) t) :
    F 1 - F 0 - V 0 = K * (a^2/2 + a*b/3 + b^2/12) := by
  let U := fun t : ℝ => V 0 + K * (t * a^2 + t^2 * (a*b) + t^3 * (b^2/3))
  let P := fun t : ℝ => F 0 + (t * V 0 + K * (t^2 * (a^2/2) + t^3 * (a*b/3) + t^4 * (b^2/12)))
  have hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, V t = U t := by
    refine same_deriv (D := fun t => K * (a + t*b)^2) hV ?_ (by simp [U])
    intro t _
    have d := hasDerivAt_id' t
    have du := ((d.mul_const (a^2)).add ((d.fun_pow 2).mul_const (a*b))).add
      ((d.fun_pow 3).mul_const (b^2/3))
    exact ((du.const_mul K).const_add (V 0)).congr_deriv (by ring)
  have he : F 1 = P 1 := by
    refine same_deriv hF ?_ (by simp [P]) 1 (Set.right_mem_Icc.mpr zero_le_one)
    intro t ht
    rw [hv t ht]
    have d := hasDerivAt_id' t
    have dp := (((d.fun_pow 2).mul_const (a^2/2)).add ((d.fun_pow 3).mul_const (a*b/3))).add
      ((d.fun_pow 4).mul_const (b^2/12))
    exact (((d.mul_const (V 0)).add (dp.const_mul K)).const_add (F 0)).congr_deriv (by dsimp [U]; ring)
  rw [he]
  dsimp [P]
  ring

private lemma dot_deriv {g : ℝ → Vec ι} {g' : Vec ι} {t : ℝ}
    (h : HasDerivAt g g' t) (z : Vec ι) :
    HasDerivAt (fun x => g x ⬝ᵥ z) (g' ⬝ᵥ z) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun i x => g x i * z i)
    (A' := fun i => g' i * z i) (fun i _ => (hasDerivAt_pi.mp h i).mul_const (z i))

theorem integrate (hf : ContDiff ℝ 2 f) (hs : ∀ p : Pt, ‖p‖ < r → ∀ w,
    DD f p w w ⬝ᵥ pencil u v w = c * raw s w * w.2^2 * raw s p^2) :
    Segment s c r u v f := by
  intro p hp q hq
  let w := p - q
  let Z := pencil u v w
  let γ := fun t : ℝ => q + t • w
  have dγ (t : ℝ) : HasDerivAt γ w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add q
  have hF (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun x => f (γ x) ⬝ᵥ Z) (D₁ f (γ t) w ⬝ᵥ Z) t := by
    exact dot_deriv (((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t (dγ t)) Z
  have hV (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun x => D₁ f (γ x) w ⬝ᵥ Z)
        (c * raw s w * w.2^2 * (raw s q + t * raw s w)^2) t := by
    have hd : Differentiable ℝ (D₁ f) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have h : HasDerivAt (fun x => D₁ f (γ x) w) (DD f (γ t) w w) t := by
      simpa only [Function.comp_apply, map_zero, add_zero] using
        ((hd _).hasFDerivAt.comp_hasDerivAt t (dγ t)).clm_apply (hasDerivAt_const t w)
    have hball : ‖γ t‖ < r := by
      rw [← dist_zero_right, ← Metric.mem_ball] at hp hq ⊢
      exact (convex_ball _ _).add_smul_sub_mem hq hp ht
    have hraw : raw s (γ t) = raw s q + t * raw s w := by
      simp only [γ, raw, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact (dot_deriv h Z).congr_deriv ((hs _ hball w).trans (by rw [hraw]))
  have hγ₁ : γ 1 = p := by simp [γ, w]
  have hγ₀ : γ 0 = q := by simp [γ]
  rw [Taylor, sub_dotProduct, sub_dotProduct]
  simpa only [hγ₁, hγ₀, Z, w, Prod.snd_sub] using quartic (fun x => f (γ x) ⬝ᵥ Z)
    (fun x => D₁ f (γ x) w ⬝ᵥ Z) (c * raw s w * w.2^2) (raw s q) (raw s w) hF hV

end Erdos104.J
