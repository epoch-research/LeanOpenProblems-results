import Submission.Proof.Fejer13

/-! # Cut out an interval using absolutely convergent finite-frequency tests

Windows in the first half-turn can be recovered from estimates on finitely many
Fourier modes, up to thin boundary strips, the remaining half-line (including
all later periods), and an explicit inverse square-root approximation cost.
The weights may be complex and need not be supported inside one period.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Fejer13

noncomputable def radiusDist (c t : ℝ) : ℝ := ‖((t-c : ℝ) : UnitAddCircle)‖

private lemma rd_periodic (c : ℝ) : Function.Periodic (radiusDist c) 1 := by
  intro x
  rw [radiusDist,radiusDist,show x+1-c=(x-c)+1 by ring,AddCircle.coe_add_period]

private lemma rd_lip (c x y : ℝ) : |radiusDist c x-radiusDist c y| ≤ |x-y| := by
  unfold radiusDist
  apply (abs_norm_sub_norm_le ..).trans
  rw [← AddCircle.coe_sub,sub_sub_sub_cancel_right]
  exact QuotientAddGroup.norm_mk_le_norm

private lemma rd_le (c x : ℝ) : radiusDist c x ≤ |x-c| := QuotientAddGroup.norm_mk_le_norm

private lemma rd_eq {c x : ℝ} (h : |x-c| ≤ 1/2) : radiusDist c x = |x-c| := by
  apply (AddCircle.norm_coe_eq_abs_iff _ (one_ne_zero: (1:ℝ) ≠ 0)).mpr
  simpa using h

noncomputable def cap (c r h t : ℝ) : ℝ := max (1-max ((radiusDist c t - r)/h) 0) 0

lemma cap_mem (c r h t : ℝ) : 0 ≤ cap c r h t ∧ cap c r h t ≤ 1 := by
  exact ⟨le_max_right ..,max_le (by linarith [le_max_right ((radiusDist c t-r)/h) 0]) (by norm_num)⟩

lemma cap_periodic (c r h : ℝ) : Function.Periodic (cap c r h) 1 := by
  intro x
  simp only [cap,rd_periodic c x]

lemma cap_lip (c r x y : ℝ) {h : ℝ} (hh : 0<h) : |cap c r h x-cap c r h y| ≤ h⁻¹*|x-y| := by
  apply (abs_max_sub_max_le_abs ..).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  apply (abs_max_sub_max_le_abs ..).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (rd_lip ..) (inv_nonneg.mpr hh.le)

lemma cap_one {c r h x : ℝ} (hh : 0<h) (hx : radiusDist c x ≤ r) : cap c r h x = 1 := by
  simp [cap,max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hh.le)]

lemma cap_zero {c r h x : ℝ} (hh : 0<h) (hx : r+h ≤ radiusDist c x) : cap c r h x = 0 := by
  have hh' : 1 ≤ (radiusDist c x - r)/h := (one_le_div hh).mpr (by linarith)
  unfold cap
  exact max_eq_right (by linarith [le_max_left ((radiusDist c x-r)/h) 0])

/-- The exceptional inputs for an interval `[u,v]` in the first half-turn:
either endpoint seam, or the entire repeat/alias tail. -/
def seam (u v h t : ℝ) : Prop := 1/2 < t ∨ |t-u| ≤ h ∨ |t-v| ≤ h

open scoped Classical in
private lemma cap_ind_error {u v h t : ℝ} (hu : 0≤u) (huv : u≤v) (hv : v≤1/2)
    (hh : 0<h) (ht : 0≤t) :
    |(if u<t ∧ t≤v then 1 else 0) - cap ((u+v)/2) ((v-u)/2) h t| ≤
       if seam u v h t then 1 else 0 := by
  by_cases hi : u<t ∧ t≤v
  · rw [if_pos hi]
    have hd : radiusDist ((u+v)/2) t ≤ (v-u)/2 := (rd_le _ _).trans (abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩)
    rw [cap_one hh hd,sub_self,abs_zero]
    split <;> norm_num
  · rw [if_neg hi,zero_sub,abs_neg,abs_of_nonneg (cap_mem ..).1]
    by_cases hs : seam u v h t
    · simpa [hs] using (cap_mem ((u+v)/2) ((v-u)/2) h t).2
    rw [if_neg hs]
    push Not at hi
    simp only [seam,not_or,not_lt,not_le] at hs
    obtain ⟨ht',hl,hr⟩ := hs
    apply le_of_eq (cap_zero hh _)
    rw [rd_eq (abs_le.mpr ⟨by linarith,by linarith⟩)]
    by_cases hz : t ≤ u
    · rw [abs_of_nonpos (by linarith : t-u ≤ 0)] at hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · specialize hi (lt_of_not_ge hz)
      rw [abs_of_nonneg (by linarith : 0 ≤ t-v)] at hr
      rw [abs_of_nonneg (by linarith)]
      linarith

open scoped Classical in
/-- Sharp interval extraction from Fourier modes. `x i` is a nonnegative
logarithmic coordinate measured in turns. The term `seam` is absolute and
may be estimated by crude integer counting, including all repeat aliases. -/
theorem window {N : ℕ} [NeZero N] (a : ℕ → ℂ) (ha : Summable (fun i => ‖a i‖))
    (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) {u v h E : ℝ}
    (hu : 0≤u) (huv : u≤v) (hv : v≤1/2) (hh : 0<h) (hE : 0≤E)
    (ht : ∀ r ∈ range N, ∀ s ∈ range N,
        ‖∑' i, a i * phase (((r:ℝ) - (s:ℝ))*x i)‖ ≤ E) :
    ‖∑' i, if u < x i ∧ x i ≤ v then a i else 0‖ ≤
      (∑' i, ‖a i‖) * Real.sqrt ((h⁻¹/4)^2*(4/(N:ℝ))) + (N:ℝ)*E +
      ∑' i, if seam u v h (x i) then ‖a i‖ else 0 := by
  let g (t : ℝ) : ℂ := (cap ((u+v)/2) ((v-u)/2) h t : ℝ)
  let b (i : ℕ) : ℂ := if u<x i ∧ x i≤v then a i else 0
  let e (i : ℕ) : ℝ := if seam u v h (x i) then ‖a i‖ else 0
  have hgb (t) : ‖g t‖ ≤ 1 := by
    dsimp only [g]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cap_mem ..).1]
    exact (cap_mem ..).2
  have he (i) : ‖b i - a i * g (x i)‖ ≤ e i := by
    have hl : b i - a i * g (x i) = a i * (((if u<x i ∧ x i≤v then 1 else 0 : ℝ) - cap ((u+v)/2) ((v-u)/2) h (x i) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub,mul_sub,b,g]
      split <;> simp
    have hu' := cap_ind_error hu huv hv hh (hx i)
    rw [hl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hu' (norm_nonneg (a i))).trans_eq (by unfold e; split <;> simp)
  have e0 (i) : 0 ≤ e i := by unfold e; split <;> positivity
  have es : Summable e := Summable.of_nonneg_of_le e0 (fun i => by unfold e; split <;> simp) ha
  have hs := (Summable.of_norm_bounded es he : Summable (fun i => b i - a i*g (x i)))
  have hb : Summable b := Summable.of_norm_bounded ha (fun i => by unfold b; split <;> simp)
  have hc : Summable (fun i => a i*g (x i)) := Summable.of_norm_bounded ha (fun i => by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hgb _) (norm_nonneg _)).trans_eq (mul_one _))
  have hlip (s t : ℝ) : ‖g s-g t‖ ≤ h⁻¹*|s-t| := by
    simpa only [g,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using
      cap_lip ((u+v)/2) ((v-u)/2) s t hh
  have hfreq := real_tsum (N:=N) a ha x g (fun t => congrArg Complex.ofReal (cap_periodic _ _ _ t))
    (inv_nonneg.mpr hh.le) hE hlip hgb ht
  rw [mul_one] at hfreq
  have herr : ‖(∑' i, b i) - ∑' i, a i*g (x i)‖ ≤ ∑' i, e i := by
    rw [← hb.tsum_sub hc]
    exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum he es)
  rw [norm_sub_rev] at herr
  exact (norm_le_norm_add_norm_sub (∑' i, a i*g (x i)) (∑' i, b i)).trans (add_le_add hfreq herr)

end Fejer13
