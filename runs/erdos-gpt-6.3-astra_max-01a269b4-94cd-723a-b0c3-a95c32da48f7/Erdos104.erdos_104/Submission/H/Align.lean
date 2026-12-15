import Submission.H.Axis

/-! A gate of vanishing slope width compares the tent fields of two active lines. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

namespace AlignAux
variable {l b t : Line z} {i : R} {m u v : ℝ}

lemma sep (hm : Seen z i m) (hl : l.role ≠ i) : 1 ≤ a.K * |l.m - m| := by
  have hk := zero_lt_one.trans_le a.hk
  rw [← div_le_iff₀' hk]
  by_contra! h
  obtain ⟨_,hs⟩ := hm
  obtain ⟨t,_,ht,_,htm⟩ := (hs _ (sub_pos.mpr h)).witness
  have hh := (div_le_iff₀' hk).mpr (Line.sep (show l.role ≠ t.role by rwa [ht]))
  rw [abs_sub_comm t.m] at htm
  linarith only [hh, htm, abs_sub_le l.m m t.m]

lemma sep_ne (hm : Seen z i m) (hl : l.role ≠ i) : l.m - m ≠ 0 := by
  intro h
  have H := sep hm hl
  rw [h, abs_zero, mul_zero] at H
  norm_num at H

lemma pull {c : ℝ} (hc : 1 ≤ a.K * |c|) (w : ℝ) : |w| ≤ a.K * |c * w| := by
  rw [abs_mul, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) hc

lemma cross (h : l.role ≠ t.role) : (l.m - t.m) * l.inter t = t.b - l.b :=
  mul_div_cancel₀ _ (sub_ne_zero.mpr (Line.ne h))

/-- Support of either tent bounds both crossing coordinates. -/
lemma support (l b : Line z) (x r : ℝ) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : Line z, l.role ≠ t.role → b.role ≠ t.role →
      tent x r (l.inter t) ≠ 0 → |l.inter t| + |b.inter t| ≤ B := by
  have hk := zero_lt_one.trans_le a.hk
  refine ⟨r + |x| + a.K * ((a.K+a.K) * (r+|x|) + |l.b-b.b|), by positivity, ?_⟩
  intro t hl hb ht
  have hx : |l.inter t| ≤ r + |x| := by
    have hr' : |l.inter t - x| ≤ r := le_of_not_gt fun h =>
      ht (max_eq_left (sub_nonpos.mpr h.le))
    linarith only [hr', abs_sub_abs_le_abs_sub (l.inter t) x]
  refine add_le_add hx ((pull (Line.sep hb) _).trans (mul_le_mul_of_nonneg_left ?_ hk.le))
  rw [cross hb, show t.b - b.b = (l.m - t.m) * l.inter t + (l.b-b.b) by rw [cross hl]; ring]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add l.mag t.mag)) hx (abs_nonneg _) (by positivity)

lemma error (hl : l.role ≠ t.role) (hb : b.role ≠ t.role)
    (hu : (b.m - m) * u = l.m - m) (hv : (b.m - m) * v = l.b - b.b) :
    (b.m - m) * (b.inter t - (u*l.inter t + v)) = (t.m - m) * (b.inter t - l.inter t) := by
  rw [mul_sub, mul_add, ← mul_assoc, hu, hv]
  linear_combination cross hb - cross hl

lemma compare (hm : Seen z i m) (hl : l.role ≠ i) (hb : b.role ≠ i)
    (hu : (b.m - m) * u = l.m - m) (hv : (b.m - m) * v = l.b - b.b)
    (x r : ℝ) (hr : 0 < r) :
    ∃ E S : ℝ, 0 < S ∧ ∀ δ : ℝ, 0 < δ → ∀ g : Line z → ℝ,
      (∀ t, 0 ≤ g t ∧ (g t ≠ 0 → t.Active ∧ t.role = i ∧ |t.m - m| < δ)) →
      ∀ t, |Z.cone b (u*x+v) (|u| *r) g t - |u| * Z.cone l x r g t| ≤
        E * δ * Z.cone l 0 S g t := by
  have hk := zero_lt_one.trans_le a.hk
  obtain ⟨B,hB,h₁⟩ := support l b x r hr
  obtain ⟨D,hD,h₂⟩ := support b l (u*x+v) (|u| *r)
    (mul_pos (abs_pos.mpr (right_ne_zero_of_mul (hu.trans_ne (sep_ne hm hl)))) hr)
  refine ⟨a.K * (B+D), B+D+1, by positivity, ?_⟩
  intro δ hδ g hg t
  by_cases h : g t = 0
  · simp [Z.cone,h]
  obtain ⟨_,hi,ht⟩ := (hg t).2 h
  have hl' : l.role ≠ t.role := by rwa [hi]
  have hb' : b.role ≠ t.role := by rwa [hi]
  simp only [Z.cone, if_neg hl', if_neg hb', ← mul_assoc, ← sub_mul, abs_mul,
    abs_of_nonneg (hg t).1]
  apply mul_le_mul_of_nonneg_right _ (hg t).1
  by_cases hs : tent x r (l.inter t) ≠ 0 ∨ tent (u*x+v) (|u| *r) (b.inter t) ≠ 0
  · have H : |l.inter t| + |b.inter t| ≤ B+D := by
      rcases hs with h | h
      · exact (h₁ t hl' hb' h).trans (le_add_of_nonneg_right hD)
      · rw [add_comm]; exact (h₂ t hb' hl' h).trans (le_add_of_nonneg_left hB)
    have H₁ : 1 ≤ tent 0 (B+D+1) (l.inter t) := by
      apply le_max_of_le_right
      rw [sub_zero]
      linarith only [H, abs_nonneg (b.inter t)]
    have H₂ : |b.inter t - l.inter t| ≤ B+D := by
      rw [abs_sub_comm]; exact (abs_sub _ _).trans H
    rw [← tent_iso x r u v]
    refine (tent_dist _ _ _ _).trans ((pull (sep hm hb) _).trans ?_)
    rw [error hl' hb' hu hv, abs_mul]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) H₁)
    rw [mul_assoc a.K (B+D), mul_comm (B+D) δ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ht.le H₂ (abs_nonneg _) hδ.le) hk.le
  · push Not at hs
    rw [hs.1, hs.2, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_max_left _ _)

lemma sum_est {f g e : Line z → ℝ} {p q c : ℝ}
    (hf : Z.Sum f p) (hg : Z.Sum g q) (he : Z.Sum e c)
    (h : ∀ t, |f t - g t| ≤ e t) : |p - q| ≤ c := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨hf.mono (hg.add he) (fun t => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h t)).1),
    hg.mono (hf.add he) (fun t => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h t)).2)⟩

/-- Use one gate per width, so the rate ratios work simultaneously for every tent. -/
lemma ratios (hg : Gates z) (al : l.Active) (ab : b.Active)
    (hm : Seen z i m) (hl : l.role ≠ i) (hb : b.role ≠ i)
    (hu : (b.m - m) * u = l.m - m) (hv : (b.m - m) * v = l.b - b.b) :
    ∃ w : ℝ → ℝ, ∀ x r : ℝ, 0 < r →
      Tendsto (fun δ => w δ * b.θ (u*x+v) (|u| * r)) (𝓝[>] 0) (𝓝 (|u| * l.θ x r)) := by
  have gate (δ : ℝ) (hδ : 0 < δ) : ∃ (g : Line z → ℝ) (p q : ℝ),
      (∀ t, 0 ≤ g t ∧ (g t ≠ 0 → t.Active ∧ t.role = i ∧ |t.m - m| < δ)) ∧
      0 < p ∧ Rate l g p ∧ Rate b g q := by
    obtain ⟨g,hs,hr⟩ := hg i m hm δ hδ
    obtain ⟨p,hp,h₁⟩ := hr l al hl
    obtain ⟨q,_,h₂⟩ := hr b ab hb
    exact ⟨g,p,q,hs,hp,h₁,h₂⟩
  choose! g p q h using gate
  refine ⟨fun δ => q δ / p δ, ?_⟩
  intro x r hr
  have hu' := right_ne_zero_of_mul (hu.trans_ne (sep_ne hm hl))
  obtain ⟨E,S,hS,hc⟩ := compare hm hl hb hu hv x r hr
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := (hi.const_mul E).mul_const (l.θ 0 S)
  rw [mul_zero, zero_mul] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨hs,hp,h₁,h₂⟩ := h δ hδ
  have H := sum_est (h₂ (u*x+v) _ (mul_pos (abs_pos.mpr hu') hr))
    ((h₁ x r hr).mul |u|) ((h₁ 0 S hS).mul (E*δ)) (hc δ hδ _ hs)
  rw [Real.dist_eq, show q δ / p δ * b.θ (u*x+v) (|u| * r) - |u| * l.θ x r =
    (b.θ (u*x+v) (|u| * r) * q δ - |u| * (l.θ x r * p δ)) / p δ by field_simp,
    abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_assoc (E*δ)]
  exact H

/-- A positive test on the target fixes the limiting ratio; a positive test on
    the source then ensures this limit does not vanish. -/
lemma exact_move {f g : Field1} (hf : Smooth f) (hg : Smooth g) (hu : u ≠ 0)
    {w : ℝ → ℝ} (h : ∀ x r : ℝ, 0 < r →
      Tendsto (fun δ => w δ * g (u*x+v) (|u| * r)) (𝓝[>] 0) (𝓝 (|u| * f x r))) :
    Move f g u v := by
  have hp := abs_pos.mpr hu
  obtain ⟨y,s,hs,hg'⟩ := hg.nz
  have hw := h ((y-v)/u) _ (div_pos hs hp)
  rw [mul_div_cancel₀ _ hu, sub_add_cancel, mul_div_cancel₀ _ hp.ne'] at hw
  let d := |u| * f ((y-v)/u) (s/|u|) / g y s
  have hd : Tendsto w (𝓝[>] 0) (𝓝 d) := by
    simpa only [mul_div_cancel_right₀ _ hg'.ne'] using hw.div_const (g y s)
  have eq (x r : ℝ) (hr : 0 < r) : d * g (u*x+v) (|u| * r) = |u| * f x r :=
    tendsto_nhds_unique (hd.mul_const _) (h x r hr)
  obtain ⟨x,r,hr,hf'⟩ := hf.nz
  have hd' : 0 < d := pos_of_mul_pos_left (by rw [eq x r hr]; exact mul_pos hp hf')
    (hg.nn (u*x+v) _ (mul_pos hp hr))
  refine ⟨hu, |u| / d, div_pos hp hd', ?_⟩
  intro x r hr
  apply mul_left_cancel₀ hd'.ne'
  rw [eq x r hr, ← mul_assoc, mul_div_cancel₀ _ hd'.ne']

end AlignAux

open AlignAux in
theorem align (ho : Opened z) (hg : Gates z) : Align z := by
  intro l b al ab i m hm hl hb
  have h := sep_ne hm hb
  obtain ⟨w,hw⟩ := ratios hg al ab hm hl hb (mul_div_cancel₀ _ h) (mul_div_cancel₀ _ h)
  exact exact_move (ho l al).1 (ho b ab).1 (div_ne_zero (sep_ne hm hl) h) hw

end Erdos104.H
