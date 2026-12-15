import Submission.X.Base
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

-- At a steep placement the coordinate bound forces γ to vanish. Since the
-- normal stays bounded, this would force the limiting denominator to vanish.
private lemma top_placement (ht : a.T = some t) (hm : ¬Mixed t) (f : Touch l)
    (hd : den a.s l.m ≠ 0) : ∀ᶠ i in z.U, len (ctrOf l i - north) ≤ a.K * q z i := by
  have hp := Ve.place ht f
  cases hs : t l.role with
  | top => rw [hs] at hp; exact hp
  | bot => exact (hm ⟨_,hs⟩).elim
  | steep =>
    rw [hs] at hp
    have hg : Tendsto (gam f) z.U (𝓝 0) := by
      have he := z.small.mul_const a.K
      rw [zero_mul] at he
      refine squeeze_zero_norm' ?_ he
      filter_upwards [hp, coord f, divr_ne f] with i hi hc hn
      change q z i ≤ (scene z i).ε * |area f i| at hi
      rw [Real.norm_eq_abs, gam, abs_div, abs_of_pos (qpos z i),
        div_le_iff₀ (abs_pos.mpr hn), mul_assoc]
      exact hi.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hc.2) (scene z i).hε.le)
    have hz := tendsto_nhds_unique (normalY f) (hg.mul (normal_bd f).tend.snd_nhds)
    rw [zero_mul] at hz
    exact (hd hz).elim

private lemma top_area (f : Touch l) (hd : den a.s l.m ≠ 0)
    (hc : Tendsto (ctrOf l) z.U (𝓝 north)) :
    Tendsto (fun i => area f i / q z i) z.U (𝓝 (l.m / den a.s l.m)) := by
  have hn : Tendsto (fun i => (normal f i).2) z.U (𝓝 1) := by
    have h := hc.sub (pt_zero (z := z) f.mem)
    rw [sub_zero] at h
    exact h.snd_nhds
  have hg : Tendsto (gam f) z.U (𝓝 (den a.s l.m)) := by
    have h := (normalY f).div hn one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually_ne one_ne_zero] with i hi
    exact mul_div_cancel_right₀ _ hi
  refine ((rate f).div hg hd).congr' ?_
  filter_upwards [divr_ne f] with i hi
  exact div_div_div_cancel_right₀ hi _ _

private lemma face_len {s : Filter ℕ} {b : ℕ → Pt} {c : Pt} (hb : Tendsto b s (𝓝 c)) :
    Tendsto (fun i => len (b i)) s (𝓝 (len c)) :=
  ((hb.fst_nhds.pow 2).add (hb.snd_nhds.pow 2)).sqrt

-- Changing the base point in the area formula introduces a determinant
-- with one factor tending to zero and the other bounded by K*q.
private lemma face_coord (c p r : Pt) (d q : ℝ) :
    -(M.RoughAux.place r (d⁻¹ • (north-r)) c).1 / q =
      (M.w c p / q + det (p-r) (c-north) / q) / d := by
  simp only [M.RoughAux.place, M.RoughAux.spin, det, north, M.w, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma top_den (ht : a.T = some t) (hm : ¬Mixed t) (f : Touch l) (hd : den a.s l.m ≠ 0) :
    Tendsto (ctrOf l) z.U (𝓝 north) ∧
    Tendsto (fun i => -(centerAt l i).1/q z i) z.U (𝓝 (l.m/den a.s l.m)) := by
  have hp := top_placement ht hm f hd
  have hc : Tendsto (ctrOf l) z.U (𝓝 north) := by
    have hq := (small_q z ht).const_mul a.K
    rw [mul_zero] at hq
    have he : Tendsto (fun i => ctrOf l i - north) z.U (𝓝 0) :=
      squeeze_zero_norm' (hp.mono fun _ hi => (len_norm _).1.trans hi) hq
    simpa only [sub_add_cancel, zero_add] using he.add_const north
  refine ⟨hc, ?_⟩
  have hn := face_len ((root_zero z).const_sub north)
  rw [sub_zero, show len north = 1 by norm_num [north,len,A.sq]] at hn
  have herr : Tendsto (fun i => det (atTouch f i - root z i) (ctrOf l i - north) / q z i)
      z.U (𝓝 0) := by
    have he := (face_len ((pt_zero (z := z) f.mem).sub (root_zero z))).mul_const a.K
    rw [sub_zero, len_zero, zero_mul] at he
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hp] with i hi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (qpos z i), div_le_iff₀ (qpos z i), mul_assoc]
    exact (A.det_le _ _).trans (mul_le_mul_of_nonneg_left hi (len_nn _))
  have h := ((top_area f hd hc).add herr).div hn one_ne_zero
  rw [add_zero, div_one] at h
  exact h.congr fun i => (face_coord (ctrOf l i) (atTouch f i) (root z i) (distN z i) (q z i)).symm

end Erdos104.Flex
