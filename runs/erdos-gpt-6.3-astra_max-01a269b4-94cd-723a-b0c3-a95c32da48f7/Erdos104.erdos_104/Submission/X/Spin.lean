import Submission.X.Base
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

lemma distN_lim (z : Lens Y C F) : Tendsto (distN z) z.U (𝓝 1) := by
  have hc : Continuous (fun x : Pt => len (north - x)) := by unfold len A.sq; fun_prop
  have h := (hc.tendsto _).comp (root_zero z)
  rw [sub_zero, show len north = 1 by norm_num [len, A.sq, north]] at h
  exact h

lemma distN_rate (z : Lens Y C F) : Tendsto (fun i => (distN z i - 1)/q z i) z.U (𝓝 0) := by
  have hy : Tendsto (fun i => (M.z (q z i) (root z i)).2) z.U (𝓝 0) :=
    (chart_zero (z := z) z.good).snd_nhds
  have h := (hy.const_mul (-2)).div ((distN_lim z).add_const 1) (by norm_num)
  rw [mul_zero, zero_div] at h
  refine h.congr fun i => ?_
  have hq := qpos z i
  have hd : 0 < distN z i + 1 := add_pos_of_nonneg_of_pos (len_nn _) one_pos
  have hs : distN z i ^ 2 - 1 = -2 * q z i * (M.z (q z i) (root z i)).2 := by
    rw [distN, sq_len]
    simp only [A.sq, north, Prod.fst_sub, Prod.snd_sub, M.z]
    field_simp
    ring
  rw [Pi.div_apply, div_eq_div_iff hd.ne' hq.ne']
  linear_combination -hs

lemma axis_lim (z : Lens Y C F) : Tendsto (axis z) z.U (𝓝 north) := by
  have h := ((distN_lim z).inv₀ one_ne_zero).smul ((root_zero z).const_sub north)
  rw [sub_zero, inv_one, one_smul] at h
  exact h

lemma axis_unit (z : Lens Y C F) : ∀ᶠ i in z.U, A.sq (axis z i) = 1 := by
  filter_upwards [(distN_lim z).eventually_ne one_ne_zero] with i hi
  calc
    A.sq (axis z i) = (distN z i)⁻¹ ^ 2 * A.sq (north - root z i) := by
      simp only [A.sq, axis, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]
    _ = 1 := by rw [← sq_len, ← distN, ← mul_pow, inv_mul_cancel₀ hi, one_pow]

lemma turn_pole (z : Lens Y C F) : ∀ᶠ i in z.U, turn z i north = (0, distN z i) := by
  filter_upwards [(distN_lim z).eventually_ne one_ne_zero] with i hi
  change M.RoughAux.spin (axis z i) (north - root z i) = _
  apply Prod.ext
  · simp only [M.RoughAux.spin, det, axis, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · change dot (north - root z i) (axis z i) = distN z i
    calc
      _ = (distN z i)⁻¹ * A.sq (north - root z i) := by
        simp only [dot, axis, A.sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      _ = _ := by rw [← sq_len, ← distN, pow_two, ← mul_assoc, inv_mul_cancel₀ hi, one_mul]

lemma turn_lim {b : ℕ → Pt} {c : Pt} (hb : Tendsto b z.U (𝓝 c)) : Tendsto (fun i => turn z i (b i)) z.U (𝓝 c) := by
  have hc : Continuous (fun x : Pt × Pt => M.RoughAux.spin x.1 x.2) := by
    unfold M.RoughAux.spin det dot; fun_prop
  have h := (hc.tendsto _).comp ((axis_lim z).prodMk_nhds (hb.sub (root_zero z)))
  have he : M.RoughAux.spin north (c - 0) = c := by simp [M.RoughAux.spin, det, dot]
  rw [he] at h
  exact h

lemma turn_inc (f : Touch l) : ∀ᶠ i in z.U, Cu.eqOne (centerAt l i) (rot z i (f.e i)) := by
  filter_upwards [axis_unit z, inc f] with i hu hi
  change A.sq (rot z i (f.e i) - centerAt l i) = 1
  rw [rot, centerAt, turn, turn, M.RoughAux.place_sub, M.RoughAux.spin_sq hu]
  exact hi

lemma turn_area (f : Touch l) : ∀ᶠ i in z.U, area f i =
    det ((0,distN z i) - rot z i (f.e i)) (centerAt l i - rot z i (f.e i)) := by
  filter_upwards [axis_unit z, turn_pole z] with i hu hp
  rw [← hp]
  simp only [rot, centerAt, turn, M.RoughAux.place_sub, M.RoughAux.spin_det hu]
  simp only [area, atTouch, M.w, det, north, Prod.fst_sub, Prod.snd_sub]
  ring

end Erdos104.Flex
