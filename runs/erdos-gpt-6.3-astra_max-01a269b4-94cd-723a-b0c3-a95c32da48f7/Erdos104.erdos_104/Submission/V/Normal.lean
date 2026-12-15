import Submission.V.Points
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
variable {Q : ℝ} {u : R → ℝ}

lemma oriented (z : Lens Y C F) : ∃ u, Oriented z u := by
  -- Choose the sign of the denominator at the root, once per role.
  let d (j : R) (i : ℕ) :=
    let c := M.u (scene z i).d (z.e i) j
    q z i * (c.2 - (root z i).2) + a.s * M.w c (root z i)
  have signs : ∀ j, ∃ c : ℝ, c^2 = 1 ∧ ∀ᶠ i in z.U, ∀ x : ℝ, 0 < d j i * x → 0 < c * x := by
    intro j
    by_cases hd : ∀ᶠ i in z.U, 0 < d j i
    · refine ⟨1, one_pow _, ?_⟩
      filter_upwards [hd] with i hi x hx
      rw [one_mul]
      exact (mul_pos_iff_of_pos_left hi).mp hx
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [Ultrafilter.eventually_not.mpr hd] with i hi x hx
      rcases mul_pos_iff.mp hx with h | h
      · exact (hi h.1).elim
      · exact mul_pos_of_neg_of_neg (by norm_num) h.2
  choose u hu hs using signs
  refine ⟨u, hu, ?_⟩
  intro l f
  filter_upwards [hs l.role, z.good, f.mem, f.along] with i hi ho hf ha
  apply hi
  have h := (scene z i).sign _ ((z.atI i).page.sub ho) _ ((z.atI i).page.sub hf) l.role
  unfold M.u at h
  rw [ha] at h
  exact h

lemma normalX (h : straight z) (f : Touch l) :
    Tendsto (fun i => -(normal f i).1 / divr f i) z.U (𝓝 l.m) := by
  have hd : Tendsto (fun i => 1 - (atTouch f i).2) z.U (𝓝 1) := by
    simpa only [Prod.snd_zero, sub_zero] using ((pt_zero (z := z) f.mem).snd_nhds.const_sub 1)
  have ht := ((rate f).add ((h f.e f.mem).mul (normalY f))).div hd one_ne_zero
  rw [zero_mul, add_zero, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually_ne one_ne_zero, divr_ne f] with i hi hn
  apply (div_eq_iff hi).mpr
  have hq := qpos z i
  unfold gam
  field_simp
  simp only [area, M.w, normal, Prod.fst_sub, Prod.snd_sub, atTouch]
  ring

lemma gamma_limit (h : straight z) (hu : Oriented z u) (hq : Tendsto (q z) z.U (𝓝 Q)) (f : Touch l) :
    Tendsto (gam f) z.U (𝓝 (signRoot a.s Q (u l.role) l.m)) := by
  have ht := ((normalY f).pow 2).add ((hq.mul (normalX h f)).pow 2)
  refine (ht.sqrt.const_mul (u l.role)).congr' ?_
  filter_upwards [normals f, hu.2 l f] with i hn hi
  have hp : 0 < u l.role * gam f i := by
    rw [gam, ← mul_div_assoc, mul_comm, mul_div_assoc]
    exact mul_pos (qpos z i) (div_pos_iff.mpr (mul_pos_iff.mp hi))
  have he : (gam f i * (normal f i).2)^2 + (q z i * (-(normal f i).1 / divr f i))^2 =
      (u l.role * gam f i)^2 := by
    rw [mul_pow (u l.role), hu.1, one_mul]
    unfold A.sq at hn
    unfold gam
    linear_combination (q z i / divr f i)^2 * hn
  rw [he, Real.sqrt_sq hp.le, ← mul_assoc, ← _root_.sq, hu.1, one_mul]

end Erdos104.Ve
