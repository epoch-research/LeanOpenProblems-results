import Submission.U.Code

noncomputable section
namespace Erdos104.U
open Erdos104 T Filter Topology
open scoped Classical

lemma uniform (H B δ : ℝ) (hδ : 0 < δ) : ∃ R : ℝ, 0 < R ∧ ∀ (x : Node → ℝ) (u : Code),
    (∀ i, |x i| ≤ H) → (∀ i j, i ≠ j → δ ≤ |x i-x j|) → (∀ i, |ev u (x i)| ≤ B) → ‖u‖ ≤ R := by
  by_contra h
  push Not at h
  choose x u hx hs hb hu using fun n : ℕ => h (n+1) (by positivity)
  have hX : Bd time0 x := by
    refine ⟨|H|, Eventually.of_forall fun n => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact (hx n j).trans (le_abs_self _)
  have hinj : Function.Injective (limU time0 x) := by
    intro j k he
    by_contra hjk
    have hle := ge_of_tendsto ((hX.tend.apply_nhds j).sub (hX.tend.apply_nhds k)).abs
      (Eventually.of_forall fun n => hs n j k hjk)
    rw [he, sub_self, abs_zero] at hle
    exact hδ.not_ge hle
  -- Normalize an unbounded sequence. Its limit has norm one but all samples vanish.
  let v : ℕ → Code := fun n => ‖u n‖⁻¹ • u n
  have hn (n : ℕ) : ‖v n‖ = 1 := by
    have hp : 0 < ‖u n‖ := lt_trans (by positivity) (hu n)
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hp)
  have hv : Bd time0 v := ⟨1, Eventually.of_forall fun n => (hn n).le⟩
  have ht : Tendsto (fun n => ‖u n‖) time0.U atTop :=
    tendsto_atTop_mono (fun n => (lt_add_one (n : ℝ)).le.trans (hu n).le)
      (tendsto_natCast_atTop_atTop.mono_left time0.top)
  have he : ev (limU time0 v) = fun _ => 0 := by
    refine code_ext (ev_poly _) (by simpa using poly_line 0 0) hinj fun j => ?_
    have hbj : Bd time0 (fun n => ev (u n) (x n j)) :=
      ⟨B, Eventually.of_forall fun n => by rw [Real.norm_eq_abs]; exact hb n j⟩
    have hz : Tendsto (fun n => ev (v n) (x n j)) time0.U (𝓝 0) := by
      simpa only [v, ev, map_smul, Polynomial.eval_smul, smul_eq_mul, Pi.inv_apply, zero_mul]
        using ht.inv_tendsto_atTop.mul hbj.tend
    exact tendsto_nhds_unique ((ev_cont.tendsto _).comp
      (hv.tend.prodMk_nhds (hX.tend.apply_nhds j))) hz
  have hz : limU time0 v = 0 := funext fun j =>
    (ev_node _ j).symm.trans (congrFun he (node j))
  have hle : 1 ≤ ‖limU time0 v‖ :=
    ge_of_tendsto hv.tend.norm (Eventually.of_forall fun n => (hn n).ge)
  rw [hz, norm_zero] at hle
  exact one_pos.not_ge hle

lemma interpolate {t : Time} (f : ℕ → ℝ → ℝ) (hf : ∀ i, Poly (f i)) {x : Node → ℝ} (hx : Function.Injective x)
    {w : ℕ → Node → ℝ} (hw : Tendsto w t.U (𝓝 x)) (hb : ∀ j, Bd t (fun i => f i (w i j))) :
    ∃ u : Code, ∀ {y : ℕ → ℝ} {v : ℝ}, Tendsto y t.U (𝓝 v) → Tendsto (fun i => f i (y i)) t.U (𝓝 (ev u v)) := by
  choose u hu using fun i => code_of (hf i)
  unfold Bd at hb
  choose B hB using hb
  have sep : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j k, j ≠ k → δ < |x j-x k| :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun hjk =>
      (eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr (hx.ne hjk)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hs⟩ := (eventually_mem_nhdsWithin.and sep).exists
  have hsep : ∀ᶠ i in t.U, ∀ j k, j ≠ k → δ ≤ |w i j-w i k| :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => eventually_all.mpr fun hjk =>
      (((hw.apply_nhds j).sub (hw.apply_nhds k)).abs.eventually_const_lt (hs j k hjk)).mono
        fun _ hi => hi.le
  obtain ⟨R,_,hR⟩ := uniform (‖x‖+1) ‖B‖ δ hδ
  have bu : Bd t u := by
    refine ⟨R, ?_⟩
    filter_upwards [hw.norm.eventually_lt_const (lt_add_one _), hsep, eventually_all.mpr hB]
      with i hi hsi hbi
    refine hR (w i) (u i) ?_ hsi ?_
    · intro j
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans hi.le
    · intro j
      rw [← hu i, ← Real.norm_eq_abs]
      exact (hbi j).trans ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm B j))
  refine ⟨limU t u, ?_⟩
  intro y v hy
  simp_rw [hu]
  exact (ev_cont.tendsto _).comp (bu.tend.prodMk_nhds hy)

end Erdos104.U
