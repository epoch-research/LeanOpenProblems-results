import Submission.Radial.Profile

noncomputable section
namespace Radial
open scoped Topology
open Filter

private theorem tiny_of_tendsto {u : ℕ → ℝ} (hu : Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 0)) :
    Tiny (Hyperreal.ofSeq u) := by
  intro e he
  apply abs_lt.mpr
  exact ⟨(Hyperreal.ofSeq_lt_ofSeq (f := fun _ => -e) (g := u)).mpr
      (hu.eventually (lt_mem_nhds (neg_lt_zero.mpr he))),
    (Hyperreal.ofSeq_lt_ofSeq (f := u) (g := fun _ => e)).mpr (hu.eventually (gt_mem_nhds he))⟩

/-- Every real rotation-invariant positive semidefinite plane kernel (no prior regularity
hypothesis of any kind) is continuous at unit radius. -/
theorem continuousAt_one_of_radialGram {p : ℝ → ℝ} (hp : RadialGram p) : ContinuousAt p 1 := by
  rw [Metric.continuousAt_iff]
  by_contra! h
  obtain ⟨e, he, hbad⟩ := h
  choose u hu1 hu2 using fun n : ℕ => hbad (1/((n:ℝ)+1)) (by positivity)
  have hsmall (n : ℕ) : dist (u n) 1 < 1 := by
    refine (hu1 n).trans_le ?_
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnon (n : ℕ) : 0 ≤ u n := by
    have hs := (abs_lt.mp (show |u n - 1| < 1 by simpa [Real.dist_eq] using hsmall n)).1
    linarith
  have hut : Tendsto u atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hu1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let d : ℕ → ℝ := fun n => u n^2 - 1
  have hdt : Tendsto d (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    have ht := ((hut.pow 2).sub_const 1).mono_left Nat.hyperfilter_le_atTop
    simpa [d] using ht
  let s : I := ⟨Hyperreal.ofSeq d, tiny_of_tendsto hdt⟩
  have harg : 1 + (s : ℝ*) = Hyperreal.ofSeq (fun n => u n^2) := by
    change Hyperreal.ofSeq (fun n => 1 + (u n ^ 2 - 1)) = _
    congr 1; funext n; ring
  have hhalo := lifted_halo hp s
  rw [harg, show (1 : ℝ*) = ((1:ℝ):ℝ*) by rfl, lifted_const, Real.sqrt_one] at hhalo
  have hpu := lifted_sq_lim (gram_bound hp) u hnon
  rw [hhalo] at hpu
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hpu e he).exists
  exact (not_lt.mpr (hu2 n)) hn

end Radial
