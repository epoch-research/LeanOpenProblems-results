import Submission.E713.PortTrimNear
import Submission.E713.PortAdjThreshold

/-! # Deleting edges of large actual codegree

The codegrees used for the test are computed before the deletion. Every further
subgraph inherits the cutoff, even after an arbitrary subsequent degree peel. -/

open Finset SimpleGraph Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace E713.Port

/-- At any *fixed* threshold coefficient `η>0` the normalized edge-cut deficit
tends to zero. In particular no relation between `η` and a previously chosen
uniform-integrability parameter is needed. -/
theorem trimCodeg_fixed_tendsto {I : Type*} {l : Filter I} {n : I → ℕ}
    (G : (i : I) → SimpleGraph (Fin (n i))) {h : ℕ} {U η : ℝ} (hn : Tendsto n l atTop) (hη : 0 < η)
    (hf : ∀ᶠ i in l, (completeBipartiteGraph (Fin h) (Fin h)).Free (G i))
    (hd : ∀ᶠ i in l, ∀ x, ((G i).degree x : ℝ) ≤ U*Real.sqrt (n i)) :
    Tendsto (fun i => ((Darts (G i) : ℝ) - Darts (adjTrimAt (G i) ⌈η*Real.sqrt (n i)⌉₊)) /
      (n i * Real.sqrt (n i))) l (𝓝 0) := by
  obtain ⟨B,hB⟩ := trim_near_eventually G hf hd η hη
  let d := fun i => Real.sqrt (n i)
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hd' : Tendsto d l atTop := Real.tendsto_sqrt_atTop.comp hn'
  refine squeeze_zero' (Eventually.of_forall (fun i => div_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (trim_darts_mono (adjTrimAt_le ..)))) (by positivity))) ?_ (hd'.const_div_atTop (B : ℝ))
  filter_upwards [hB,hn.eventually_gt_atTop 0] with i hi hni
  have hp : 0 < (n i : ℝ) := Nat.cast_pos.mpr hni
  have hdp : 0 < d i := Real.sqrt_pos.mpr hp
  have hh := adjTrimAt_darts_loss_le (G i) _ (B := (B : ℝ)) (fun x => Nat.cast_le.mpr (hi x))
  rw [Fintype.card_fin] at hh
  apply (div_le_div_iff₀ (mul_pos hp hdp) hdp).mpr
  simpa only [d,mul_comm, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_right hh hdp.le

end E713.Port
