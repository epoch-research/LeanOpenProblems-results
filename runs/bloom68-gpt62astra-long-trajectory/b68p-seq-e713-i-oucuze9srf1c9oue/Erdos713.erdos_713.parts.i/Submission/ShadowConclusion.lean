import Submission.ShadowMarked
import Submission.ShadowSupport
import Submission.ShadowPrepare
import Submission.ShadowHost
import Submission.ShadowRepeat
import Submission.ShadowCluster

/-! At the orders `(3 * 2^j)^3`, the scale of a prepared host lies strictly
between the windows allowed by the trace order theorem. A positive power
equivalent would give prepared hosts at all sufficiently large such orders. -/

namespace Shadow713
open SimpleGraph Filter Trace.Cluster

private theorem shifted_gap (j r : ℕ) :
    ¬ ((0.88 : ℝ) * (3 * 2^j) ≤ (2 : ℝ)^r ∧ (2 : ℝ)^r ≤ 1.08 * (3 * 2^j)) := by
  rintro ⟨hlo,hhi⟩
  have hp : (0 : ℝ) < 2^j := by positivity
  by_cases hr : r ≤ j+1
  · have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hr
    rw [pow_succ] at h
    linarith only [hp,hlo,h]
  · have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (show j+2 ≤ r by omega)
    rw [pow_add] at h
    linarith only [hp,hhi,h]

private theorem cube_scale (m : ℕ) : ((m^3 : ℕ) : ℝ)^(1/3 : ℝ) = m := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg m)]
  norm_num

/-- The extremal function of the single finite graph `J` has no positive
pure-power equivalent, even without restricting the exponent. -/
theorem J_not_equivalent {α c : ℝ} (hc : 0 < c) :
    ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n J : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ)^α) := by
  classical
  intro hlaw
  obtain ⟨δ,hδ,K₁,rep⟩ := Trace.repeated_of_scale.{0,0} tiny tiny_pos
  obtain ⟨ρ,hρ,K₂,extract⟩ := host_to_trace (min δ tiny) (lt_min hδ tiny_pos)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (prepared_of_law (supportBound_of_marked markedLiftBound) hc hlaw ρ hρ)
  let j := N + K₁ + K₂ + 10^60
  let m := 3 * 2^j
  have hj : j ≤ m := by dsimp only [m]; have := j.lt_two_pow_self; omega
  have hN' : N ≤ m^3 := (show N ≤ m by dsimp only [j] at hj; omega).trans
    (Nat.le_self_pow (by decide : 3 ≠ 0) m)
  have lower (a : ℕ) (ha : a ≤ j) : (a : ℝ) ≤ m := Nat.cast_le.mpr (ha.trans hj)
  have hK₁ := lower K₁ (by dsimp only [j]; omega)
  have hK₂ := lower K₂ (by dsimp only [j]; omega)
  have hk : (10 : ℝ)^60 ≤ m := by exact_mod_cast lower (10^60) (by dsimp only [j]; omega)
  obtain ⟨G,hG⟩ := hN (m^3) hN'
  rw [cube_scale] at hG
  obtain ⟨p,T,hT⟩ := extract (Fin (m^3)) m hK₂ (by rw [Fintype.card_fin,Nat.cast_pow]) G hG
  have hr := rep m hK₁ _ _ T (scale_mono (Nat.cast_nonneg _) hT (min_le_left ..))
  obtain ⟨r,lo,hi⟩ := Trace.cluster_order_window_of_le T hk (min_le_right ..) le_rfl hT hr
  apply shifted_gap j r
  simpa only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using And.intro lo hi

end Shadow713
