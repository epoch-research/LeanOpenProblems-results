import Submission.Defs
import Submission.RotationInverse

/-! # Integer-near alternative for two-frequency traversal -/
namespace E138
open Erdos138.Rotation

/-- Testing the ordinary and factorial-scaled phases gives a suitable stride,
unless *all* coordinates of the scaled progression are near integer steps. -/
theorem step_or_near {D Q B m k R d : ℕ} (hD : 0 < D) (hm : 0 < m)
    (hQ : 40*D*m ≤ Q) (hk : 4*D*Q.factorial ≤ k) :
    Near B m k Q.factorial R d ∨ ∃ i : Fin (B+1),
      BigStep Q (2*D) k ((d:ℝ)/(R:ℝ)^i.val) ∨
      BigStep Q (2*D) k ((Q.factorial:ℝ)*d/(R:ℝ)^i.val) := by
  classical
  by_contra! hn
  apply hn.1
  intro i
  have hpair := hn.2 i
  have hQ' : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hk' : 2*(2*D)*Q.factorial ≤ k := by simpa [← mul_assoc] using hk
  obtain ⟨z, h⟩ := two_scale hQ' (show 0<2*D by omega) hk' ((d:ℝ)/(R:ℝ)^i.val)
    hpair.1 (by simpa [mul_div_assoc] using hpair.2)
  refine ⟨z, ?_⟩
  rw [← mul_div_assoc] at h
  have hkk : 0 < k := lt_of_lt_of_le (by positivity) hk
  push_cast at h
  exact (le_div_iff₀ (by positivity)).2 <| by
    have hu : ((40:ℝ)*D*m) ≤ Q := by exact_mod_cast hQ
    have hθ := abs_nonneg ((Q.factorial:ℝ)*d/(R:ℝ)^i.val-z)
    have hab : (k:ℝ) * Q * |(Q.factorial:ℝ)*d/(R:ℝ)^i.val-z| ≤ (4:ℝ)*D := by linarith
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k:ℝ))) hθ
    have hgoal := hL.trans hab
    apply le_of_mul_le_mul_left (a := (4:ℝ)*D)
    · nlinarith only [hgoal]
    · positivity

end E138
