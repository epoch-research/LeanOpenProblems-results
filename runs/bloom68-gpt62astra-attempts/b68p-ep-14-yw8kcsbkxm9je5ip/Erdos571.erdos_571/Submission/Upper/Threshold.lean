import Submission.Upper.ThresholdForce
import Submission.Upper.Farey
import Submission.Upper.Progress
import Submission.Upper.Move
import Submission.Upper.Join

/-! # Sharp sparse upper bound for the Farey hub templates

`Threshold.upper_of_gap_wins` is the conversion for any terminal word
satisfying the numerical gap inequalities. `Farey.witness_of_wins` uses
only the powerwise finite marking theorem. `Farey.sparse_witness` discharges
that premise with the move, join and progress theorems.
-/

namespace Erdos571.Hub
open SimpleGraph Alg Densify

namespace Threshold

/-- Asymptotic conversion for an arbitrary terminal word. In the
regularized host, `δ` is the regularizer's degree scale, `d = δ - |Role|`
is the reduced lower bound, and `G.maxDegree` pays all maximum-degree costs.
The order `n` in the power-law test is that of this same host. -/
theorem upper_of_gap_wins {h k p t : ℕ} (a : Hubs h → ℕ) (hk : 2 ≤ k) (ht : 0 < t) (hp : 0 < p)
    (gap : ∀ B : Interval h, Interval.b a k * B.Y a ≤ p*(k*B.Y a+B.u)) (wins : Mark.Wins a k t) :
    Upper (cleanPower (template a k) t) (1 + (p : ℝ)/Interval.b a k) := by
  let x := (p : ℝ)/Interval.b a k
  have hb : 0 < Interval.b a k := by unfold Interval.b; omega
  have hx : 0 < x := div_pos (by exact_mod_cast hp) (by exact_mod_cast hb)
  let K₀ := Regularize.factor x
  let K := K₀*2
  have hK : 0 < K := Nat.mul_pos (Regularize.factor_pos _) (by decide)
  let r := Fintype.card (Role a k)
  obtain ⟨Q,N,embed⟩ := contained_of_gap_wins a hk ht gap wins hK
  apply Regularize.isBigO_of_embedding _ hx (C := 2*(Q : ℝ)) (D := N+2*r+1)
  intro n δ G _ hn _ floor scale hlo hhi
  let d := δ-r
  have hd : 0 < d := by dsimp [d]; omega
  have twice : δ ≤ 2*d := by dsimp [d]; omega
  let v : Fin n := ⟨0,hn⟩
  apply embed n d G.maxDegree G hn hd
  · exact ((show N ≤ δ by omega).trans hlo).trans ((G.minDegree_le_degree v).trans (G.degree_le_maxDegree v))
  · intro w
    exact (show d+r ≤ δ by dsimp [d]; omega).trans (hlo.trans (G.minDegree_le_degree w))
  · exact G.degree_le_maxDegree
  · exact hhi.trans ((Nat.mul_le_mul_left K₀ twice).trans_eq (Nat.mul_assoc ..).symm)
  · have two : (δ : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast twice
    change (Q : ℝ)*(n : ℝ)^x ≤ d
    linarith only [scale, two]

end Threshold

namespace Farey
variable {h p k t : ℕ}

/-- Sharp upper exponent of the positive `t`-power from its finite win. -/
theorem upper_of_wins (hp : h+1 < p) (hk : 2 ≤ k) (ht : 0 < t)
    (win : Mark.Wins (terminals h p) k t) :
    Upper (cleanPower (template (terminals h p) k) t) (1 + (p : ℝ)/(k*p+(h+1) : ℕ)) := by
  simpa only [Interval.b, (checked hp hk).links] using
    Threshold.upper_of_gap_wins (terminals h p) hk ht (by omega : 0 < p) (gap_growth hp k) win

/-- The sparse seed in densification's numerical witness format. All
constants in the upper estimate may depend on the positive sheet count. -/
theorem witness_of_wins (hp : h+1 < p) (hk : 2 ≤ k)
    (wins : ∀ t : ℕ, 0 < t → Mark.Wins (terminals h p) k t) :
    Witness ((k-1)*p+(h+1)) (k*p+(h+1)) :=
  witness_of_upper hp hk (fun t ht ↦ upper_of_wins hp hk ht (wins t ht))

/-- Unconditional positive-power upper using the verified marking strategy. -/
theorem sparse_upper (hp : h+1 < p) (hk : 2 ≤ k) (ht : 0 < t) :
    Upper (cleanPower (template (terminals h p) k) t) (1 + (p : ℝ)/(k*p+(h+1) : ℕ)) :=
  upper_of_wins hp hk ht (Mark.wins_of_moves_joins _ hk ht (Mark.hasMoves _ hk) (Mark.joins _ hk))

/-- Unconditional sparse sharp upper witness. -/
theorem sparse_witness (hp : h+1 < p) (hk : 2 ≤ k) : Witness ((k-1)*p+(h+1)) (k*p+(h+1)) :=
  witness_of_upper hp hk (fun _ ht ↦ sparse_upper hp hk ht)

end Farey
end Erdos571.Hub
