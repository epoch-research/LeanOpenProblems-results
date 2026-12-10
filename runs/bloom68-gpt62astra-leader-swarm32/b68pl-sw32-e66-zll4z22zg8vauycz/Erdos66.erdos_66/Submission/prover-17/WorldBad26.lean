import Submission.RollBadStage26
import Submission.RollWorld9

/-! Dyadic exceptional-density bounds in every realized signed rolling world. -/
namespace Erdos66.Roll.World9
open Finset Filter BadMean26
variable {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)

theorem badRows26 : StageRows w.M w.G.width w.G.round w.G.capacity w.G.hueDepth where
  layers := w.k_eq
  step {t s} h := (w.G.round_mono h).trans (w.G.round_succ s)
  width {t v} h := by
    rw [w.layout.left_eq]; change t - (t - w.G.width t) ≤ w.G.width v
    have := w.G.width_mono h; omega
  hueDepth {c v} h := by
    have h1 := w.G.round_mono h
    have h2 := Nat.div_le_div_right (c:=2) h1
    unfold Grid9.hueDepth; exact Nat.pow_le_pow_right (by decide) (by omega)
  dvd h := w.layout.label_dvd_L (by omega)
  cap h := w.layout.label_le_cap (Nat.le_succ _) h
  nz c {_} hi := (w.fact c).nz hi
  sum_nz c {_ _} hi hj := (w.fact c).sum_nz hi hj
  count c X Y h a b hX hY ha hb := (w.fact c).card_model_bad hX hY h ha hb

/-- Coarse full ordinary period cap at the rare-event scale required by the
near-graph concentration estimate. No on-table or upper-horizon condition. -/
theorem bad_density_exp (v t s n : ℕ) (ht : t ∈ Icc (v-1) v) (hs : s ∈ Icc (v-1) v) :
    (badCycle w.M (w.M.U (max t s)) n t s : ℝ) * w.M.den t * w.M.den s / w.M.U (max t s) ≤
      widthCap (w.G.width v) * Real.exp (-(w.G.round v:ℝ)/16) :=
  w.badRows26.density v t s n ht hs

/-- Arbitrary width precision in the normalized full physical period, for
unrestricted badness (including diagonal edges, harmless for the upper estimate). -/
theorem bad_density_small (ε : ℕ → ℝ) (hw : w.sat (BadMean26.stageGood ε)) :
    ∀ᶠ v in atTop, ∀ t ∈ Icc (v-1) v, ∀ s ∈ Icc (v-1) v, ∀ n,
      (badCycle w.M (w.M.U (max t s)) n t s : ℝ)*w.M.den t*w.M.den s / w.M.U (max t s) ≤ ε (w.G.width v) :=
  w.badRows26.density_small ε hw

end Erdos66.Roll.World9
#print axioms Erdos66.Roll.World9.bad_density_small
