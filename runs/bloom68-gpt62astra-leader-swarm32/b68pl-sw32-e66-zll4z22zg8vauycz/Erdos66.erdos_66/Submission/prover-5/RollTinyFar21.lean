import Submission.RollTinyBudget21
import Submission.RollFarFamily18

/-! # The very-remote contribution in the `orientedFar` screen family -/
namespace Erdos66.Roll.Model
open Filter
variable (M : Model)

lemma orientedTiny_eq_tinyActual (n : ℕ) (on : Key → Bool) : M.orientedTiny n on = M.tinyActual n on := by
  classical
  ext e
  simp [orientedTiny, selectedAt, tinyActual]

theorem eventually_orientedTinyPacket (hl : Monotone M.left) {d j : ℕ → ℕ} (ε : ℕ → ℝ)
    (hε : ∀ᶠ v in atTop, 0 < ε (d v)) (hm : M.meets d j (Tiny21.stageGood ε)) :
    ∀ᶠ v : ℕ in atTop, ∀ B n : ℕ, M.N v ≤ n → n < M.N (v+1) →
      Bern.prob (fun i : M.keyUniverse B => M.rate i.1)
        (fun bits => 2*ε (d v)*Real.log (n+1:ℝ) ≤ ((M.orientedTiny n (M.liftMask B bits)).card:ℝ)) ≤
          4*Real.exp (-4*Real.log (M.N v:ℝ)) :=
  by simpa only [M.orientedTiny_eq_tinyActual] using M.eventually_tinyPacket hl ε hε hm

end Erdos66.Roll.Model
