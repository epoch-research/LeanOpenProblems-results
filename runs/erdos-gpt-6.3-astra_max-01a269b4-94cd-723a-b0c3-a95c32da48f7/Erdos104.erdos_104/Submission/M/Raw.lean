import Submission.M.Chart

noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu Face

structure Raw (K ε q : ℝ) (d : Draw) (E : System) (T : Regime) : Prop where
  base : Rough K q d E
  close : ∀ e ∈ E, ∀ f ∈ E, ‖z q (d.p e) - z q (d.p f)‖ ≤ ε
  kind : match T with
    | none => 1 ≤ K*q
    | some t => q ≤ ε ∧ t 0 = top ∧ t 1 ≠ steep ∧
      (Mixed t → ∀ e ∈ E, ∀ f ∈ E, ‖z q (d.p e)-z q (d.p f)‖ ≤ ε*q) ∧
      ∀ e ∈ E, ∀ i, match t i with
        | top => near q K false (d.p e) (d.x e) (u d e i)
        | bot => near q K true (d.p e) (d.x e) (u d e i)
        | steep => q ≤ ε * ang (d.p e) (d.x e) (u d e i)

def plenty (P : ℝ → ℝ → ℝ → Draw → System → Regime → Prop) :=
  ∃ (K : ℝ) (T : Regime) (δ : ℝ), 1 ≤ K ∧ 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ d E q, Good d E ∧ Large δ E ∧ n ≤ N E ∧ P K ε q d E T

end Erdos104.M
