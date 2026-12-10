import Submission.NearTerminal
import Submission.NearRowMatrix

/-! # Complete near-side interface for a physical chart

At the canonical mask, combine coarse neighborhood data, a fine code, and score/loop
bounds. The resulting summability hypothesis is exactly the near input of `exists_of_stage_bounds`.
-/
namespace Erdos66.NearStage
open Filter MeasureTheory Roll NearRows AdditiveCombinatorics
open scoped Topology

variable {Ctx : ℕ → Type*} (c : Chart) (q : Key → unitInterval) (W : ℕ → ℝ) (z : ℕ → ℝ)
    (co : Coarse c q (V c) (matrix c) W Ctx) (fi : Fine c (V c) (matrix c))
    (rs : Rows c q (V c) (matrix c) W 2)
    (hz : ∀ n, baseline c (c.stage n) n (fun u ↦ (q u : ℝ)) = z n)
    (hl : ∀ θ > (0:ℝ), ∀ᶠ k in atTop, ∀ n ∈ c.window k, loops c k n ≤ θ * c.scale k)
include co fi rs hz hl

/-- Near-stage summability after substituting the actual physical weight matrices. -/
theorem near_summable (η : ℝ) (hη : 0 < η) :
    Summable fun k ↦ (Chart.maskLaw q).real (⋃ n ∈ c.window k, c.nearBad z η k n) :=
  near_summable_of_form c q z (matrix c) W 2 zero_le_two co fi rs (form_matrix c) (formRV_matrix c)
    hz hl η hη

/-- The assembled physical chart produces a genuine realization when the fake means have
the claimed limit and the independently analyzed far branch has a summable stage tail. -/
theorem realized {d : ℝ} (hlim : Tendsto (fun n : ℕ ↦ z n / Real.log n) atTop (𝓝 d))
    (hfar : ∀ η > (0:ℝ), Summable fun k ↦ (Chart.maskLaw q).real (⋃ n ∈ c.window k, c.farBad η k n)) :
    ∃ A : Set ℕ, Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 d) :=
  c.exists_of_stage_bounds q z hlim (near_summable c q W z co fi rs hz hl) hfar

end Erdos66.NearStage
