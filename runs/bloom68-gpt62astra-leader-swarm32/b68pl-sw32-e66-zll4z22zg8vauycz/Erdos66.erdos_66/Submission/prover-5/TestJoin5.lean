import Submission.RollStage5
import Submission.RollTest16

/-! # The Test16 cover and tolerance in the actual stage solver -/

namespace Erdos66.Roll.Model
open Filter Finset AdditiveCombinatorics
open scoped Topology

-- Predicate-level compatibility is definitional, even before choosing a tolerance.
example (M : Model) (v d : ℕ) (e F t : ℝ) :
    M.Cover5 v d e F t = (∀ n ∈ Ico (M.N v) (M.N (v + 1)), ∀ on : Key → Bool,
      t * Real.log n < |(sumRep (M.selected on) n : ℝ) - Real.log n| →
      Test16.Triggers M M.rate on v n d F e) := rfl

variable (M : Model) (hl : Monotone M.left) (width : ℕ → ℕ) (eps F : ℕ → ℝ)
  (hF : ∀ d : ℕ, 4 * (d : ℝ) + 7 ≤ F d)
  (hloc : ∀ᶠ v in atTop, M.MidLocal v (width v))
  (he0 : ∀ᶠ v in atTop, 0 ≤ eps (width v))
  (he : Tendsto (fun v ↦ eps (width v)) atTop (𝓝 0))
  (hN : Tendsto (fun v ↦ (M.N (v - 1) : ℝ) / M.N v) atTop (𝓝 0))
include hl hF hloc he0 he hN

/-- The `htol` and `hcover` arguments of `stageSolve5`, with stage-indexed slice errors.
The second component is `eventual_cover` itself, with the actual rates and width pullbacks. -/
theorem testJoin5 (ρ δ : ℕ → ℝ)
    (hρ0 : ∀ᶠ v in atTop, 0 ≤ ρ v) (hδ0 : ∀ᶠ v in atTop, 0 ≤ δ v)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hslice : ∀ᶠ v in atTop, ∀ n ∈ Ico (M.N v) (M.N (v + 1)),
      Test16.SliceData M M.rate v n (ρ v) (δ v)) :
    let tol := fun v ↦ Test16.coeff M v (ρ v) (eps (width v)) (δ v)
    Tendsto tol atTop (𝓝 0) ∧
      (∀ᶠ v in atTop, M.Cover5 v (width v) (eps (width v)) (F (width v)) (tol v)) := by
  have hF₂ : ∀ᶠ v in atTop, 4 * (width v : ℝ) + 2 ≤ F (width v) :=
    .of_forall fun v ↦ by linarith only [hF (width v)]
  exact ⟨Test16.coeff_tendsto M ρ (fun v ↦ eps (width v)) δ hρ he hδ hN,
    Test16.eventual_cover M hl (p := M.rate) width (fun v ↦ F (width v)) ρ
      (fun v ↦ eps (width v)) δ M.rate_nonneg M.rate_le_one hloc hF₂ hρ0 he0 hδ0 hslice⟩

variable (hdata : ∀ᶠ v in atTop, ∀ n ∈ Ico (M.N v) (M.N (v + 1)),
  Test16.SliceData M M.rate v n 0 (eps (width v)))
include hdata

/-- In the zero-relative-error case the only slice error is the actual width precision. -/
theorem testJoinAtEps5 :
    let tol := fun v ↦ Test16.coeff M v 0 (eps (width v)) (eps (width v))
    Tendsto tol atTop (𝓝 0) ∧
      (∀ᶠ v in atTop, M.Cover5 v (width v) (eps (width v)) (F (width v)) (tol v)) :=
  M.testJoin5 hl width eps F hF hloc he0 he hN (fun _ ↦ 0) (fun v ↦ eps (width v))
    (.of_forall fun _ ↦ le_rfl) he0 tendsto_const_nhds he hdata

/-- Use both facts in the solver; the probability, entropy and budget obligations are unchanged. -/
theorem stageSolveOfEpsSliceData5 (D : ℝ)
    (hent : ∀ᶠ v in atTop, M.Entropy5 v (Real.exp (D * Real.log (M.L v))))
    (hgraph : ∀ᶠ v in atTop, M.GraphTail5 v (width v) (eps (width v) * Real.log (M.N v))
      (eps (width v) * Real.log (M.N v) / F (width v))
      (8 * Real.exp (-((D + 1) * Real.log (M.L v)))) (4 * Real.exp (-(4 * Real.log (M.N v)))))
    (htiny : ∀ᶠ v in atTop, ∀ B n, n ∈ Ico (M.N v) (M.N (v + 1)) → n ≤ B →
      M.prob5 B (M.tinyHit5 n (eps (width v))) ≤ 4 * Real.exp (-(4 * Real.log (M.N v))))
    (hsum : Summable fun v ↦ 4 * Real.exp (D * Real.log (M.L v)) *
      (8 * Real.exp (-((D + 1) * Real.log (M.L v)))) +
      ((M.N (v + 1) - M.N v : ℕ) : ℝ) * (F (width v) * (4 * Real.exp (-(4 * Real.log (M.N v)))))) :
    ∃ on : Key → Bool, Tendsto (fun n ↦ (sumRep (M.selected on) n : ℝ) / Real.log n) atTop (𝓝 1) := by
  obtain ⟨htol, hcover⟩ := M.testJoinAtEps5 hl width eps F hF hloc he0 he hN hdata
  exact M.stageSolve5 hl width eps F (fun v ↦ Test16.coeff M v 0 (eps (width v)) (eps (width v)))
    D htol hF hent hgraph htiny hcover hsum

#print axioms Test16.coeff_tendsto
#print axioms Test16.eventual_cover
#print axioms stageSolve5
#print axioms testJoin5
#print axioms testJoinAtEps5
#print axioms stageSolveOfEpsSliceData5

end Erdos66.Roll.Model
