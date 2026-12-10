import Submission.HyperplaneInterp

/-! # Passing finite angular interpolants to larger constants or data fields -/

namespace Erdos1083.PinFields
open Finset MvPolynomial Classical

/-- Coefficient-extension delta tests in the exact convention `MetricSelectors.Deltas`.
The chosen subfamily need only index distinct representatives; every unused point can stay
in the underlying physical cloud. -/
theorem deltas {k K Ω I J σ : Type*} [Field k] [Field K] [Field Ω] [Algebra k K]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω] {S : Finset I} {z : I → σ → k}
    {D : ℕ} (hi : HyperplaneInterp.AllValues z S D) (f : J → I)
    (hf : ∀ j, f j ∈ S) (hinj : Function.Injective f) :
    ∀ i, ∃ p : MvPolynomial σ K, p.totalDegree ≤ D ∧ aeval (fun s => algebraMap k Ω (z (f i) s)) p = 1 ∧
      ∀ j, i ≠ j → aeval (fun s => algebraMap k Ω (z (f j) s)) p = 0 := by
  classical
  intro i
  let a := fun b : I => if f i = b then (1:k) else 0
  obtain ⟨p,hp,he⟩ := hi a
  let e := algebraMap k K
  refine ⟨MvPolynomial.map e p, (Finset.sup_mono (support_map_subset e p)).trans hp,?_,?_⟩
  · rw [aeval_map_algebraMap]
    change eval₂ (algebraMap k Ω) ((algebraMap k Ω) ∘ (z (f i))) p = 1
    rw [← eval_map, ← map_eval, he _ (hf i)]
    simp [a]
  · intro j hij
    rw [aeval_map_algebraMap]
    change eval₂ (algebraMap k Ω) ((algebraMap k Ω) ∘ (z (f j))) p = 0
    rw [← eval_map, ← map_eval, he _ (hf j)]
    simp [a,hinj.ne hij]

end Erdos1083.PinFields
