import Submission.Main184
import Submission.Assembly184
import Submission.Scales184

/-!
# Putting the linear estimates together

At the integer scale we prepare the main paths first. The joint realization
and cleanup theorem then partitions precisely the edges incident with the
cores. The degree-weighted rotation induction turns this local dense bound
into a bound for every supported edge family.
-/

namespace EG184

universe u

private theorem dense_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (V : Type u) [Fintype V], DenseBound V K := by
  apply Routing.dense_bound_of_prepared
  obtain ⟨K, hK, finish⟩ := Routing.assemble_main_uniform.{u,u}
  refine ⟨K, hK.le, 2, ?_⟩
  intro s hs V I _ _ U E C H B bad lab hlo hhi ht hd hCU _hsize hE hU hp pack ports router
  have stage := Routing.main_stage_of_large hs U E C H B bad lab hlo hhi ht hd hCU hE hU pack ports
  exact finish hs U E C H B bad lab hlo hhi ht hd hE hU hp pack router stage

/-- Uniform linear piece bound, with no density assumption. -/
theorem linear_partition : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] (E : Finset (Sym2 V)) (U : Finset V),
      proper E → supported E U → bound E (C * U.card) := by
  obtain ⟨K, hK, dense⟩ := dense_bound.{u}
  exact global_linear_bound_of_uniform_dense K hK dense

end EG184
