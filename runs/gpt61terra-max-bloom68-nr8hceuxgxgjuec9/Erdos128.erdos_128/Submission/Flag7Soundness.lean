import Submission.Flag7Target
import Submission.Flag7Blocks
import Submission.Flag7CatalogComplete

set_option Elab.async false

/-!
# Soundness of the exact seven-point certificate

This module joins the real PSD blocks, the complete graph catalog, and the
weighted motif translation. The only remaining hypothesis in its final
conditional theorem is the explicit local coefficient check on the 107
representatives; it is not assumed as an axiom.
-/
namespace FiniteFlagAlgebra.Flag7

open Finset
open scoped BigOperators

/-- Symmetrization is invariant under relabeling, by bijectively reindexing
all permutations. -/
theorem symmetrize_pull_invariant {I C 𝕜 : Type*} [Fintype I] [DecidableEq I]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (f : Configuration I C → 𝕜) (D : Configuration I C) (π : Equiv.Perm I) :
    symmetrize f (D.pull π) = symmetrize f D := by
  unfold symmetrize
  congr 1
  calc
    (∑ σ : Equiv.Perm I, f ((D.pull π).pull σ)) =
        ∑ σ : Equiv.Perm I, f (D.pull (π * σ)) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rfl
    _ = ∑ σ : Equiv.Perm I, f (D.pull σ) :=
      Equiv.sum_comp (Equiv.mulLeft π) (fun σ : Equiv.Perm I => f (D.pull σ))

/-- Every symmetric flag coefficient is unchanged by a permutation of the
seven sample positions. -/
theorem block_coefficient_invariant (b : Block (Fin 7) Unit ℚ)
    (D : Configuration (Fin 7) Unit) (π : Equiv.Perm (Fin 7)) :
    b.coefficient (D.pull π) = b.coefficient D := by
  unfold Block.coefficient matrixFlagCoefficient
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [symmetrize_pull_invariant]

/-- The graph-theoretic target has the same relabeling invariance. -/
theorem target_invariant (D : Configuration (Fin 7) Unit) (π : Equiv.Perm (Fin 7)) :
    target ℚ (D.pull π) = target ℚ D :=
  symmetrize_pull_invariant (rawTarget ℚ) D π

/-- The exact finite list of inequalities required from the local checker. -/
def RepresentativeCheck : Prop :=
  ∀ i : Fin 107, (∑ b, (blocks b).coefficient (Flag7Catalog.representative i)) ≤
    target ℚ (Flag7Catalog.representative i)

/-- The 107 graph checks, once proved, cover every simple triangle-free
seven-position table; the graph catalog's completeness is not assumed. -/
theorem local_check_of_representatives (h : RepresentativeCheck)
    (D : Configuration (Fin 7) Unit) (hs : D.Simple) (ht : D.TriangleFree) :
    (∑ b, (blocks b).coefficient D) ≤ target ℚ D := by
  obtain ⟨i, π, hD⟩ := Flag7Catalog.configuration_covered D hs ht
  rw [hD, target_invariant]
  simp_rw [block_coefficient_invariant]
  exact h i

/-- Assuming only the 107 explicit coefficient inequalities, the 17-block
certificate proves the desired polynomial inequality for every finite simple
triangle-free graph with arbitrary nonnegative normalized real weights. -/
theorem weighted_inequality_of_representative_check (hcheck : RepresentativeCheck)
    {V : Type*} [Fintype V] (wt : V → ℝ)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    let H := Configuration.ofSimpleGraph G (fun _ => ())
    (3 / 2 : ℝ) * (rho wt H)^2 - (6 / 25) * rho wt H ≤
      C4 wt H + (1 / 2) * M4 wt H + (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) := by
  let H := Configuration.ofSimpleGraph G (fun _ => ())
  have hlocal : ∀ p : Encoded 7 Unit, (Encoded.decode p).TriangleFree →
      (∑ b, (blocks b).coefficient (Encoded.decode p)) ≤ target ℚ (Encoded.decode p) := by
    intro p hp
    exact local_check_of_representatives hcheck _ (Encoded.decode_simple p) hp
  have hn := encoded_certificate_rat_cast blocks (target ℚ) hlocal blocks_real_psd
    wt hwt hunit H (Configuration.ofSimpleGraph_simple G _)
      (Configuration.ofSimpleGraph_triangleFree G _ hG)
  have hcast : (fun D => ((target ℚ D : ℚ) : ℝ)) = target ℝ := by
    funext D
    exact (target_rat_cast D).symm
  rw [hcast, density_target wt hunit H] at hn
  dsimp only
  linarith

end FiniteFlagAlgebra.Flag7
