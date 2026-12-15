import Submission.TopoSupport
import Submission.TopoWitness

/-!
# A junction forced by a small-component cover

The square mesh supplies a nonvanishing local flux. Total disconnectedness of
the triple set and countability of the nonexact germs force a nonexact link.
-/

open Set
namespace HN.Topo

theorem junction (S : Cover) (closed : ∀ i, IsClosed (S i))
    (cover : ∀ x, ∃ i, x ∈ S i)
    (small : ∀ i (K : Set ℂ), IsPreconnected K → K ⊆ S i → ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    (thin : IsTotallyDisconnected (triple S))
    (rare : Set.Countable {x | ¬ Exact (germ S x)}) :
    ∃ x, ¬ Exact (link S x) := by
  choose tag htag using cover
  let D : Lab := ⟨S, closed, tag, htag, thin⟩
  obtain ⟨w, hw, f, hf, hs, hflux⟩ := D.unit_flux small
  refine hw.exists_bad_link hf hs ?_ rare
  intro hz
  obtain ⟨_, h₁, h₀⟩ := (hflux.and hz).exists
  exact one_ne_zero (h₁.symm.trans h₀)

end HN.Topo
