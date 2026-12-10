import Submission.PacketGraph104
import Submission.HamWall104

/-! # Unconditional finite extraction on genuine twinned marks

The released ham-sandwich capacity theorem proves the wall hypothesis with
exactly the coordinate convention and constant needed by `TwinVisits`.
-/

namespace Erdos104.TruePackets
open CleanTwin

theorem hamWall : TwinVisits.WallExists := fun P k hk _ =>
  Ham.Geometry.polynomial_partition_capacity P k hk

/-- Large dense graph from possibly pre-pruned genuine marks. No wall, WGP,
curve or generic-field hypothesis is required. -/
theorem dense_unconditional (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    {n D : ℕ} (hn : scale D ≤ n)
    (budget : (m.sites.image m.a).card ≤ n ∧ (m.sites.image m.b).card ≤ n ∧ (m.sites.image m.c).card ≤ n)
    (proper : ∀ q ∈ m.sites, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    (dense : n^2 ≤ D*S.card) :
    ∃ g : Graph m S, g.rows.card ≤ n ∧ g.cols.card ≤ n ∧ n^2 ≤ densityCost D*g.edges.card :=
  dense_of_marks hamWall m S hS hn budget proper clean dense

end Erdos104.TruePackets
