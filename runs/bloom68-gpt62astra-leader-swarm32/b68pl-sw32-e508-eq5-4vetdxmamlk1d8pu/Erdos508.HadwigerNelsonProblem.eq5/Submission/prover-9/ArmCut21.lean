import Submission.Barrier10

namespace HN.ArmReroute
open Set Topology

/-- Without a nontrivial compact connected arm through `p` in the closed set `F`,
any neighborhood of `p` admits an inner cut whose frontier avoids `F`. -/
theorem cut {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : Set X) (hF : IsClosed F) (p : X) (W : Set X) (hW : IsOpen W) (hp : p ∈ W)
    (h : ¬∃ A : Set X, IsCompact A ∧ IsPreconnected A ∧ p ∈ A ∧
      (∃ q ∈ A, q ≠ p) ∧ A ⊆ F) :
    ∃ Ω : Set X, IsOpen Ω ∧ p ∈ Ω ∧ closure Ω ⊆ W ∧ Disjoint (frontier Ω) F := by
  apply Barrier10.open_barrier hF.isCompact hW hp
  intro q hq
  by_cases he : q = p
  · exact he ▸ hp
  · exfalso
    have hpf := connectedComponentIn_nonempty_iff.mp ⟨q, hq⟩
    letI : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
    apply h ⟨connectedComponentIn F p, ?_, isPreconnected_connectedComponentIn,
      mem_connectedComponentIn hpf, ⟨q, hq, he⟩, connectedComponentIn_subset F p⟩
    rw [connectedComponentIn_eq_image hpf]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

end HN.ArmReroute
#print axioms HN.ArmReroute.cut
