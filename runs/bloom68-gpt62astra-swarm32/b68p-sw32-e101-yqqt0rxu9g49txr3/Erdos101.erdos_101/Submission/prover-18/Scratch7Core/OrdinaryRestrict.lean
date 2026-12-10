import Submission.OrdinaryRosterAPI29

/-! # Restriction of an ordinary model to a subgroup of observers

The probability law and every named record remain unchanged under this operation; we
make **no** ergodicity inference after restriction to a smaller group.
-/

open Set MeasureTheory
namespace Erdos101.Ordinary29

variable {Ω Γ Λ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] [AddGroup Λ] [MeasurableSpace Λ]
  {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Reuse a total old-to-new naming cocycle along any measurable homomorphism. -/
def NameMove.onHom {F : Ω → Set ℕ} (A : NameMove (Γ := Γ) F) (φ : Λ →+ Γ) (h : Measurable φ) :
    letI := AddAction.compHom Ω φ
    NameMove (Γ := Λ) F := by
  letI := AddAction.compHom Ω φ
  exact {
    perm g := A.perm (φ g)
    joint i := (A.joint i).comp ((h.comp measurable_fst).prodMk measurable_snd)
    zero x i := by rw [map_zero, A.zero]
    add g h x i := by rw [map_add]; exact A.add (φ g) (φ h) x i
    live g := A.live (φ g) }

/-- Physical translation homomorphisms compose literally, while the sample space, law,
layout and samplewise finite approximation predicate are unchanged. -/
def OrdinaryModel.onHom (D : OrdinaryModel v P) (φ : Λ →+ Γ) (hφ : Measurable φ) :
    letI := AddAction.compHom Ω φ
    OrdinaryModel (v.comp φ) P := by
  letI := AddAction.compHom Ω φ
  exact {
    layout := D.layout
    joint := D.joint.comp ((hφ.comp measurable_fst).prodMk measurable_snd)
    preserving g := D.preserving (φ g)
    lineMove := D.lineMove.onHom φ hφ
    eventMove := D.eventMove.onHom φ hφ
    m_cov g := D.m_cov (φ g)
    b_cov g := D.b_cov (φ g)
    u_cov g := D.u_cov (φ g)
    slot_cov g := D.slot_cov (φ g)
    pos_cov g := D.pos_cov (φ g)
    edge_cov g := D.edge_cov (φ g)
    M := D.M
    Δ := D.Δ
    bound := D.bound
    gap := D.gap
    gap_pos := D.gap_pos
    simple := D.simple
    distinct_sites := D.distinct_sites
    types := D.types
    meet := D.meet
    finite_first := D.finite_first
    integrable_cell := D.integrable_cell
    positive_cell := D.positive_cell
    cap_liftable := D.cap_liftable }

/-- A genuine full-plane f558 model can be handed off to lattice Palm pruning. -/
def OrdinaryModel.onLattice [AddAction Plane Ω] (D : OrdinaryModel (AddMonoidHom.id Plane) P) :
    letI := AddAction.compHom Ω lattice
    OrdinaryModel lattice P := D.onHom lattice (measurable_of_countable _)

end Erdos101.Ordinary29
