import Submission.Geometry.TransitionPose

/-! # A common cluster direction for words on opposite sides of a partition

Group the finitely many word-domain closures according to any predicate on
words. Both unions are closed, and they cover because the good turns are
dense. Connectedness detects a *pair* of clustering word domains; it does
not say that a specified word borders the opposite exterior phase.
-/

namespace Erdos508.Geometry
open Set Topology

/-- A nontrivial partition of the occurring words has two opposite-side
word domains clustering at a common turn of the circle. -/
theorem Cover.exists_word_boundary (C : Cover) (x : ℂ) (A : Tables.Word → Prop)
    (hpos : ∃ W, C.Occurs x W ∧ A W) (hneg : ∃ D, C.Occurs x D ∧ ¬ A D) :
    ∃ (s : Circle) (W D : Tables.Word), A W ∧ ¬ A D ∧
      s ∈ closure (C.poseDomain x W) ∧ s ∈ closure (C.poseDomain x D) := by
  classical
  let side (Q : Tables.Word → Prop) := ⋃ W : Subtype Q, closure (C.poseDomain x W.1)
  have closed (Q) : IsClosed (side Q) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have incl (Q) {u : Circle} (hu : C.good x u) (h : Q (C.word x u)) : u ∈ side Q :=
    mem_iUnion.mpr ⟨⟨C.word x u,h⟩, subset_closure ⟨hu, rfl⟩⟩
  have both (Q) (hn : ∃ W, C.Occurs x W ∧ Q W) : (Set.univ ∩ side Q).Nonempty := by
    obtain ⟨W, ⟨u, hu, rfl⟩, h⟩ := hn
    exact ⟨u, mem_univ _, incl Q hu h⟩
  let N := fun W => ¬ A W
  have cov : univ ⊆ side A ∪ side N := by
    intro u _
    apply closure_minimal (s := {v | C.good x v}) _ ((closed A).union (closed N))
      (dense_of_mem_residual (C.eventually_good x) u)
    intro v hv
    by_cases ha : A (C.word x v)
    · exact Or.inl (incl A hv ha)
    · exact Or.inr (incl N hv ha)
  obtain ⟨s, _, h₁, h₂⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    (closed A) (closed N) cov (both A hpos) (both N hneg)
  obtain ⟨W, hw⟩ := mem_iUnion.mp h₁
  obtain ⟨D, hd⟩ := mem_iUnion.mp h₂
  exact ⟨s, W, D, W.2, D.2, hw, hd⟩

end Erdos508.Geometry
