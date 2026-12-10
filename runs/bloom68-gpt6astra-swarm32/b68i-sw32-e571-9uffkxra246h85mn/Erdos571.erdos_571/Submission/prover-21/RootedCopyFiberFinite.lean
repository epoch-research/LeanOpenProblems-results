import Submission.RootedCopyGerms

/-! Finiteness of unoriented rooted-copy fibers reduces to fixed Boolean colorings. -/

namespace Erdos571.RootedCopyGerms

variable {M η κ V K : Type*} [Fintype M] [Finite V] [Field K]

/-- There are only finitely many Boolean orientations of a finite source graph. -/
theorem copyFiber_finite_of_colorFiber_finite (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K) (r : RootCoord R η → K)
    (h : ∀ side : V → Bool, (colorFiber G R mon side c r).Finite) :
    (copyFiber G R mon c r).Finite := by
  have heq : copyFiber G R mon c r = ⋃ side : V → Bool, colorFiber G R mon side c r := by
    ext x
    simp [copyFiber]
  rw [heq]
  exact Set.finite_iUnion h

/-- An infinite unoriented fiber has an infinite fiber with one fixed orientation. -/
theorem infinite_copyFiber_iff (G : SimpleGraph V) (R : Set V)
    (mon : M → ((η ⊕ η) →₀ ℕ)) (c : κ × M → K) (r : RootCoord R η → K) :
    (copyFiber G R mon c r).Infinite ↔
      ∃ side : V → Bool, (colorFiber G R mon side c r).Infinite := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h (copyFiber_finite_of_colorFiber_finite G R mon c r hn)
  · rintro ⟨side, hs⟩
    exact hs.mono fun x hx ↦ ⟨side, hx⟩

end Erdos571.RootedCopyGerms
