import Submission.RoutingTypes

/-! # Linkage requests with explicit resource budgets -/
namespace EG.Route
variable {V : Type*} [DecidableEq V]

/-- Enough space for one link after a set of previously spent connector edges `H` and
in the presence of a finite within-this-batch forbidden set `A`. A link is given by its
nonempty list of internal sites. -/
def CanJoin (E : ES V) (W R : Finset V) (rel : V → V → Prop) (m f d t : ℕ) : Prop :=
  ∀ H ⊆ E, H.card ≤ m → ∀ A ⊆ R, A.card ≤ f → ∀ a ∈ W, ∀ b ∈ W, a ≠ b → rel a b →
    deg H a ≤ d → deg H b ≤ d →
    ∃ s : List V, s ≠ [] ∧ s.Nodup ∧ (∀ v ∈ s, v ∈ R \ A) ∧
      s.length + 1 ≤ t ∧ (links (a :: (s ++ [b]))).toFinset ⊆ E \ H

/-- The reusable batch-closing theorem (proved in `RouteBatches`). -/
abbrev ClosingLemma (V : Type*) [DecidableEq V] : Prop :=
  ∀ {W R : Finset V} {E F used : ES V} {rel : V → V → Prop} {bs : Jobs V} {m f d t : ℕ},
    Disjoint W R → used ⊆ E → F ⊆ inside E W → Packing W F rel bs →
    used.card + bs.flatten.length * t ≤ m → (∀ b ∈ bs, b.length * t ≤ f) →
    (∀ v ∈ W, deg used v + (terminals bs).count v ≤ d) → CanJoin E W R rel m f d t →
    ∃ Q : ES V, Routed W E F used Q bs.length ∧ Q.card ≤ bs.flatten.length * t ∧
      ∀ v ∈ W, deg Q v ≤ (terminals bs).count v

end EG.Route
