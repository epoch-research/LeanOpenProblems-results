import FormalConjecturesUtil
import Submission.PathCounting.Basic
import Submission.PathCounting.Upper
import Submission.PathCounting.Lower

/-!
# Sequence-based path counting for the Erdős 571 upper argument

All declarations are in `Erdos571Proof`. The shared types are

* `WalkSeq G l = {p : Fin (l+1) → V // ∀ i, G.Adj (p i.castSucc) (p i.succ)}`;
* `Path G l = {p : Fin (l+1) → V // Function.Injective p ∧
    ∀ i, G.Adj (p i.castSucc) (p i.succ)}`.

Both coerce to their underlying functions and have finite instances. The operations
`initial`, `terminal`, `reverse`, `subpath a m h`, `init`, `tail`, and `snoc` act on
these sequences. In particular `subpath a m h` has length `m`, starts at index `a`,
and requires `h : a + m ≤ l`. Evaluation and composition lemmas are in `Basic`.

For `∀ v, G.degree v ≤ D`, the principal upper bounds are:

* `WalkSeq.card_from_le`: at most `D^l` walks from a fixed initial vertex;
* `Path.card_le`: at most `Fintype.card V * D^l` oriented injective paths;
* `Path.card_containing_le`: at most `(l+1) * D^l` paths through a fixed vertex;
* `Path.card_subpath_le`: at most `D^(L-l)` extensions of a fixed contiguous path
  **at a fixed position**;
* `Path.card_has_subpath_property_le`: the union bound for a family of subpaths,
  including the factor `L-l+1` for the possible positions;
* `Path.card_meeting_le`: the union bound for a forbidden vertex set.

`Path.card_ge` gives `Fintype.card V * (δ-L)^L` as a lower bound from
`∀ v, δ ≤ G.degree v`. This needs no hypothesis `2*L ≤ δ`; under that hypothesis,
`Path.card_mul_two_pow_ge` also gives a division-free constant-fraction bound.
Versions using `G.maxDegree` and `G.minDegree` are included.

Subfamily counts use `Nat.card` to avoid decidability assumptions on their defining
predicates. For finite vertex types all counted types are finite, and
`Nat.card_eq_fintype_card` converts these to `Fintype.card`.
-/

namespace Erdos571Proof

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

/-- The two-sided counting estimate, in `Fintype.card` form. -/
theorem Path.card_bounds (δ D : ℕ) (hδ : ∀ v, δ ≤ G.degree v)
    (hD : ∀ v, G.degree v ≤ D) (L : ℕ) :
    Fintype.card V * (δ - L) ^ L ≤ Fintype.card (Path G L) ∧
      Fintype.card (Path G L) ≤ Fintype.card V * D ^ L :=
  ⟨Path.fintype_card_ge δ hδ L, Path.fintype_card_le D hD L⟩

end Erdos571Proof
