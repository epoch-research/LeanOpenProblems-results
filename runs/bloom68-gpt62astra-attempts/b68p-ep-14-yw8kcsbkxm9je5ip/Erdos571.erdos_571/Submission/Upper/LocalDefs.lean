import Submission.Upper.HubDefs
import Submission.Upper.BatchInput
import Submission.Lower.Power

/-! Local path estimates used by the path-of-hubs construction. We measure
counts at maximum degree scale `D`. In a `K`-almost-regular graph this only
changes fixed factors. `Few` allows the packing cutoff to depend on the
requested fraction; the subsequent degree threshold depends on both. -/

namespace Erdos571.Local
open Finset SimpleGraph Batch

variable {W V : Type} [Fintype V]

open Classical in
noncomputable def supportPaths (G : SimpleGraph V) (j k Q : ℕ) : Finset (Segment G j) :=
  @univ (Segment G j) (Fintype.ofFinite _) |>.filter fun p ↦ RichEnds G k Q (p.get 0) (p.get j)

lemma support_same (G : SimpleGraph V) (j s : ℕ) : supportPaths G j j s = rawRichPaths G j s := rfl

/-- A sparse path relation supported at length `j` and lifted at length `k`. -/
def FewSupport (H : SimpleGraph W) (j k : ℕ) : Prop :=
  ∀ A : ℕ, ∃ s D₀ : ℕ, ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    D₀ ≤ D → (∀ v, G.degree v ≤ D) → H.Free G → A * (supportPaths G j k s).card ≤ n * D^j

abbrev Few (H : SimpleGraph W) (j : ℕ) := FewSupport H j j

/-- Skeleton slots before choosing interiors of any of the long links. -/
abbrev Slots {h : ℕ} (a : Hub.Hubs h → ℕ) (t : ℕ) := Hub.Root a ⊕ (Fin t × Hub.Hubs h)
abbrev hubSlot {h t : ℕ} {a : Hub.Hubs h → ℕ} (z : Fin t) (i : Hub.Hubs h) : Slots a t := .inr (z,i)
abbrev shortSlot {h t : ℕ} {a : Hub.Hubs h → ℕ} (i : Hub.Hubs h) : Slots a t := .inl (.inl i)
abbrev termSlot {h t : ℕ} {a : Hub.Hubs h → ℕ} (l : Hub.Term a) : Slots a t := .inl (.inr l)
def dstSlot {h t : ℕ} {a : Hub.Hubs h → ℕ} (z : Fin t) : Hub.Link a → Slots a t
  | .inl i => hubSlot z i.succ
  | .inr l => termSlot l

structure Frame {h : ℕ} (a : Hub.Hubs h → ℕ) (k t : ℕ) (G : SimpleGraph V) (Q : ℕ) where
  slot : Slots a t ↪ V
  short : ∀ z i, G.Adj (slot (hubSlot z i)) (slot (shortSlot i))
  rich : ∀ z l, RichEnds G k Q (slot (hubSlot z (Hub.src l))) (slot (dstSlot z l))

end Erdos571.Local
