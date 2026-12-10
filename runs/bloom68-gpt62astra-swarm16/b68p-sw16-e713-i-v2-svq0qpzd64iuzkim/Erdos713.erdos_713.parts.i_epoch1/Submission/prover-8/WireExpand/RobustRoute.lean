import Submission.StarWire.BadRoute
import Submission.WireExpand.Expand
import Submission.WireExpand.Ordinary
import Submission.WireExpand.ReadReturn

/-! # From robust bipartite atoms to ordinary star routes -/

namespace Erdos713.WireExpand

open scoped Classical

/-- Realize a robust atom by expanding its return in the ordinary host. Each local
route may use its own footprint. Only strict interiors of the result must avoid `S`. -/
theorem realizeBip {X Y M P : Type*} {G : SimpleGraph P} (N : WireConflict.Bip X Y M)
    {n ℓ K : ℕ} (hn : 0 < n) (fx : X → Star G) (fy : Y → Star G)
    (vx : X → Finset P) (vy : Y → Finset P) (foot : M → Finset P)
    (hx : ∀ x, (fx x).labels = vx x) (hy : ∀ y, (fy y).labels = vy y)
    (hf : ∀ m, (foot m).card ≤ 5)
    (supply : ∀ m (B : Finset P), B.card ≤ expansionBudget n ℓ 5 5 K →
      Nonempty (OrdRoute G (fx (N.left m)) (fy (N.right m)) ℓ (B \ foot m)))
    (m : M) (hgood : N.Robust vx vy foot n K m) :
    ∀ S : Finset P, S.card ≤ K → Nonempty (OrdRoute G (fx (N.left m)) (fy (N.right m)) (n * ℓ) S) := by
  intro S hS
  -- The omitted dart is `.inr m`: its destination is the left endpoint of the return.
  obtain ⟨r⟩ := hgood S hS
  obtain ⟨sk⟩ := readReturn_map r (Sum.elim fx fy) Star.labels
    (fun | .inl x => hx x | .inr y => hy y)
  have budget : expansionBudget n ℓ 5 5 S.card ≤ expansionBudget n ℓ 5 5 K :=
    Nat.add_le_add_right hS _
  apply sk.expand (s := 5) (f := 5) hn (fun x => (Star.card_labels x).le)
    (fun d _ => hf (WireConflict.Bip.atom d))
  intro d _ B hB
  cases d with
  | inl e => exact supply e B (hB.trans budget)
  | inr e => exact (supply e B (hB.trans budget)).map OrdRoute.symm

end Erdos713.WireExpand
