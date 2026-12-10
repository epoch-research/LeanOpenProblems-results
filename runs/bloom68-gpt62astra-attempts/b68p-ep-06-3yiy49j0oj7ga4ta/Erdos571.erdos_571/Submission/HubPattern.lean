import Submission.HubPatternInvariant

/-! # Realizing the lifted rooted power in a host

The power of `B_{m+1}(P)` uses both *shared* hubs and one private interior
per (petal, old edge, interior position). A placement of the old power diagram
therefore gives an ordinary, not necessarily induced, copy. Its spokes to old
roots are deliberately not used.
-/

namespace PowerAlgebra.Pattern
open SimpleGraph

namespace HubLift
variable {r a b m t : ℕ}

/-- Slots on which `Hub.Placement.inj` asserts simultaneous injectivity. -/
abbrev Slots (r a b m t : ℕ) := Bool ⊕ PowerLabel r a t ⊕ ((Fin t × Fin b) × Fin m)

private def toSlots : PowerLabel (r+2) (a+m*b) t → Slots r a b m t
  | .inl u => Sum.elim (fun v => .inr (.inl (.inl v))) Sum.inl (rootEquiv.symm u)
  | .inr (i,n) => Sum.elim (fun v => .inr (.inl (.inr (i,v))))
      (fun p => .inr (.inr ((i,p.2),p.1))) (innerEquiv.symm n)

private def fromSlots : Slots r a b m t → PowerLabel (r+2) (a+m*b) t
  | .inl c => .inl (rootEquiv (.inr c))
  | .inr (.inl (.inl u)) => .inl (rootEquiv (.inl u))
  | .inr (.inl (.inr (i,n))) => .inr (i,innerEquiv (.inl n))
  | .inr (.inr ((i,e),j)) => .inr (i,innerEquiv (.inr (j,e)))

/-- The correspondence is exact, even for no petals or no subdivision positions. -/
def slotsEquiv : PowerLabel (r+2) (a+m*b) t ≃ Slots r a b m t where
  toFun := toSlots
  invFun := fromSlots
  left_inv := by
    rintro (u | ⟨i,n⟩)
    · obtain ⟨u | c,rfl⟩ := rootEquiv.surjective u <;> simp [toSlots, fromSlots]
    · obtain ⟨n | ⟨j,e⟩,rfl⟩ := (innerEquiv (a := a) (b := b) (m := m)).surjective n <;>
        simp [toSlots, fromSlots]
  right_inv := by
    rintro (c | ((u | ⟨i,n⟩) | ⟨⟨i,e⟩,j⟩)) <;> simp [toSlots, fromSlots]

variable {P : Pattern r a b} {V : Type} {G : SimpleGraph V} (Q : Hub.Placement G (P.powerDiagram t) m)

/-- Evaluate the semantic labels in one specified petal. -/
def placeVertex (i : Fin t) : Vertex r a b m → V
  | .hub c => Q.hub c
  | .branch v => Q.branch (liftLabel i v)
  | .mid e j => Hub.mid (Q.route (i,e)) j

private def placePower : PowerLabel (r+2) (a+m*b) t → V :=
  Sum.elim Q.hub (Sum.elim Q.branch (fun p => Hub.mid (Q.route p.1) p.2)) ∘ slotsEquiv

private theorem placePower_injective : Function.Injective (placePower Q) := Q.inj.comp slotsEquiv.injective

private theorem placePower_lift (i : Fin t) (v : Vertex r a b m) :
    placePower Q (liftLabel i (encode v)) = placeVertex Q i v := by
  rcases v with ⟨u | n⟩ | c | ⟨e,j⟩ <;>
    simp [placePower, placeVertex, slotsEquiv, toSlots, liftLabel, encode]

/-- Coordinates are counted from the OLD left, not from the newly oriented
left endpoint of an individual segment. -/
lemma placeVertex_point (i : Fin t) (e : Fin b) (j : Fin (m+2)) :
    placeVertex Q i (point P m e j) = Q.route (i,e) j := by
  apply positions m (C := fun j => placeVertex Q i (point P m e j) = Q.route (i,e) j) _ _ _ j
  · rw [point_zero]; exact (Q.start_eq (i,e)).symm
  · rw [point_last]; exact (Q.end_eq (i,e)).symm
  · intro j; rw [point_mid]; rfl

private theorem placePower_row (i : Fin t) (q : Row a b m) :
    G.Adj (placePower Q (liftLabel i (encode (start P m q)))) (placePower Q (liftLabel i (encode (finish P m q)))) := by
  rw [placePower_lift, placePower_lift]
  rcases q with ⟨j,e⟩ | n
  · simpa only [start, finish, placeVertex_point] using (Q.walk (i,e) j)
  · have h := Q.spoke (liftLabel i (.inr n))
    change G.Adj (Q.hub (P.powerSide (liftLabel i (.inr n)))) (Q.branch (liftLabel i (.inr n))) at h
    simpa only [start, finish, placeVertex, powerSide_liftLabel] using h

end HubLift
open HubLift

variable {r a b m t : ℕ} (P : Pattern r a b) {V : Type} {G : SimpleGraph V}

/-- A placement contains the clean power of the rooted transform. Only the
spokes to old interiors are invoked; sharing the new root labels across petals
agrees with using one host hub per old side. -/
def hubLiftCopy (Q : Hub.Placement G (P.powerDiagram t) m) : ((P.hubLift m).powerGraph t).Copy G where
  toHom := ⟨placePower Q, by
    intro x y h
    rcases (P.hubLift_powerGraph_adj m).mp h with ⟨i,q, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact placePower_row Q i q
    · exact (placePower_row Q i q).symm⟩
  injective' := placePower_injective Q

@[simp] theorem hubLiftCopy_lift (Q : Hub.Placement G (P.powerDiagram t) m) (i : Fin t) (v : Vertex r a b m) :
    P.hubLiftCopy Q (liftLabel i (encode v)) = placeVertex Q i v := placePower_lift Q i v

@[simp] theorem hubLiftCopy_hub (Q : Hub.Placement G (P.powerDiagram t) m) (c : Bool) :
    P.hubLiftCopy Q (.inl (rootEquiv (.inr c))) = Q.hub c := by
  change placePower Q _ = _
  simp [placePower, slotsEquiv, toSlots]

@[simp] theorem hubLiftCopy_oldRoot (Q : Hub.Placement G (P.powerDiagram t) m) (u : Fin r) :
    P.hubLiftCopy Q (.inl (rootEquiv (.inl u))) = Q.branch (.inl u) := by
  change placePower Q _ = _
  simp [placePower, slotsEquiv, toSlots]

/-- The ordinary subgraph comparison for every power, without any parity,
connectivity, positivity, or side-occupancy hypothesis on the given placement. -/
theorem hubLift_powerGraph_isContained_of_placement (hp : Nonempty (Hub.Placement G (P.powerDiagram t) m)) :
    (P.hubLift m).powerGraph t ⊑ G := hp.map P.hubLiftCopy

end PowerAlgebra.Pattern
