import Submission.D713GadgetDefs

/-! Clone allocation for a lift. Different `Group` names must be assigned
different base vertices. Within a group, `code` specifies the clone exactly. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713.Gadget
open SimpleGraph Function

inductive Group (L : ℕ) where
  | pt (x : Fin 7)
  | root (r : BookID L)
  | other (j : Link L)
  | mate (r : BookID L)
  | fresh (r : BookID L) (p : Page L)
  deriving DecidableEq, Fintype

variable {V : Type*} {L : ℕ} {Q : SimpleGraph V}

/-- Adjacencies requested of the base assignment. Beyond the prescribed
split these are all requests for a new neighbor of just one older name. -/
structure Layout (L : ℕ) (Q : SimpleGraph V) where
  group : Group L ↪ V
  thin (f : Flag) : Q.Adj (group (.pt f.1)) (group (.root (.inl f.2.1)))
  witC (j : Link L) : Q.Adj (group (.pt j.1.1)) (group (.root (.inr j)))
  witD (j : Link L) : Q.Adj (group (.pt j.1.1)) (group (.other j))
  spine (r : BookID L) : Q.Adj (group (.root r)) (group (.mate r))
  freshR (r : BookID L) (i : Fin (4*L)) : Q.Adj (group (.root r)) (group (.fresh r (.inl i)))
  freshM (r : BookID L) (i : Fin (4*L)) : Q.Adj (group (.mate r)) (group (.fresh r (.inr i)))

noncomputable def slotClone (L : ℕ) (x : Fin 7) : Slot L x ↪ Fin (k L) :=
  (Fintype.equivFin (Slot L x)).toEmbedding.trans (Fin.castLEEmb (slot_le L x))

/-- On an `inl` page the far interior pays at the root; on an `inr` page
the near interior pays at the mate. The unpaid interior uses a private group. -/
noncomputable def code : Vertex L → Group L × Fin (k L)
  | .state ⟨x,s⟩ => (.pt x, slotClone L x s)
  | .root r => (.root r, 0)
  | .other j => (.other j, 0)
  | .mate r => (.mate r, 0)
  | .near r (.inl i) => (.fresh r (.inl i), 0)
  | .far r (.inl i) => (.root r, i.succ)
  | .near r (.inr i) => (.mate r, i.succ)
  | .far r (.inr i) => (.fresh r (.inr i), 0)

private noncomputable def decode : Group L × Fin (k L) → Vertex L
  | (.pt x, i) => state x (invFun (slotClone L x) i)
  | (.root r, i) => Fin.cases (.root r) (fun j ↦ .far r (.inl j)) i
  | (.other j, _) => .other j
  | (.mate r, i) => Fin.cases (.mate r) (fun j ↦ .near r (.inr j)) i
  | (.fresh r (.inl i), _) => .near r (.inl i)
  | (.fresh r (.inr i), _) => .far r (.inr i)

theorem code_injective : Injective (code (L := L)) := by
  apply LeftInverse.injective (g := decode)
  rintro (⟨x,s⟩|r|j|r|⟨r,(i|i)⟩|⟨r,(i|i)⟩) <;> first | rfl | exact congrArg (state x) (leftInverse_invFun (slotClone L x).injective s)

/-- A layout in `Q` gives an ordinary (not necessarily induced) copy. -/
noncomputable def Layout.copy (T : Layout L Q) : (H L).Copy (blow Q (k L)) := by
  let f := T.group.prodMap (Embedding.refl (Fin (k L)))
  apply mkCopy (fun v ↦ f (code v)) (f.injective.comp code_injective)
  intro v w e
  cases e with
  | beforeC j | afterC j => exact T.witC j
  | beforeD j | afterD j => exact T.witD j
  | thin a => exact T.thin a
  | spine r => exact T.spine r
  | first r p => cases p with
    | inl i => exact T.freshR r i
    | inr i => exact T.spine r
  | middle r p => cases p with
    | inl i => exact (T.freshR r i).symm
    | inr i => exact T.freshM r i
  | last r p => cases p with
    | inl i => exact T.spine r
    | inr i => exact (T.freshM r i).symm

end D713.Gadget
