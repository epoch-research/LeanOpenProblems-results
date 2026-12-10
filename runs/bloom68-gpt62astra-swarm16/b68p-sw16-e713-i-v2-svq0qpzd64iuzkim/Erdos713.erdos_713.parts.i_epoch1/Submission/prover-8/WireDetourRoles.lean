import Submission.WireGraph
import Submission.WireGlue

/-! # Role indices for gluing the detoured seven-wire graph

The two endpoint stars, the entire terminal wire interior, and the two new
vertices are fixed before gluing the six long wire interiors. The equivalence
below just regroups these indices; it does not select any host vertices.
-/

namespace Erdos713.WireDetourRoles

open WireGraph

/-- The two original endpoint stars. -/
abbrev Ep := Bool × Slot 7

/-- All roles already assigned before the six long wires are glued. -/
abbrev PPlus := Ep ⊕ ((Fin (numInternal (Fin.last 6)) × Slot 3) ⊕ Bool)

/-- The fixed roles together with the six private interiors. -/
abbrev Roles := PPlus ⊕ (Σ j : Fin 6, Fin (numInternal j.castSucc) × Slot 3)

private def splitInner (j : Fin 7) (p : Fin (numInternal j) × Slot 3) : Roles :=
  if h : j = Fin.last 6 then .inl (.inr (.inl (h ▸ p)))
  else .inr ⟨j.castLT (Fin.val_lt_last h), p⟩

private theorem splitInner_castSucc (j : Fin 6) (p : Fin (numInternal j.castSucc) × Slot 3) :
    splitInner j.castSucc p = .inr ⟨j, p⟩ := dif_neg (Fin.castSucc_ne_last j)

private def pack : HV → Roles
  | .inl (.inl p) => .inl (.inl p)
  | .inl (.inr ⟨j, p⟩) => splitInner j p
  | .inr b => .inl (.inr (.inr b))

private def unpack : Roles → HV
  | .inl (.inl p) => .inl (.inl p)
  | .inl (.inr (.inl p)) => .inl (.inr ⟨Fin.last 6, p⟩)
  | .inl (.inr (.inr b)) => .inr b
  | .inr ⟨j, p⟩ => .inl (.inr ⟨j.castSucc, p⟩)

/-- Reindex the vertices of the detour for `WireGlue`, keeping every slot and
layer index unchanged on its own wire. -/
def roleEquiv : HV ≃ Roles where
  toFun := pack
  invFun := unpack
  left_inv := by
    rintro ((p | ⟨j, p⟩) | b)
    · rfl
    · change unpack (splitInner j p) = _
      unfold splitInner
      split
      next h => subst j; rfl
      next => rfl
    · rfl
  right_inv := by
    rintro ((p | (p | b)) | ⟨j, p⟩)
    · rfl
    · rfl
    · rfl
    · exact splitInner_castSucc j p

@[simp] theorem roleEquiv_inl_inl (p : Ep) :
    roleEquiv (.inl (.inl p)) = .inl (.inl p) := rfl

@[simp↓] theorem roleEquiv_inl_last (p : Fin (numInternal (Fin.last 6)) × Slot 3) :
    roleEquiv (.inl (.inr ⟨Fin.last 6, p⟩)) = .inl (.inr (.inl p)) := rfl

@[simp↓] theorem roleEquiv_inl_castSucc (j : Fin 6) (p : Fin (numInternal j.castSucc) × Slot 3) :
    roleEquiv (.inl (.inr ⟨j.castSucc, p⟩)) = .inr ⟨j, p⟩ := splitInner_castSucc j p

@[simp] theorem roleEquiv_endpoint (b : Bool) (s : Slot 7) :
    roleEquiv (.inl (endpoint b s)) = .inl (.inl (b, s)) := rfl

@[simp↓] theorem roleEquiv_terminal (i : Fin (numInternal (Fin.last 6))) (s : Slot 3) :
    roleEquiv (.inl (inner (Fin.last 6) i s)) = .inl (.inr (.inl (i, s))) := rfl

@[simp↓] theorem roleEquiv_long (j : Fin 6) (i : Fin (numInternal j.castSucc)) (s : Slot 3) :
    roleEquiv (.inl (inner j.castSucc i s)) = .inr ⟨j, i, s⟩ := splitInner_castSucc j (i, s)

@[simp] theorem roleEquiv_detour (b : Bool) :
    roleEquiv (.inr b) = .inl (.inr (.inr b)) := rfl

-- A surrounding simplification (e.g. coercing `roleEquiv.toEmbedding`) may
-- already have normalized `Fin.last 6` to the numeral `6`.
@[simp] private theorem roleEquiv_inl_six (p : Fin (numInternal 6) × Slot 3) :
    roleEquiv (.inl (.inr ⟨6, p⟩)) = .inl (.inr (.inl p)) := rfl

@[simp] private theorem roleEquiv_inner_six (i : Fin (numInternal 6)) (s : Slot 3) :
    roleEquiv (.inl (inner 6 i s)) = .inl (.inr (.inl (i, s))) := rfl

@[simp] theorem roleEquiv_symm_endpoint (p : Ep) :
    roleEquiv.symm (.inl (.inl p)) = .inl (endpoint p.1 p.2) := rfl

@[simp] theorem roleEquiv_symm_terminal (p : Fin (numInternal (Fin.last 6)) × Slot 3) :
    roleEquiv.symm (.inl (.inr (.inl p))) = .inl (inner (Fin.last 6) p.1 p.2) := rfl

@[simp] theorem roleEquiv_symm_long (j : Fin 6) (p : Fin (numInternal j.castSucc) × Slot 3) :
    roleEquiv.symm (.inr ⟨j, p⟩) = .inl (inner j.castSucc p.1 p.2) := rfl

@[simp] theorem roleEquiv_symm_detour (b : Bool) :
    roleEquiv.symm (.inl (.inr (.inr b))) = .inr b := rfl

/- Role counts

The budget is the cardinality of the whole sum of roles. Transport the known
vertex counts along `roleEquiv` (or definitionally, for the ordinary graph),
without enumerating any long wire interior.
-/

@[simp] theorem card_Ep : Fintype.card Ep = 18 := by
  simp only [Ep, Slot, Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]

@[simp] theorem card_slot3 : Fintype.card (Slot 3) = 5 := by
  simp only [Slot, Fintype.card_option, Fintype.card_fin]

@[simp] theorem budget_detour :
    WireGlue.budget PPlus (fun j : Fin 6 => Fin (numInternal j.castSucc) × Slot 3) = 239840010 :=
  calc
    _ = Fintype.card Roles := WireGlue.budget_eq_card _ _
    _ = Fintype.card HV := Fintype.card_congr roleEquiv.symm
    _ = _ := card_HV

@[simp] theorem budget_ordinary :
    WireGlue.budget Ep (fun j : Fin 7 => Fin (numInternal j) × Slot 3) = 239840008 :=
  (WireGlue.budget_eq_card _ _).trans card_V

end Erdos713.WireDetourRoles
