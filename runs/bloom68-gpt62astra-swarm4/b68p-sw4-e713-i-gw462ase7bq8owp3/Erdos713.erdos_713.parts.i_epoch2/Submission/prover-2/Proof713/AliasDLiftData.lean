import Submission.Proof713.Seq713

/-! Seats in the full double for lifting an ordinary split-Fano copy. All 15 old base
labels and all 42 fresh base labels live in a *single* type. The seat assignment is
injective on the entire 86-vertex pattern, not just separately on its two sides. -/

open SimpleGraph Function Finset
open scoped Classical
noncomputable section
namespace Erdos713.AliasDLift
open Alias

abbrev Old := I ⊕ Fin 8

inductive Petal | q | w | v | r | join | s
  deriving DecidableEq

instance : Fintype Petal := ⟨{.q,.w,.v,.r,.join,.s}, by rintro (_|_|_|_|_|_) <;> simp⟩

/-- `p -- w -- q -- join -- v -- r -- p` and the extra edge `p -- s`. -/
structure Hex {U : Type*} (G : SimpleGraph U) (p : U) (f : Petal → U) : Prop where
  pw : G.Adj p (f .w)
  qw : G.Adj (f .q) (f .w)
  qj : G.Adj (f .q) (f .join)
  vj : G.Adj (f .v) (f .join)
  vr : G.Adj (f .v) (f .r)
  pr : G.Adj p (f .r)
  ps : G.Adj p (f .s)

private abbrev Base := Old ⊕ I × Petal
private abbrev Seats := Base × Fin 2

private def pointSeat : Point → Seats
  | .a i => (.inl (.inl i), 0)
  | .x i => (.inl (.inl i), 1)
  | .y i => (.inr (i, .q), 0)
  | .b i => (.inr (i, .v), 0)

private def lineSeat : Line → Seats
  | .w i => (.inr (i, .w), 0)
  | .t i => (.inr (i, .w), 1)
  | .r i d => (.inr (i, .r), d)
  | .u i => (.inr (i, .join), 0)
  | .s i => (.inr (i, .s), 0)
  | .row j d => (.inl (.inr j), d)

private def decode : Seats → Vertex
  | (.inl (.inl i), d) => if d = 0 then pt (.a i) else pt (.x i)
  | (.inl (.inr j), d) => ln (.row j d)
  | (.inr (i,.w), d) => if d = 0 then ln (.w i) else ln (.t i)
  | (.inr (i,.q), _) => pt (.y i)
  | (.inr (i,.v), _) => pt (.b i)
  | (.inr (i,.r), d) => ln (.r i d)
  | (.inr (i,.join), _) => ln (.u i)
  | (.inr (i,.s), _) => ln (.s i)

private theorem decode_seat : LeftInverse decode (Sum.elim pointSeat lineSeat) := by decide

variable {U : Type*} {G : SimpleGraph U}

private def seatLabel (e : Binary.D.Copy G) (z : I × Petal ↪ U)
    (sep : ∀ a b, e a ≠ z b) : Seats ↪ U × Fin 2 :=
  let f : Base ↪ U := ⟨Sum.elim e z, Sum.elim_injective.mpr ⟨e.injective,z.injective,sep⟩⟩
  f.prodMap (Function.Embedding.refl _)

/-- Deterministic assembly from disjoint freshly labeled hexagons and the actual D copy. -/
def copyOfHex (e : Binary.D.Copy G) (z : I × Petal ↪ U) (sep : ∀ a b, e a ≠ z b)
    (hex : ∀ i, Hex G (e (.inl i)) (fun t => z (i,t))) : H.Copy (double G) := by
  let L := seatLabel e z sep
  have inj : Injective (L ∘ Sum.elim pointSeat lineSeat) := L.injective.comp decode_seat.injective
  refine copyOfFlags (L ∘ pointSeat) (L ∘ lineSeat) (inj.comp Sum.inl_injective)
    (inj.comp Sum.inr_injective) (fun p l h => Sum.inl_ne_inr (inj (a₁ := pt p) (a₂ := ln l) h)) ?_
  have row (i : I) (j : Fin 8) (h : i ∈ Binary.table j) : G.Adj (e (.inl i)) (e (.inr j)) :=
    e.toHom.map_adj (show Binary.D.Adj (.inl i) (.inr j) from h)
  intro p l h
  cases l with
  | w i => rcases (flag_w ..).mp h with rfl|rfl|rfl <;> first | exact (hex i).pw | exact (hex i).qw
  | t i => rcases (flag_t ..).mp h with rfl|rfl <;> first | exact (hex i).pw | exact (hex i).qw
  | s i => rcases (flag_s ..).mp h with rfl|rfl <;> exact (hex i).ps
  | r i d => rcases (flag_r ..).mp h with rfl|rfl <;> first | exact (hex i).pr | exact (hex i).vr
  | u i => rcases (flag_u ..).mp h with rfl|rfl <;> first | exact (hex i).qj | exact (hex i).vj
  | row j d =>
    rcases (flag_row ..).mp h with rfl | rfl | ⟨_,i,hi,rfl⟩
    · exact row _ j ((mem_table_iff ..).mpr (Or.inl rfl))
    · exact row _ j ((mem_table_iff ..).mpr (Or.inr (Or.inl rfl)))
    · exact row _ j ((mem_table_iff ..).mpr (Or.inr (Or.inr hi)))

@[simp] theorem copyOfHex_a (e : Binary.D.Copy G) (z sep hex) (i : I) :
    copyOfHex e z sep hex (pt (.a i)) = (e (.inl i),0) := rfl
@[simp] theorem copyOfHex_x (e : Binary.D.Copy G) (z sep hex) (i : I) :
    copyOfHex e z sep hex (pt (.x i)) = (e (.inl i),1) := rfl
@[simp] theorem copyOfHex_row (e : Binary.D.Copy G) (z sep hex) (j : Fin 8) (d : Fin 2) :
    copyOfHex e z sep hex (ln (.row j d)) = (e (.inr j),d) := rfl

end Erdos713.AliasDLift
