import Submission.ShadowPencilChart
import Submission.Round.SwitchTable

/-! # Completing a typed partial Latin board; accounting by successful tests

The board can have any finite cell type. Its three numberings are common to
all cells of the board. A complete row extension preserves every actual cell.
For counting *successes* we only need to mark the first corner: this suffices
to bound the holes, and independently bounds the unconditional switch error.
-/

namespace Shadow713.Pencil

open Finset Detour713
open scoped Classical
noncomputable section

/-- Every pair of coordinates determines the cell. -/
structure Board (B : Type*) (D : ℕ) where
  idx : Axis → B → Fin D
  pair : ∀ {d e : Axis}, d ≠ e → ∀ {a b : B}, idx d a = idx d b → idx e a = idx e b → a = b

namespace Board

variable {B : Type*} [Fintype B] {D : ℕ} (G : Board B D)

private theorem row_extension (r : Fin D) : ∃ π : Equiv.Perm (Fin D), ∀ b, G.idx .row b = r →
    π (G.idx .col b) = G.idx .symb b := by
  let R := {b : B // G.idx .row b = r}
  have inj (d : Axis) (hd : .row ≠ d) : Function.Injective (fun b : R ↦ G.idx d b.val) :=
    fun a b he ↦ Subtype.ext (G.pair hd (a.property.trans b.property.symm) he)
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair _ _ (inj .col (by decide)) (inj .symb (by decide))
  exact ⟨π, fun b hb ↦ hπ ⟨b,hb⟩⟩

private def rowPerm (r : Fin D) := (G.row_extension r).choose

private theorem rowPerm_cell (b : B) : G.rowPerm (G.idx .row b) (G.idx .col b) = G.idx .symb b :=
  (G.row_extension _).choose_spec b rfl

def table : SwitchTable D where
  row := G.rowPerm
  occupied := univ.image fun b ↦ (G.idx .row b, G.idx .col b)
  column_inj := by
    intro i j h hi hj he
    obtain ⟨a, _, ha⟩ := mem_image.mp hi
    obtain ⟨b, _, hb⟩ := mem_image.mp hj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
    obtain ⟨rfl, hc⟩ := Prod.mk.inj hb
    rw [G.rowPerm_cell, ← hc, G.rowPerm_cell] at he
    exact congrArg (G.idx .row) (G.pair (by decide : Axis.col ≠ .symb) hc.symm he)

theorem occupied_cell (b : B) : (G.idx .row b, G.idx .col b) ∈ G.table.occupied :=
  mem_image.mpr ⟨b, mem_univ _, rfl⟩

theorem table_cell (b : B) : G.table.row (G.idx .row b) (G.idx .col b) = G.idx .symb b := G.rowPerm_cell b

end Board

variable {D : ℕ} (T : SwitchTable D)

/-- Successful switches whose first corner comes from an actual cell. -/
def hits : Finset (SwitchTable.Triple D) := T.errorsᶜ.filter fun t ↦ (t.1, t.2.2) ∈ T.occupied

theorem mem_hits {i j h : Fin D} : (i,j,h) ∈ hits T ↔
    T.row j h = T.row i (T.mate i j h) ∧ (i,h) ∈ T.occupied := by
  simp [hits]

theorem hits_add_error_le : (hits T).card + T.error ≤ D^3 := by
  calc
    _ ≤ T.errorsᶜ.card + T.errors.card := Nat.add_le_add_right (card_le_card (filter_subset _ _)) _
    _ = _ := by rw [card_compl_add_card]; simp [SwitchTable.Triple]; ring

theorem hits_le_occupied : (hits T).card ≤ D * T.occupied.card := by
  let pack (x : ↥(hits T)) : ↥T.occupied × Fin D :=
    (⟨(x.val.1, x.val.2.2), (mem_filter.mp x.property).2⟩, x.val.2.1)
  have hinj : Function.Injective pack := by
    intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun c ↦ c.1.val.1) h)
      (Prod.ext (congrArg Prod.snd h) (congrArg (fun c ↦ c.1.val.2) h)))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm D] using
    Fintype.card_le_of_injective pack hinj

theorem cost_of_hits : T.error + D*T.holes + 2*(hits T).card ≤ 2*D^3 := by
  have hc : T.occupied.card ≤ D^2 := by simpa [pow_two] using T.occupied.card_le_univ
  have hc' : D*T.holes + D*T.occupied.card = D^3 := by
    rw [← Nat.mul_add, SwitchTable.holes, Nat.sub_add_cancel hc]; ring
  have := hits_le_occupied T
  have := hits_add_error_le T
  omega

end
end Shadow713.Pencil
