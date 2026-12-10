import Submission.Rigidity713.RowsCoordinates

/-! # Completing and counting the chart cells

A present cell is keyed by (column, symbol), i.e. coordinates 0 and 2. On each
column the symbol and the row are injective functions of the point. An extension
of this pair of injections gives the desired permutation of `Fin q`.
-/

open SimpleGraph Finset Fintype
open scoped Classical

namespace Rigidity713.Chart

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ} (D : Chart G q)

def present (i z : Fin q) : Prop := ∃ u : D.T, D.coord 0 u = i ∧ D.coord 2 u = z

/-- An actual cell, with its three specified labels in column, row, symbol order. -/
structure CellAt (u : D.T) (i h z : Fin q) : Prop where
  col : D.coord 0 u = i
  row : D.coord 1 u = h
  symb : D.coord 2 u = z

def Completes (f : Fin q → Equiv.Perm (Fin q)) : Prop :=
  ∀ u : D.T, f (D.coord 0 u) (D.coord 2 u) = D.coord 1 u

theorem exists_completion (hl : Linear G) : ∃ f, D.Completes f := by
  classical
  have one (i : Fin q) : ∃ e : Equiv.Perm (Fin q),
      ∀ u : D.T, D.coord 0 u = i → e (D.coord 2 u) = D.coord 1 u := by
    let C := {u : D.T // D.coord 0 u = i}
    have inj (k : Fin 3) (hk : (0 : Fin 3) ≠ k) :
        Function.Injective (fun u : C => D.coord k u.val) := by
      intro u v huv
      exact Subtype.ext (D.eq_of_two_coords hl hk (u.property.trans v.property.symm) huv)
    obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair
      (fun u : C => D.coord 2 u.val) (fun u : C => D.coord 1 u.val)
      (inj 2 (by decide)) (inj 1 (by decide))
    exact ⟨e, fun u hu => he ⟨u, hu⟩⟩
  choose f hf using one
  exact ⟨f, fun u => hf _ u rfl⟩

theorem cell_of_present {f : Fin q → Equiv.Perm (Fin q)} (he : D.Completes f) {i z : Fin q}
    (h : D.present i z) : ∃ u : D.T, D.CellAt u i (f i z) z := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u, rfl, (he u).symm, rfl⟩

theorem latin_of_completion (hl : Linear G) {f : Fin q → Equiv.Perm (Fin q)} (he : D.Completes f)
    {i j z : Fin q} (hi : D.present i z) (hj : D.present j z) (hrow : f i z = f j z) : i = j := by
  obtain ⟨u, hu⟩ := D.cell_of_present he hi
  obtain ⟨v, hv⟩ := D.cell_of_present he hj
  have huv := D.eq_of_two_coords hl (by decide : (1 : Fin 3) ≠ 2)
    ((hu.row.trans hrow).trans hv.row.symm) (hu.symb.trans hv.symb.symm)
  exact (hu.col.symm.trans (congrArg (D.coord 0) huv)).trans hv.col

/-- The filled keys are the injective image of `T`, not an overcount with multiplicities. -/
theorem holes_present (hl : Linear G) : holes D.present = q^2 - D.T.card := by
  classical
  let key : D.T ↪ Fin q × Fin q := ⟨fun u => (D.coord 0 u, D.coord 2 u), fun _ _ h =>
    D.eq_of_two_coords hl (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  have filled : univ.filter (fun x : Fin q × Fin q => D.present x.1 x.2) = univ.map key := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨u, hcol, hsymb⟩ := (Finset.mem_filter.mp hx).2
      exact mem_map.mpr ⟨u, mem_univ _, Prod.ext hcol hsymb⟩
    · intro hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _, u, rfl, rfl⟩
  rw [holes, ← Finset.compl_filter, card_compl, filled, card_map]
  simp [pow_two]

end Rigidity713.Chart
