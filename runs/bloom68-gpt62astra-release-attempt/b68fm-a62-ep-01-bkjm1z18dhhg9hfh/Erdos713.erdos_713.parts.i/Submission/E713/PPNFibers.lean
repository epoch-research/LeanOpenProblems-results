import Submission.E713.PPNRaw

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A prescribed pair of rows costs at most `L`; a mark and a witness
identify a unique book, within which a second row encodes the wedge. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PPN
open PFL (Triple)
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s L : ℕ} {B : Finset (Book V)}

theorem pair_cap (x y : Raw B L → V) (foot : ∀ i, (x i,y i) ∈ i.t.foot) (v u : V) :
    num (fun i ↦ x i = v ∧ y i = u) ≤ L := by
  let I := {i : Raw B L // x i = v ∧ y i = u}
  change Nat.card I ≤ _
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr hn =>
    have uses (i : I) : (v,u) ∈ i.val.t.foot := by simpa only [i.property.1,i.property.2] using foot i.val
    have own (i : I) : i.val.book ∈ owners B v u := by
      obtain ⟨hv,hu,_⟩ := mem_offDiag.mp (uses i)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨i.val.member,i.val.marks hv⟩,i.val.marks hu⟩
    let tag (i : I) : ↥(owners B v u) := ⟨i.val.book,own i⟩
    have inj : Function.Injective tag := fun i j h ↦ Subtype.ext
      (Raw.eq_of_pair (congrArg Subtype.val h) (uses i) (uses j))
    obtain ⟨i⟩ := hn
    calc
      _ ≤ Nat.card ↥(owners B v u) := Nat.card_le_card_of_injective tag inj
      _ = freq B v u := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := i.val.light _ (uses i)

theorem resource_cap (P : Packing G s B) (v u : V) :
    num (fun i : Raw B L ↦ (i.book.left = v ∨ i.book.right = v) ∧ u ∈ i.t.points) ≤ s := by
  let I := {i : Raw B L // (i.book.left = v ∨ i.book.right = v) ∧ u ∈ i.t.points}
  change Nat.card I ≤ _
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr hn =>
    obtain ⟨a⟩ := hn
    have own (i : I) : i.val.book = a.val.book := P.owner i.val.member a.val.member
      (i.val.marks i.property.2) (a.val.marks a.property.2) i.property.1 a.property.1
    let other (i : I) := if u = i.val.t.x then i.val.t.y else i.val.t.x
    have joined (i : I) : (u,other i) ∈ i.val.t.foot := by
      refine mem_offDiag.mpr ⟨i.property.2,?_,?_⟩
      · by_cases hx : u = i.val.t.x <;> simp [other,hx,Triple.points]
      · by_cases hx : u = i.val.t.x
        · simpa [other,hx] using i.val.wedge.ne
        · simp [other,hx]
    let tag (i : I) : ↥a.val.book.rows := ⟨other i,own i ▸ i.val.marks (mem_offDiag.mp (joined i)).2.1⟩
    have inj : Function.Injective tag := by
      intro i j h
      have he : other i = other j := congrArg Subtype.val h
      exact Subtype.ext (Raw.eq_of_pair ((own i).trans (own j).symm) (joined i) (by rw [he]; exact joined j))
    calc
      _ ≤ Nat.card ↥a.val.book.rows := Nat.card_le_card_of_injective tag inj
      _ = a.val.book.rows.card := by simp [Nat.card_eq_fintype_card]
      _ = s := (P.valid _ a.val.member).size

end Erdos713Partial.Prism.PPN
