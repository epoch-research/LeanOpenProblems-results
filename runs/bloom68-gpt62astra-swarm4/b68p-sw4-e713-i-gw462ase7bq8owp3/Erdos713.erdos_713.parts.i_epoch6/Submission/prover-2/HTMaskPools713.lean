import Mathlib

/-! Pinned enumerations of the actual rows and columns, with injectivity on the
capacity interval. In particular column entries 0 and 1 are the two prescribed
neighbors, not merely two unspecified neighbors. -/
namespace HTMaskLift713
open Finset
open scoped Classical

noncomputable def rowSet {A B : Type*} [Fintype B] (S : A → B → Prop) (a : A) : Finset B :=
  univ.filter (S a)
noncomputable def colSet {A B : Type*} [Fintype A] (S : A → B → Prop) (b : B) : Finset A :=
  univ.filter (fun a => S a b)
noncomputable abbrev rowDeg {A B : Type*} [Fintype B] (S : A → B → Prop) (a : A) := (rowSet S a).card
noncomputable abbrev colDeg {A B : Type*} [Fintype A] (S : A → B → Prop) (b : B) := (colSet S b).card

def BelowInj {X : Type*} (n : ℕ) (f : ℕ → X) : Prop :=
  ∀ ⦃i j⦄, i < n → j < n → f i = f j → i = j

private theorem list_one {X : Type*} (s : Finset X) (x : X) (hx : x ∈ s) :
    ∃ f : ℕ → ↥s, BelowInj s.card f ∧ (f 0).val = x := by
  let x₀ : ↥s := ⟨x,hx⟩
  have h0 : 0 < s.card := card_pos.mpr ⟨x,hx⟩
  let g : ℕ → ↥s := fun i => if h : i < s.card then s.equivFin.symm ⟨i,h⟩ else x₀
  have hg : BelowInj s.card g := by
    intro i j hi hj he
    simp only [g, dif_pos hi, dif_pos hj, Equiv.apply_eq_iff_eq] at he
    exact congrArg Fin.val he
  let e := Equiv.swap (g 0) x₀
  exact ⟨fun i => e (g i), fun _ _ hi hj he => hg hi hj (e.injective he), by simp [e,x₀]⟩

private theorem list_two {X : Type*} (s : Finset X) (x y : X) (hx : x ∈ s) (hy : y ∈ s)
    (ne : x ≠ y) (hs : 1 < s.card) :
    ∃ f : ℕ → ↥s, BelowInj s.card f ∧ (f 0).val = x ∧ (f 1).val = y := by
  obtain ⟨g,hg,h0⟩ := list_one s x hx
  let y₀ : ↥s := ⟨y,hy⟩
  let e := Equiv.swap (g 1) y₀
  have h01 : g 0 ≠ g 1 := fun h => Nat.zero_ne_one (hg (by omega) hs h)
  have h0y : g 0 ≠ y₀ := fun h => ne (h0.symm.trans (congrArg Subtype.val h))
  exact ⟨fun i => e (g i), fun _ _ hi hj he => hg hi hj (e.injective he), by
    simpa [e,Equiv.swap_apply_of_ne_of_ne h01 h0y] using h0, by simp [e,y₀]⟩

def endCol {B : Type*} (b b' : B) : Bool → B
  | false => b | true => b'

structure Pools {A B : Type*} (S : A → B → Prop) (a : A) (b b' : B) (u v : ℕ) where
  col : ℕ → B
  row : Bool → ℕ → A
  col_inj : BelowInj v col
  row_inj : ∀ d, BelowInj u (row d)
  col_adj : ∀ n, S a (col n)
  row_adj : ∀ d n, S (row d n) (endCol b b' d)
  col_end : ∀ d : Bool, col d.toNat = endCol b b' d
  row_zero : ∀ d, row d 0 = a

theorem pools_exist {A B : Type*} [Fintype A] [Fintype B] {S : A → B → Prop}
    {a : A} {b b' : B} (hb : S a b) (hb' : S a b') (ne : b ≠ b') (hv : 1 < rowDeg S a)
    (hu : colDeg S b ≤ colDeg S b') : Nonempty (Pools S a b b' (colDeg S b) (rowDeg S a)) := by
  have mem_b : b ∈ rowSet S a := mem_filter.mpr ⟨mem_univ _,hb⟩
  have mem_b' : b' ∈ rowSet S a := mem_filter.mpr ⟨mem_univ _,hb'⟩
  obtain ⟨c,hc,hc0,hc1⟩ := list_two _ b b' mem_b mem_b' ne hv
  have r : ∀ d : Bool, ∃ g : ℕ → A, BelowInj (colDeg S b) g ∧ g 0 = a ∧
      ∀ n, S (g n) (endCol b b' d) := by
    intro d
    have ha : S a (endCol b b' d) := by cases d <;> assumption
    have le : colDeg S b ≤ colDeg S (endCol b b' d) := by cases d <;> first | rfl | exact hu
    obtain ⟨g,hg,h0⟩ := list_one (colSet S (endCol b b' d)) a (mem_filter.mpr ⟨mem_univ _,ha⟩)
    exact ⟨fun n => (g n).val, fun _ _ hi hj h => hg (hi.trans_le le) (hj.trans_le le)
      (Subtype.ext h), h0, fun n => (mem_filter.mp (g n).property).2⟩
  choose g gi g0 ga using r
  exact ⟨⟨fun n => (c n).val, g, fun _ _ hi hj h => hc hi hj (Subtype.ext h), gi,
    fun n => (mem_filter.mp (c n).property).2, ga, (by rintro (_|_); exact hc0; exact hc1), g0⟩⟩

end HTMaskLift713
