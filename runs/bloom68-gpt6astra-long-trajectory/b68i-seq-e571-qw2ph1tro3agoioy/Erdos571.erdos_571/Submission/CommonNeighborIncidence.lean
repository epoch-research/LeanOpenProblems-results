import FormalConjecturesUtil

/-!
# Finite pruning of role-typed incidence lists

The lists `Z i` are sets of physical vertices and may overlap, including across
roles. Only the deletion/charging argument counts `(i,z)` as separate objects.
No graph embedding or counting hypothesis occurs in this file.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open Finset

variable {I V : Type*} [Fintype I]

/-- Nonempty surviving lists, with degree at least `h` in both typed directions. -/
def DenseLists (R : V → V → Prop) (h : ℕ) (Y : Finset V) (Z : I → Finset V) : Prop :=
  Y.Nonempty ∧
    (∀ y ∈ Y, ∀ i, h ≤ ((Z i).filter (R y)).card) ∧
    (∀ i, ∀ z ∈ Z i, h ≤ (Y.filter (fun y => R y z)).card)

/-- A dense typed core inside the original physical lists. -/
def HasDenseCore (R : V → V → Prop) (h : ℕ) (Y : Finset V) (Z : I → Finset V) : Prop :=
  ∃ Y' Z', Y' ⊆ Y ∧ (∀ i, Z' i ⊆ Z i) ∧ DenseLists R h Y' Z'

omit [Fintype I] in
lemma HasDenseCore.mono {R : V → V → Prop} {h : ℕ}
    {Y Y' : Finset V} {Z Z' : I → Finset V}
    (hc : HasDenseCore R h Y' Z') (hy : Y' ⊆ Y) (hz : ∀ i, Z' i ⊆ Z i) :
    HasDenseCore R h Y Z := by
  obtain ⟨U, W, hu, hw, hd⟩ := hc
  exact ⟨U, W, hu.trans hy, fun i => (hw i).trans (hz i), hd⟩

/-- The sum of the sizes of the typed lists. This is not the size of their union. -/
def typedSize (Z : I → Finset V) : ℕ := ∑ i, (Z i).card

lemma typedSize_update_erase [DecidableEq V] (Z : I → Finset V) (i : I) (z : V)
    (hz : z ∈ Z i) : typedSize (Function.update Z i ((Z i).erase z)) + 1 = typedSize Z := by
  unfold typedSize
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, (Function.update Z i ((Z i).erase z) j).card) =
      ∑ j ∈ Finset.univ.erase i, (Z j).card := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, Function.update_self]
  have := Finset.card_erase_add_one hz
  omega

lemma filter_card_le_erase_add [DecidableEq V] (S : Finset V) (P : V → Prop) (z : V) :
    (S.filter P).card ≤ ((S.erase z).filter P).card + if P z then 1 else 0 := by
  by_cases hz : z ∈ S
  · have he : (S.erase z).filter P = (S.filter P).erase z := by ext; simp; tauto
    rw [he]
    by_cases hp : P z
    · rw [if_pos hp]
      exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hz, hp⟩)).ge
    · simp [hp]
  · simp [Finset.erase_eq_of_notMem hz]

/-- A deletion certificate. Every deleted `y` has a recorded offending role.
Its incident edges in that role are charged either to itself (at most `h-1`)
or to an earlier deleted typed vertex (at most `h-1` per typed vertex).
The proof constructs the certificate by finite descent, rather than assuming
that a pruning procedure terminates or that a dense core exists. -/
theorem dense_core_or_charge [Nonempty I] (R : V → V → Prop) (h : ℕ) (hh : 0 < h)
    (Y : Finset V) (Z : I → Finset V) :
    HasDenseCore R h Y Z ∨
      ∃ tag : V → I, (∑ y ∈ Y, ((Z (tag y)).filter (R y)).card) ≤
        (h - 1) * (Y.card + typedSize Z) := by
  classical
  suffices ∀ n : ℕ, ∀ (Y : Finset V) (Z : I → Finset V), Y.card + typedSize Z = n →
      HasDenseCore R h Y Z ∨
        ∃ tag : V → I, (∑ y ∈ Y, ((Z (tag y)).filter (R y)).card) ≤
          (h - 1) * (Y.card + typedSize Z) from this _ Y Z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y Z hn
    by_cases hy : Y.Nonempty
    · by_cases hlowY : ∃ y ∈ Y, ∃ i, ((Z i).filter (R y)).card < h
      · obtain ⟨y, hyY, i, hi⟩ := hlowY
        have hc : (Y.erase y).card + 1 = Y.card := Finset.card_erase_add_one hyY
        have hlt : (Y.erase y).card + typedSize Z < n := by omega
        rcases ih _ hlt (Y.erase y) Z rfl with hd | ⟨tag, htag⟩
        · exact Or.inl (hd.mono (Finset.erase_subset _ _) (fun _ => Finset.Subset.refl _))
        · right
          refine ⟨Function.update tag y i, ?_⟩
          rw [← Finset.sum_erase_add _ _ hyY]
          have he : (∑ x ∈ Y.erase y,
              ((Z (Function.update tag y i x)).filter (R x)).card) =
              ∑ x ∈ Y.erase y, ((Z (tag x)).filter (R x)).card := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
          rw [he, Function.update_self]
          have hi' : ((Z i).filter (R y)).card ≤ h - 1 := by omega
          calc
            _ ≤ (h - 1) * ((Y.erase y).card + typedSize Z) + (h - 1) :=
              Nat.add_le_add htag hi'
            _ = (h - 1) * (Y.card + typedSize Z) := by rw [← hc]; ring
      · by_cases hlowZ : ∃ i, ∃ z ∈ Z i, (Y.filter (fun y => R y z)).card < h
        · obtain ⟨i, z, hz, hlow⟩ := hlowZ
          let Z' := Function.update Z i ((Z i).erase z)
          have hsize : typedSize Z' + 1 = typedSize Z := typedSize_update_erase Z i z hz
          have hzsub : ∀ j, Z' j ⊆ Z j := by
            intro j
            by_cases hj : j = i
            · subst j; simpa [Z'] using (Finset.erase_subset z (Z i))
            · simp [Z', Function.update_of_ne hj]
          have hlt : Y.card + typedSize Z' < n := by omega
          rcases ih _ hlt Y Z' rfl with hd | ⟨tag, htag⟩
          · exact Or.inl (hd.mono (Finset.Subset.refl _) hzsub)
          · right
            refine ⟨tag, ?_⟩
            have hpoint (y : V) : ((Z (tag y)).filter (R y)).card ≤
                ((Z' (tag y)).filter (R y)).card + if R y z then 1 else 0 := by
              by_cases hi : tag y = i
              · simpa [Z', hi] using filter_card_le_erase_add (Z i) (R y) z
              · simp [Z', Function.update_of_ne hi]
            calc
              _ ≤ ∑ y ∈ Y, (((Z' (tag y)).filter (R y)).card + if R y z then 1 else 0) :=
                Finset.sum_le_sum (fun y _ => hpoint y)
              _ = (∑ y ∈ Y, ((Z' (tag y)).filter (R y)).card) +
                  (Y.filter (fun y => R y z)).card := by
                rw [Finset.sum_add_distrib, Finset.card_filter]
              _ ≤ (h - 1) * (Y.card + typedSize Z') + (h - 1) :=
                Nat.add_le_add htag (by omega)
              _ = (h - 1) * (Y.card + typedSize Z) := by rw [← hsize]; ring
        · left
          refine ⟨Y, Z, Finset.Subset.refl _, fun _ => Finset.Subset.refl _, hy, ?_, ?_⟩
          · intro y hy i
            exact Nat.le_of_not_gt (fun hl => hlowY ⟨y, hy, i, hl⟩)
          · intro i z hz
            exact Nat.le_of_not_gt (fun hl => hlowZ ⟨i, z, hz, hl⟩)
    · right
      refine ⟨fun _ => Classical.choice (inferInstance : Nonempty I), ?_⟩
      have he : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hy
      simp [he]

/-- The exact finite incidence-pruning alternative. The coefficient is `L-h`,
not `L-2h` or a weakened asymptotic constant. -/
theorem incidence_pruning [Nonempty I] (R : V → V → Prop) {h L : ℕ}
    (hh : 0 < h) (hL : h < L) (Y : Finset V) (Z : I → Finset V)
    (hdeg : ∀ y ∈ Y, ∀ i, L - 1 ≤ ((Z i).filter (R y)).card) :
    HasDenseCore R h Y Z ∨ (L - h) * Y.card ≤ (h - 1) * typedSize Z := by
  rcases dense_core_or_charge R h hh Y Z with hd | ⟨tag, htag⟩
  · exact Or.inl hd
  · right
    have hlo : (L - 1) * Y.card ≤ ∑ y ∈ Y, ((Z (tag y)).filter (R y)).card := by
      calc
        _ = ∑ _y ∈ Y, (L - 1) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun y hy => hdeg y hy (tag y))
    have he : L - 1 = (L - h) + (h - 1) := by omega
    rw [he, Nat.add_mul] at hlo
    rw [Nat.mul_add] at htag
    omega

/-- Freeness applications need only rule out the dense-core alternative. -/
theorem charge_bound_of_no_core [Nonempty I] (R : V → V → Prop) {h L : ℕ}
    (hh : 0 < h) (hL : h < L) (Y : Finset V) (Z : I → Finset V)
    (hdeg : ∀ y ∈ Y, ∀ i, L - 1 ≤ ((Z i).filter (R y)).card)
    (hno : ¬ HasDenseCore R h Y Z) :
    (L - h) * Y.card ≤ (h - 1) * ∑ i, (Z i).card :=
  (incidence_pruning R hh hL Y Z hdeg).resolve_left hno

end Erdos571.CommonNeighbor
