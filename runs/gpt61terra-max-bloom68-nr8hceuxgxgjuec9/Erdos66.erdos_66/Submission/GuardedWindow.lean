import Submission.DigitProducts

/-!
# Protecting target representations by deleting background points

The definition marks one member of every background--background pair and the
background member of every background--gadget pair at a protected target. Even
if the gadget restores a marked point, the resulting representation count at a
protected target is exactly the gadget count. We also bound the number of
representation targets affected by an arbitrary finite prefix of set edits.
These finite/local statements do not prove Erdős Problem 66.
-/

namespace Erdos66

open AdditiveCombinatorics

/-- Background points marked for deletion to protect all targets in `U`. -/
def protectedDeletion (B G U : Set ℕ) : Set ℕ :=
  {x | ∃ n ∈ U,
    (∃ a ∈ B, ∃ b ∈ B, a + b = n ∧ x = max a b) ∨
    (∃ g ∈ G, x ∈ B ∧ g + x = n)}

/-- Restore the gadget after deleting all marked background points. -/
def guardedSet (B G U : Set ℕ) : Set ℕ :=
  (B \ protectedDeletion B G U) ∪ G

/-- Every representation at a protected target in the guarded set is
already a representation by the gadget, despite restoring gadget points. -/
theorem guardedSet_representations (B G U : Set ℕ) {n : ℕ} (hn : n ∈ U) :
    representations (guardedSet B G U) n = representations G n := by
  classical
  ext ⟨a, b⟩
  simp only [mem_representations]
  constructor
  · rintro ⟨hsum, ha, hb⟩
    have hacases : (a ∈ B ∧ a ∉ protectedDeletion B G U) ∨ a ∈ G := ha
    have hbcases : (b ∈ B ∧ b ∉ protectedDeletion B G U) ∨ b ∈ G := hb
    by_cases haG : a ∈ G
    · by_cases hbG : b ∈ G
      · exact ⟨hsum, haG, hbG⟩
      · have hbB : b ∈ B ∧ b ∉ protectedDeletion B G U := by
          rcases hbcases with h | h
          · exact h
          · exact False.elim (hbG h)
        have hmark : b ∈ protectedDeletion B G U := by
          exact ⟨n, hn, Or.inr ⟨a, haG, hbB.1, hsum⟩⟩
        exact False.elim (hbB.2 hmark)
    · have haB : a ∈ B ∧ a ∉ protectedDeletion B G U := by
        rcases hacases with h | h
        · exact h
        · exact False.elim (haG h)
      by_cases hbG : b ∈ G
      · have hmark : a ∈ protectedDeletion B G U := by
          exact ⟨n, hn, Or.inr ⟨b, hbG, haB.1, by omega⟩⟩
        exact False.elim (haB.2 hmark)
      · have hbB : b ∈ B ∧ b ∉ protectedDeletion B G U := by
          rcases hbcases with h | h
          · exact h
          · exact False.elim (hbG h)
        by_cases hab : a ≤ b
        · have hmark : b ∈ protectedDeletion B G U := by
            exact ⟨n, hn, Or.inl ⟨a, haB.1, b, hbB.1, hsum, by simp [max_eq_right hab]⟩⟩
          exact False.elim (hbB.2 hmark)
        · have hba : b ≤ a := by omega
          have hmark : a ∈ protectedDeletion B G U := by
            exact ⟨n, hn, Or.inl ⟨a, haB.1, b, hbB.1, hsum, by simp [max_eq_left hba]⟩⟩
          exact False.elim (haB.2 hmark)
  · rintro ⟨hsum, ha, hb⟩
    exact ⟨hsum, Or.inr ha, Or.inr hb⟩

/-- Ordered representation counts agree at every protected target. -/
theorem sumRep_guardedSet (B G U : Set ℕ) {n : ℕ} (hn : n ∈ U) :
    sumRep (guardedSet B G U) n = sumRep G n := by
  rw [← card_representations, guardedSet_representations B G U hn, card_representations]

/-- If a representation count changes, at least one summand changed membership
and its partner belongs to one of the two sets. -/
theorem sumRep_ne_exists_changed (A B : Set ℕ) {n : ℕ}
    (hne : sumRep A n ≠ sumRep B n) :
    ∃ x y : ℕ, x + y = n ∧ x ∈ (A \ B) ∪ (B \ A) ∧ y ∈ A ∪ B := by
  classical
  by_contra hnot
  have hpairs (a b : ℕ) (hsum : a + b = n) :
      (a ∈ A ∧ b ∈ A) ↔ (a ∈ B ∧ b ∈ B) := by
    constructor
    · rintro ⟨ha, hb⟩
      constructor
      · by_contra h
        exact hnot ⟨a, b, hsum, Or.inl ⟨ha, h⟩, Or.inl hb⟩
      · by_contra h
        exact hnot ⟨b, a, by omega, Or.inl ⟨hb, h⟩, Or.inl ha⟩
    · rintro ⟨ha, hb⟩
      constructor
      · by_contra h
        exact hnot ⟨a, b, hsum, Or.inr ⟨ha, h⟩, Or.inr hb⟩
      · by_contra h
        exact hnot ⟨b, a, by omega, Or.inr ⟨hb, h⟩, Or.inr ha⟩
  have hreps : representations A n = representations B n := by
    ext ⟨a, b⟩
    simp only [mem_representations]
    by_cases hsum : a + b = n
    · simp [hsum, hpairs a b hsum]
    · simp [hsum]
  apply hne
  rw [← card_representations, hreps, card_representations]

open scoped Classical in
/-- A change at `d` points can affect at most `d` times the union-prefix
size of the representation targets in a finite prefix. -/
theorem changed_sumRep_targets_le (A B : Set ℕ) (N : ℕ) :
    ((Finset.range N).filter (fun n ↦ sumRep A n ≠ sumRep B n)).card ≤
      ((Finset.range N).filter (fun x ↦ x ∈ (A \ B) ∪ (B \ A))).card *
      ((Finset.range N).filter (fun y ↦ y ∈ A ∪ B)).card := by
  classical
  let D := (Finset.range N).filter (fun x ↦ x ∈ (A \ B) ∪ (B \ A))
  let U := (Finset.range N).filter (fun y ↦ y ∈ A ∪ B)
  let V := (Finset.range N).filter (fun n ↦ sumRep A n ≠ sumRep B n)
  have hsub : V ⊆ (D.product U).image (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
    intro n hn
    simp only [V, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨x, y, hsum, hx, hy⟩ := sumRep_ne_exists_changed A B hn.2
    have hxN : x < N := by omega
    have hyN : y < N := by omega
    refine Finset.mem_image.mpr ⟨(x, y), ?_, hsum⟩
    simp only [Finset.product_eq_sprod, Finset.mem_product, D, U,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hxN, hx⟩, ⟨hyN, hy⟩⟩
  change V.card ≤ D.card * U.card
  calc
    V.card ≤ ((D.product U).image (fun p : ℕ × ℕ ↦ p.1 + p.2)).card :=
      Finset.card_le_card hsub
    _ ≤ (D.product U).card := Finset.card_image_le
    _ = D.card * U.card := Finset.card_product D U

end Erdos66
