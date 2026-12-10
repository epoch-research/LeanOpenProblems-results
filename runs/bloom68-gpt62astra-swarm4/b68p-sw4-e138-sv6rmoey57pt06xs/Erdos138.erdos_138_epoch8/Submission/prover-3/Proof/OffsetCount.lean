import FormalConjecturesUtil

/-! # Counting a cylinder that restricts a prescribed number of independent columns -/

namespace Erdos138.OrdinaryGain

open Finset

theorem count_restricted {X Y : Type*} [Fintype X] [Fintype Y] {D : ℕ}
    (B : Finset (X → Y)) (A : Finset X) (R : X → Finset Y)
    (hb : ∀ s ∈ B, ∀ x ∈ A, s x ∈ R x) (hR : ∀ x ∈ A, (R x).card ≤ D) :
    B.card ≤ D ^ A.card * Fintype.card Y ^ (Fintype.card X - A.card) := by
  classical
  let T (x : X) : Finset Y := if x∈A then R x else univ
  have hT : B ⊆ Fintype.piFinset T := by
    intro s hs; apply Fintype.mem_piFinset.mpr; intro x
    by_cases hx : x ∈ A
    · simpa only [T,if_pos hx] using hb s hs x hx
    · simp [T,hx]
  calc
    B.card ≤ (Fintype.piFinset T).card := card_le_card hT
    _ = ∏ x, (T x).card := Fintype.card_piFinset _
    _ ≤ ∏ x, (if x ∈ A then D else Fintype.card Y) := by
      apply prod_le_prod'; intro x _; by_cases hx : x∈A
      · simpa only [T,if_pos hx] using hR x hx
      · simp [T,hx]
    _ = _ := by
      rw [Finset.prod_ite]
      have hc : univ.filter (fun x ↦ x ∉ A) = Aᶜ := by ext; simp
      simp [hc, Finset.card_compl]

end Erdos138.OrdinaryGain
