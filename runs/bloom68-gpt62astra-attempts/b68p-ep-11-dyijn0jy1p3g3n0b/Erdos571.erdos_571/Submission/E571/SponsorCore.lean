import Submission.E571.Model

/-! A two-sided degree core with an *absolute* bound on discarded left vertices. -/
noncomputable section
open scoped Classical BigOperators
namespace Erdos571.Upper.SponsorCore
variable {U V : Type*} (R : U → V → Prop)

def edges (X : Finset U) (Y : Finset V) := ∑ x ∈ X, (Y.filter (R x)).card

theorem edges_swap (X : Finset U) (Y : Finset V) :
    edges R X Y = edges (fun y x => R x y) Y X := by
  simp only [edges, Finset.card_filter]; rw [Finset.sum_comm]

private theorem loss_erase {U : Type*} [DecidableEq U] (X X' : Finset U) {x : U} (hX : X' ⊆ X) (hx : x ∈ X') :
    (X \ X'.erase x).card = (X \ X').card + 1 := by
  classical
  have h := Finset.card_sdiff_add_card_eq_card hX
  have h' := Finset.card_sdiff_add_card_eq_card ((Finset.erase_subset x X').trans hX)
  have he := Finset.card_erase_add_one hx
  omega

/-- The edge count plus `L` per deleted vertex is a peeling potential. Maximizing
it over all remaining pairs performs all necessary deletions simultaneously. -/
theorem peel [DecidableEq U] [DecidableEq V] (X : Finset U) (Y : Finset V) (L J : ℕ)
    (hdeg : ∀ x ∈ X, J + L ≤ (Y.filter (R x)).card) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y,
      (∀ x ∈ X', L ≤ (Y'.filter (R x)).card) ∧
      (∀ y ∈ Y', L ≤ (X'.filter (fun x => R x y)).card) ∧
      J * (X \ X').card ≤ L * Y.card := by
  classical
  let pot (Z : Finset U × Finset V) := edges R Z.1 Z.2 + L * ((X \ Z.1).card + (Y \ Z.2).card)
  let opts := X.powerset ×ˢ Y.powerset
  have opt {X' : Finset U} {Y' : Finset V} (hx : X' ⊆ X) (hy : Y' ⊆ Y) : (X',Y') ∈ opts :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hx, Finset.mem_powerset.mpr hy⟩
  obtain ⟨⟨X',Y'⟩,hm,hmx⟩ := Finset.exists_max_image opts pot ⟨_, opt (by rfl) (by rfl)⟩
  obtain ⟨hX,hY⟩ := Finset.mem_product.mp hm
  replace hX := Finset.mem_powerset.mp hX
  replace hY := Finset.mem_powerset.mp hY
  refine ⟨X', hX, Y', hY, ?_, ?_, ?_⟩
  · intro x hx
    have h := hmx (X'.erase x,Y') (opt ((Finset.erase_subset ..).trans hX) hY)
    have he : (Y'.filter (R x)).card + edges R (X'.erase x) Y' = edges R X' Y' := Finset.add_sum_erase _ (fun x => (Y'.filter (R x)).card) hx
    dsimp only [pot] at h
    rw [loss_erase X X' hX hx] at h
    linarith
  · intro y hy
    have h := hmx (X',Y'.erase y) (opt hX ((Finset.erase_subset ..).trans hY))
    have he : (X'.filter (fun x => R x y)).card + edges R X' (Y'.erase y) = edges R X' Y' := by
      rw [edges_swap R X' (Y'.erase y), edges_swap R X' Y']; exact Finset.add_sum_erase _ (fun y => (X'.filter (fun x => R x y)).card) hy
    dsimp only [pot] at h
    rw [loss_erase Y Y' hY hy] at h
    linarith
  · have h := hmx (X,Y) (opt (by rfl) (by rfl))
    simp only [pot,Finset.sdiff_self, Finset.card_empty, Nat.add_zero, Nat.mul_zero] at h
    have h₁ : (X \ X').card * (J+L) ≤ edges R (X \ X') Y := by
      simpa [edges] using Finset.sum_le_sum (s := X \ X') (fun x hx => hdeg x (Finset.mem_sdiff.mp hx).1)
    have h₂ : edges R (X \ X') Y + edges R X' Y = edges R X Y := Finset.sum_sdiff hX
    have h₃ : edges R X' Y' ≤ edges R X' Y := Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ hY)
    have h₄ := Nat.mul_le_mul_left L (Finset.card_le_card (Finset.sdiff_subset : Y \ Y' ⊆ Y))
    linarith

end Erdos571.Upper.SponsorCore
