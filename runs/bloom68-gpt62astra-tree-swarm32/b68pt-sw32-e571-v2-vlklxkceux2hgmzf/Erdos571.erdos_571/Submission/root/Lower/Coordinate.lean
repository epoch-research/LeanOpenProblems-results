import Mathlib

namespace Erdos571.Lower

noncomputable section
open scoped Classical

/-- More than `d^b` distinct tuples cannot have at most `d` possibilities in every coordinate. -/
theorem exists_rich_coordinate {I K : Type*} [Fintype I] {b d : ℕ} (f : I → Fin b → K)
    (hf : Function.Injective f) (h : d ^ b < Fintype.card I) :
    ∃ k : Fin b, d < (Finset.univ.image (fun i => f i k)).card := by
  by_contra! he
  let S := fun k : Fin b => Finset.univ.image (fun i => f i k)
  let g : (i : I) → (k : Fin b) → S k :=
    fun i k => ⟨f i k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hg : Function.Injective g := fun i j eq => hf <| funext fun k =>
    congrArg Subtype.val (congrFun eq k)
  have le1 := Fintype.card_le_of_injective g hg
  rw [Fintype.card_pi] at le1
  simp only [Fintype.card_coe] at le1
  have le2 : ∏ k, (S k).card ≤ ∏ _ : Fin b, d := Finset.prod_le_prod' (fun k _ => he k)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at le2
  exact (Nat.not_lt_of_ge (le1.trans le2)) h

end
end Erdos571.Lower
