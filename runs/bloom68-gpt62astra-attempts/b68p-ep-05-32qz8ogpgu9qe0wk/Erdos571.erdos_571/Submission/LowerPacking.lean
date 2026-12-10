import Submission.LowerGraph

/-! Finite indexing lemmas for a packing. -/

namespace Ex571.Lower
open Finset Function
open scoped Classical
noncomputable section

/-- Pad the image of the possibly repeating selector to `s` distinct indices. -/
lemma pad_selector {s t : ℕ} (q : Fin s → Fin t) (hst : s ≤ t) :
    ∃ (p : Fin s ↪ Fin t) (μ : Fin s → Fin s), ∀ j, p (μ j) = q j := by
  let A := univ.image q
  have hA : A.card ≤ s := card_image_le.trans (by simp)
  obtain ⟨B, hAB, _, hB⟩ := exists_subsuperset_card_eq (subset_univ A) hA (by simpa using hst)
  let e := equivFinOfCardEq hB
  have hm (j : Fin s) : q j ∈ B := hAB (mem_image_of_mem q (mem_univ j))
  refine ⟨e.symm.toEmbedding.trans (Embedding.subtype _), fun j ↦ e ⟨q j, hm j⟩, fun j ↦ ?_⟩
  change (e.symm (e ⟨_, _⟩)).val = q j
  rw [Equiv.symm_apply_apply]

/-- The tag costs a factor of two; every scalar coordinate has at most `D` possible values. -/
lemma packing_size {b t D : ℕ} {K : Type} (f : Fin t ↪ Host b K)
    (hd : ∀ k, (univ.image (fun i ↦ (f i).2 k)).card ≤ D) : t ≤ 2 * D ^ b := by
  let S (k : Fin b) := univ.image (fun i ↦ (f i).2 k)
  let enc (i : Fin t) : Bool × ((k : Fin b) → S k) :=
    ((f i).1, fun k ↦ ⟨(f i).2 k, mem_image_of_mem _ (mem_univ i)⟩)
  have hi : Injective enc := by
    intro i j h
    apply f.injective
    refine Prod.ext (Prod.mk.inj h).1 (funext fun k ↦ ?_)
    exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) k)
  have hc := Fintype.card_le_of_injective enc hi
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_coe] at hc
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  calc
    (∏ k, (S k).card) ≤ ∏ _ : Fin b, D := prod_le_prod' fun k _ ↦ hd k
    _ = D ^ b := by simp

end
end Ex571.Lower
