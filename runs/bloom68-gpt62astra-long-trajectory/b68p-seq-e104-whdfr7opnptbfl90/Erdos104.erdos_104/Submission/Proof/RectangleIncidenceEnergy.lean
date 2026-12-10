import Submission.Proof.RectangleIncidenceKST
import Submission.Proof.RectangleIncidenceCaps
import Mathlib.Algebra.Order.Chebyshev

/-! # From common-output incidences to successful scalar triples -/
namespace Audit104.RectangleIncidence
noncomputable section
open Finset
open scoped Classical

/-- Number of distinct ordered successful triples on the three scalar sets. -/
def tripleCount (S : ℝ → ℝ → ℝ → Prop) (X Y Z : Finset ℝ) :=
  ∑ z ∈ Z, ((X ×ˢ Y).filter fun p ↦ S p.1 p.2 z).card

theorem Capped.energy {S : ℝ → ℝ → ℝ → Prop} {F : ℕ} (c : Capped S F) (X Y Z : Finset ℝ) :
    tripleCount S X Y Z ^ 2 ≤ Z.card * ((incidences (X ×ˢ X) (Y ×ˢ Y) (Edge S)).card * F) := by
  classical
  let D z := (X ×ˢ Y).filter fun p ↦ S p.1 p.2 z
  let I := incidences (X ×ˢ X) (Y ×ˢ Y) (Edge S)
  let ok (z : ℝ) (e : Pair × Pair) := S e.1.1 e.2.1 z ∧ S e.1.2 e.2.2 z
  let T := (Z ×ˢ I).filter fun t ↦ ok t.1 t.2
  have sumle : (∑ z ∈ Z, (D z).card^2) ≤ T.card := by
    rw [card_eq_sum_card_fiberwise (s := T) (t := Z) (f := Prod.fst) (fun t ht ↦ (mem_product.mp (mem_filter.mp ht).1).1)]
    apply sum_le_sum; intro z hz
    rw [sq,← card_product]
    let flip (t : Pair × Pair) := (z,((t.1.1,t.2.1),(t.1.2,t.2.2)))
    apply card_le_card_of_injOn flip
    · intro t ht; obtain ⟨a,b⟩ := mem_product.mp ht
      obtain ⟨a,ha⟩ := mem_filter.mp a; obtain ⟨b,hb⟩ := mem_filter.mp b
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hz,mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨(mem_product.mp a).1,(mem_product.mp b).1⟩,mem_product.mpr ⟨(mem_product.mp a).2,(mem_product.mp b).2⟩⟩,z,ha,hb⟩⟩,ha,hb⟩,rfl⟩
    · rintro ⟨⟨_,_⟩,⟨_,_⟩⟩ _ ⟨⟨_,_⟩,⟨_,_⟩⟩ _ e; simpa [flip,Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using e
  have hT : T.card ≤ I.card*F := by
    apply bucket_bound Prod.snd (fun t h ↦ (mem_product.mp (mem_filter.mp h).1).2); intro e _
    apply sample_bound Prod.fst _ _ (c.out e.1.1 e.2.1)
    · intro t h; obtain ⟨h,eq⟩ := mem_filter.mp h; exact eq ▸ (mem_filter.mp h).2.1
    · intro u hu v hv e; exact Prod.ext e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  exact sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ (sumle.trans hT))

end
end Audit104.RectangleIncidence
