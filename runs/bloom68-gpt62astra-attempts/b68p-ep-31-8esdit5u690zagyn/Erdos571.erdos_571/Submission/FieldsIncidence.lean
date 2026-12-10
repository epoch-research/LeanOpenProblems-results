import Submission.FieldsHost

/-! Convert the incidences of a finite block family into the coordinate-field dimension bound.
In particular no compatibility of the original and host bipartitions is assumed. -/
namespace Erdos571.Work.Fields.Blocks
open Set

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {e d a m T s : ℕ} {P : Pattern} {σ : Fin d ⊕ Fin a ≃ Fin e} {c : Label e d a m → K}

/-- Only the `e` coordinates at each vertex are needed as coordinate generators. -/
theorem incidence_cost (b : Blocks P (Fin T) σ c) (z : Fin s → K)
    (hz : ∀ l, ∃ w j, z l = (b.vert w).2 j)
    (hm : T * Fintype.card P.E ≤ m) (hind : AlgebraicIndependent k (Sum.elim c z)) :
    a * (T * Fintype.card P.E) + s ≤ (Fintype.card P.R + T * Fintype.card P.A) * e := by
  classical
  let W := P.V T
  let G := Fintype.equivFin (W × Fin e)
  let Q := Fintype.equivFin (Fin T × P.E)
  let g (i : Fin (Fintype.card (W × Fin e))) := (b.vert (G.symm i).1).2 (G.symm i).2
  let S := IntermediateField.adjoin k (range g)
  have coord (w : W) (j : Fin e) : (b.vert w).2 j ∈ S :=
    IntermediateField.subset_adjoin k _ ⟨G (w,j), by simp [g]⟩
  choose x hx using fun r : Fin T × P.E => b.adj r.1 r.2
  have hcoords (r : Fin T × P.E) (j : Fin e) :
      (left (x r)).2 j ∈ S ∧ (right σ c (x r)).2 j ∈ S := by
    rcases Sym2.eq_iff.mp (hx r) with ⟨hl,hr⟩ | ⟨hr,hl⟩ <;>
      rw [← hl, ← hr] <;> exact ⟨coord _ _, coord _ _⟩
  have hd : Function.Injective x := fun i j hij => b.symEdge_injective
    ((hx i).trans ((congrArg (edge σ c) hij).trans (hx j).symm))
  have hxS (r : Fin T × P.E) (j : Input e d) : x r j ∈ S := by
    cases j with
    | inl j => exact (hcoords r j).1
    | inr j => simpa only [right_tail] using (hcoords r (σ (.inl j))).2
  have hyS (r : Fin T × P.E) (i : Fin a) : Dimension.Ev c i (x r) ∈ S := by
    simpa only [right_output] using (hcoords r (σ (.inr i))).2
  have H := Dimension.incidence_bound c g z (x ∘ Q.symm) (fun l i => Dimension.Ev c i (x (Q.symm l)))
    (by simpa using hm) (hd.comp Q.symm.injective) (fun r j => hxS (Q.symm r) j)
    (fun r i => hyS (Q.symm r) i) (fun _ _ => rfl) (fun l => by obtain ⟨w,j,h⟩ := hz l; exact h ▸ coord w j) hind
  simpa only [W, Pattern.V, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] using H

end Erdos571.Work.Fields.Blocks
