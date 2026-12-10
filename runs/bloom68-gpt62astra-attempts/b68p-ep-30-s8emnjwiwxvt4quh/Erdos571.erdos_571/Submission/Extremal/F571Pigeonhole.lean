import Submission.Extremal.F571Pages
import Submission.Extremal.F571TreeCount

/-! # Pigeonhole on the ordered root images, counting labelled placements -/
namespace Family571
open BC SimpleGraph Fintype Finset
noncomputable section
open Classical

/-- There are at most `|V|^r` ordered root lists. A fiber of size `t` yields
`t` *different* injective homomorphisms but may have internal collisions between pages. -/
theorem pages_of_count {r a t : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (T : SimpleGraph (Vertex r a)) (G : SimpleGraph V)
    (h : Fintype.card V ^ r * t ≤ G.labelledCopyCount T) : Nonempty (Pages T t G) := by
  let root (f : Copy T G) (k : Fin r) := f (.inl k)
  have hh : Fintype.card (Fin r → V) * t ≤ Fintype.card (Copy T G) := by
    rw [← labelledCount_eq_card T G]; simpa using h
  obtain ⟨z,hz⟩ := Fintype.exists_le_card_fiber_of_mul_le_card root hh
  let B := univ.filter fun f : Copy T G ↦ root f = z
  obtain ⟨e⟩ : Nonempty (Fin t ↪ ↥B) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact hz)
  refine ⟨⟨z,fun i ↦ (e i).val,Subtype.val_injective.comp e.injective,?_⟩⟩
  exact fun i k ↦ congrFun (mem_filter.mp (e i).prop).2 k

end
end Family571
