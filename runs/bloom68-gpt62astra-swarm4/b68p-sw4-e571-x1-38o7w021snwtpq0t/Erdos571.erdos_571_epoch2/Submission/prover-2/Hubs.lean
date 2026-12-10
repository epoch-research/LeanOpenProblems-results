import Submission.HeavyDefs
namespace Erdos571.Lift
open SimpleGraph Finset Fintype
structure Hub {V : Type} (G : SimpleGraph V) (P : Finset V) (W : Type) where
  z : V
  b : W ↪ V
  spoke : ∀ w, G.Adj z (b w)
  mem : ∀ w, b w ∈ P
noncomputable def Hub.support {V W : Type} [Fintype W] {G : SimpleGraph V} {P : Finset V}
    (a : Hub G P W) : Finset V := by classical exact insert a.z (univ.image a.b)
theorem Hub.support_card_le {V W : Type} [Fintype W] {G : SimpleGraph V}
    {P : Finset V} (a : Hub G P W) : a.support.card ≤ Fintype.card W + 1 := by
  classical exact (card_insert_le ..).trans (by simpa using Nat.add_le_add_right (card_image_le (s := univ) (f := (a.b : W → V))) 1)
theorem Fan.support_card_le {V M D : Type} [Fintype M] [Fintype D] {G : SimpleGraph V}
    {Y : Finset V} {i : ℕ} (f : Fan G Y i M D) : f.support.card ≤ card M + card M*(card D*(i+1))+1 := by
  classical
  unfold support
  apply (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add ?_ ?_)) 1)
  · simpa using card_image_le (s := univ) (f := (f.b : M → V))
  · simp only [← card_univ (α := M), ← card_univ (α := D)]
    apply card_biUnion_le_card_mul
    intro w _; apply card_biUnion_le_card_mul
    intro e _; simpa [Row.verts] using card_image_le (s := univ) (f := f.p w e)
end Erdos571.Lift
