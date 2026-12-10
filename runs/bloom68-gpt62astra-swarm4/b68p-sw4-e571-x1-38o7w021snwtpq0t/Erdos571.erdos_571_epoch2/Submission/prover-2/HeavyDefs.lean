import Submission.UpperInterface
namespace Erdos571.Lift
open SimpleGraph Finset Fintype
namespace Row
noncomputable def after {V : Type} {j : ℕ} (p : Row V j) : Finset V := by
  classical exact univ.image (fun t : Fin j => p t.succ)
end Row
structure Fan {V : Type} (G : SimpleGraph V) (Y : Finset V) (i : ℕ) (M D : Type) where
  z : V
  b : M ↪ V
  spoke : ∀ w, G.Adj z (b w)
  p : M → D → Row V i
  walk : ∀ w e, Row.isPath G (p w e)
  left : ∀ w e, (p w e).first = b w
  tip : ∀ w e, (p w e).last ∈ Y
  zero : i = 0 → ∀ w, b w ∈ Y
  az : ∀ w e, z ∉ (p w e).verts
  ab : ∀ w e w', b w' ∉ (p w e).after
  aa : ∀ w e w' e', (w,e) ≠ (w',e') → Disjoint (p w e).after (p w' e').after
noncomputable def Fan.support {V M D : Type} [Fintype M] [Fintype D] {G : SimpleGraph V}
    {Y : Finset V} {i : ℕ} (f : Fan G Y i M D) : Finset V := by
  classical exact insert f.z ((univ.image f.b) ∪ (univ.biUnion (fun w => univ.biUnion (fun e => (f.p w e).verts))))
noncomputable def candidates {V : Type} [Fintype V] (G : SimpleGraph V)
    (Y F : Finset V) (i : ℕ) (v : V) : Finset (Row V i) := by
  classical exact (Row.paths G i).filter (fun p => p.first = v ∧ p.last ∈ Y ∧ Disjoint p.verts F)
def Supply {V : Type} [Fintype V] (G : SimpleGraph V) (Y F : Finset V)
    (i δ B : ℕ) (z v : V) : Prop := by
  classical exact G.Adj z v ∧ v ∉ F ∧ (i=0 → v ∈ Y) ∧
    (0 < i → B*δ^(i-1) < (candidates G Y (insert z F) i v).card)

end Erdos571.Lift
