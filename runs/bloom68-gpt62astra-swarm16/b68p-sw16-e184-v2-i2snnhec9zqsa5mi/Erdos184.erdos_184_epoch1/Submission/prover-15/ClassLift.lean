import Submission.RouteAPI

/-! # Lifting bounded distances in a graph on classes -/

open SimpleGraph

namespace Erdos184.ReachIn

/-- Suppose that any two allowed vertices in the same class can be linked by a walk of length at
most `h`, and that every edge of `Q` is realized by a bridge between allowed vertices. Any two
allowed vertices whose classes lie in the same connected component of `Q` have a short walk. -/
lemma lift_classes {V I : Type*} [Fintype I] (H : SimpleGraph V) (Q : SimpleGraph I)
    (label : V → I) (ok : V → Prop) {h : ℕ}
    (hlocal : ∀ a b, ok a → ok b → label a = label b → ReachIn H h a b)
    (hcross : ∀ i j, Q.Adj i j → ∃ a b, ok a ∧ ok b ∧ label a = i ∧ label b = j ∧ H.Adj a b)
    {u v : V} (hu : ok u) (hv : ok v) (hr : Q.Reachable (label u) (label v)) :
    ReachIn H ((h + 1) * Fintype.card I) u v := by
  have go {i j : I} (p : Q.Walk i j) : ∀ a b, ok a → ok b → label a = i → label b = j →
      ReachIn H ((h + 1) * (p.length + 1)) a b := by
    induction p with
    | nil =>
      intro a b ha hb heq₁ heq₂
      exact (hlocal _ _ ha hb (heq₁.trans heq₂.symm)).mono (by simp)
    | @cons i j k e p ih =>
      intro a b ha hb heq₁ heq₂
      obtain ⟨x,y,hx,hy,ex,ey,hxy⟩ := hcross i j e
      have l := hlocal a x ha hx (heq₁.trans ex.symm)
      have r := ih y b hy hb ey heq₂
      exact ((l.add (of_adj hxy)).add r).mono (by simp only [Walk.length_cons, Nat.mul_add, Nat.mul_one]; omega)
  obtain ⟨p,hp⟩ := hr.exists_isPath
  exact (go p u v hu hv rfl rfl).mono (Nat.mul_le_mul_left _ hp.length_lt)

end Erdos184.ReachIn