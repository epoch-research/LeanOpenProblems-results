import Submission.HeavyQuotientClasses713

/-! Split each book into two sides. On the root-clone side the path is
`root—private—clone—helper`; on the other side it is reversed. -/
namespace HeavyTag713.QuotientLift
open SimpleGraph Route713 NonFano Finset
open scoped Classical

abbrev Position (n : ℕ) := Seed ⊕ Site × Fin n

/-- An assignment of distinct actual labels in all the prescribed pools. -/
structure Packed {V : Type*} (G : SimpleGraph V) (R : SimpleGraph Site) (n : ℕ) where
  label : Position n ↪ V
  initial : ∀ a b, R.Adj (seedHome a) (seedHome b) → G.Adj (label (.inl a)) (label (.inl b))
  oppositeClone : ∀ (d : SideId) (i : Fin n),
    G.Adj (label (.inl (.inl d.swap))) (label (.inr (.inl d,i)))
  endpointPrivate : ∀ (d : SideId) (i : Fin n),
    G.Adj (label (.inl (.inl d))) (label (.inr (.inr d,i)))
  clonePrivate : ∀ (d : SideId) (i : Fin n),
    G.Adj (label (.inr (.inl d,i))) (label (.inr (.inr d,i)))

private def upos {n : ℕ} (m : Mark) : Fin n ⊕ Fin n → Site × Fin n
  | .inl j => (.inr (.inl m),j)
  | .inr j => (.inl (.inr m),j)
private def vpos {n : ℕ} (m : Mark) : Fin n ⊕ Fin n → Site × Fin n
  | .inl j => (.inl (.inl m),j)
  | .inr j => (.inr (.inr m),j)
private theorem u_eq {n : ℕ} {m r : Mark} {a b : Fin n ⊕ Fin n} :
    upos m a = upos r b ↔ m=r ∧ a=b := by cases a <;> cases b <;> simp [upos]
private theorem v_eq {n : ℕ} {m r : Mark} {a b : Fin n ⊕ Fin n} :
    vpos m a = vpos r b ↔ m=r ∧ a=b := by cases a <;> cases b <;> simp [vpos]
private theorem u_ne_v {n : ℕ} (m r : Mark) (a b : Fin n ⊕ Fin n) :
    upos m a ≠ vpos r b := by cases a <;> cases b <;> simp [upos,vpos]
private theorem v_ne_u {n : ℕ} (m r : Mark) (a b : Fin n ⊕ Fin n) :
    vpos m a ≠ upos r b := (u_ne_v r m b a).symm

private def position {k n : ℕ} (e : Fin k ↪ Fin n ⊕ Fin n) : Lab k → Position n
  | .port p => .inl (.inr p)
  | .tag m .root => .inl (.inl (.inl m))
  | .tag m .helper => .inl (.inl (.inr m))
  | .tag m (.u i) => .inr (upos m (e i))
  | .tag m (.v i) => .inr (vpos m (e i))

private theorem position_injective {k n : ℕ} (e : Fin k ↪ Fin n ⊕ Fin n) :
    Function.Injective (position e) := by
  intro a b
  cases a <;> cases b <;> (repeat any_goals cases ‹Phase k›) <;>
    simp [position,u_eq,v_eq,u_ne_v,v_ne_u]

/-- The first (root-clone) group has `floor(k/2)` page labels; the other group
uses `ceil(k/2)`. Both inject into the advertised common bound. -/
private def splitPage (k : ℕ) : Fin k ↪ Fin ((k+1)/2) ⊕ Fin ((k+1)/2) :=
  let e : Fin k ↪ Fin (k/2 + (k-k/2)) := Fin.castLEEmb (by omega)
  (e.trans finSumFinEquiv.symm.toEmbedding).trans
    ((Fin.castLEEmb (by omega)).sumMap (Fin.castLEEmb (by omega)))

theorem contained_of_packed {V C : Type*} {G : SimpleGraph V} {Q : SimpleGraph C}
    (L : Layout Q) (k : ℕ) (p : Packed G (Q.comap L.slot) ((k+1)/2)) : graph k ⊑ G := by
  let e := splitPage k
  let F := p.label ∘ position e
  have hi : Function.Injective F := p.label.injective.comp (position_injective e)
  have forward {a b : Lab k} (h : Forward k a b) : G.Adj (F a) (F b) := by
    cases h with
    | flag f => exact p.initial _ _ (L.flag f)
    | tc q b => exact p.initial _ _ (L.witness q b)
    | tp q b => exact p.initial _ _ (L.witness q b)
    | spine m => exact p.initial _ _ (L.spine m)
    | xu m i =>
      cases he : e i with
      | inl j => simpa only [F,Function.comp_apply,position,he,upos] using p.endpointPrivate (.inl m) j
      | inr j => simpa only [F,Function.comp_apply,position,he,upos,Sum.swap,Sum.elim_inr] using p.oppositeClone (.inr m) j
    | uv m i =>
      cases he : e i with
      | inl j => simpa only [F,Function.comp_apply,position,he,upos,vpos] using (p.clonePrivate (.inl m) j).symm
      | inr j => simpa only [F,Function.comp_apply,position,he,upos,vpos] using p.clonePrivate (.inr m) j
    | vy m i =>
      cases he : e i with
      | inl j => simpa only [F,Function.comp_apply,position,he,vpos,Sum.swap,Sum.elim_inl] using (p.oppositeClone (.inl m) j).symm
      | inr j => simpa only [F,Function.comp_apply,position,he,vpos] using (p.endpointPrivate (.inr m) j).symm
  exact ⟨{ toHom := ⟨F,fun h => h.elim forward (fun w => (forward w).symm)⟩, injective' := hi }⟩

end HeavyTag713.QuotientLift
