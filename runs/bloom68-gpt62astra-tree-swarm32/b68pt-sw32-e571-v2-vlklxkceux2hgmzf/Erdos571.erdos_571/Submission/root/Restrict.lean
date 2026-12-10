import Submission.AnchoredRoutes

/-! Restricting anchored subdivisions to a bipartite subtemplate. -/
namespace Erdos571.AnchoredRoutes

open Function
variable {X V V' E E' : Type*} {G : SimpleGraph X} {k : ℕ}

/-- Restriction through incidence- and color-preserving injections. -/
def pullback {src' dst' : E' → V'} {col' : V' → Bool}
    (A : AnchoredRoutes G src' dst' col' k)
    (src dst : E → V) (col : V → Bool) (fv : V ↪ V') (fe : E ↪ E')
    (hs : ∀ e, src' (fe e) = fv (src e)) (ht : ∀ e, dst' (fe e) = fv (dst e))
    (hc : ∀ v, col' (fv v) = col v) : AnchoredRoutes G src dst col k where
  anchor := A.anchor
  branch v := A.branch (fv v)
  route e := A.route (fe e)
  start e := (A.start _).trans (congrArg A.branch (hs e))
  finish e := (A.finish _).trans (congrArg A.branch (ht e))
  walk e i := A.walk (fe e) i
  attach v := hc v ▸ A.attach (fv v)
  inj := by
    let m := Sum.map (@id Bool) (Sum.map fv (Prod.map fe (@id (Fin (k-1)))))
    have hm : Injective m := injective_id.sumMap (fv.injective.sumMap (fe.injective.prodMap injective_id))
    convert! A.inj.comp hm using 1
    ext (b|v|⟨e,i⟩) <;> rfl

/-- Restrict a balanced complete bipartite template to any consistently oriented
bipartite simple edge-indexed template. No order on the target vertices is needed. -/
def restrict {h : ℕ} (A : AnchoredRoutes G (fun e : Fin h × Fin h ↦ Sum.inl e.1)
      (fun e ↦ Sum.inr e.2) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) k)
    (src dst : E → V) (col : V → Bool) (f : V ↪ Fin h)
    (hedge : Injective fun e ↦ (src e, dst e))
    (hs : ∀ e, col (src e) = false) (ht : ∀ e, col (dst e) = true) : AnchoredRoutes G src dst col k := by
  let fv : V ↪ (Fin h ⊕ Fin h) := ⟨fun v ↦ if col v then Sum.inr (f v) else Sum.inl (f v), by
    intro v w eq
    have hh := congrArg (Sum.elim id id : Fin h ⊕ Fin h → Fin h) eq
    apply f.injective
    cases hc : col v <;> cases hd : col w <;> simpa [hc,hd] using hh⟩
  let fe : E ↪ (Fin h × Fin h) := ⟨fun e ↦ (f (src e), f (dst e)),(f.injective.prodMap f.injective).comp hedge⟩
  apply pullback A src dst col fv fe
  · intro e; change _ = if col (src e) then _ else _; simp [hs,fe]
  · intro e; change _ = if col (dst e) then _ else _; simp [ht,fe]
  · intro v; change Sum.elim _ _ (if col v then _ else _) = _; cases col v <;> rfl

theorem restrict_nonempty {h : ℕ} (src dst : E → V) (col : V → Bool) (f : V ↪ Fin h)
    (hedge : Injective fun e ↦ (src e,dst e))
    (hs : ∀ e, col (src e) = false) (ht : ∀ e, col (dst e) = true)
    (A : Nonempty <| AnchoredRoutes G (fun e : Fin h × Fin h ↦ Sum.inl e.1)
      (fun e ↦ Sum.inr e.2) (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) k) :
    Nonempty (AnchoredRoutes G src dst col k) :=
  A.map fun R ↦ R.restrict src dst col f hedge hs ht

end Erdos571.AnchoredRoutes
