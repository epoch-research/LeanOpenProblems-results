import Submission.AnchoredRoutes

namespace Erdos571

private def revInterior {E : Type*} {k : ℕ} (flip : E → Bool) (ei : E × Fin (k-1)) :=
  (ei.1, if flip ei.1 then ei.2.rev else ei.2)

private lemma revInterior_injective {E : Type*} {k : ℕ} (flip : E → Bool) :
    Function.Injective (revInterior (k:=k) flip) := by
  apply Function.LeftInverse.injective (g := revInterior flip)
  rintro ⟨e,i⟩
  cases h : flip e <;> simp [revInterior,h]

/-- Reroute individual edges in the opposite direction where necessary, so that
there need be no a priori convention on the ordering of the two ends of an edge. -/
def AnchoredRoutes.unswap {V E X : Type*} {G : SimpleGraph X} {s t : E → V} {c : V → Bool}
    {k : ℕ} (f : E → Bool)
    (R : AnchoredRoutes G (fun e => if f e then t e else s e)
      (fun e => if f e then s e else t e) c k) : AnchoredRoutes G s t c k where
  anchor := R.anchor
  branch := R.branch
  route e i := R.route e (if f e then i.rev else i)
  start e := by cases h : f e <;> simp [h, R.start, R.finish]
  finish e := by cases h : f e <;> simp [h, R.start, R.finish]
  walk e i := by
    cases h : f e
    · simpa [h] using R.walk e i
    · simpa [h, Fin.rev_castSucc, Fin.rev_succ] using (R.walk e i.rev).symm
  attach := R.attach
  inj := by
    let g : Bool ⊕ V ⊕ E × Fin (k-1) → Bool ⊕ V ⊕ E × Fin (k-1) :=
      Sum.map id (Sum.map id (revInterior f))
    have hg : Function.Injective g := Sum.map_injective.mpr ⟨Function.injective_id,
      Sum.map_injective.mpr ⟨Function.injective_id,revInterior_injective f⟩⟩
    convert R.inj.comp hg using 1
    funext z
    rcases z with z | (z | ⟨e,i⟩)
    · rfl
    · rfl
    cases h : f e <;> simp [g, Function.comp_def, revInterior,h]
    apply congrArg (R.route e)
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

end Erdos571
