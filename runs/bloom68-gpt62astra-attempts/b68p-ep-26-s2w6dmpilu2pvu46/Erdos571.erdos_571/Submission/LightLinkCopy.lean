import Submission.Interfaces

/-! Lifting rigid, simple patterns through a link whose cables have already
been embedded simultaneously. -/

namespace E571.LightLink
open Function
noncomputable section

@[simp] private lemma cp_zero (P : Pattern) (k : ℕ) (e : P.E) :
    cpos P k e 0 = .inr (.inl (P.l e)) := by simp [cpos]

@[simp] private lemma cp_last (P : Pattern) (k : ℕ) (e : P.E) :
    cpos P k e (Fin.last (k+1)) = .inr (.inl (P.r e)) := by simp [cpos]

@[simp] private lemma cp_inner (P : Pattern) (k : ℕ) (e : P.E) (i : Fin k) :
    cpos P k e i.castSucc.succ = .inr (.inr (e,i)) := by simp [cpos,Nat.ne_of_lt i.isLt]

/-- Lift a color-preserving oriented copy. Edge injectivity is what lets us
use one whole private connector per edge of the pattern. -/
private lemma preserving {P Q : Pattern} {k : ℕ} {V : Type} {G : SimpleGraph V}
    (hs : Injective fun e ↦ (P.l e,P.r e)) (f : P.V ↪ Q.V) (hc : ∀ v, Q.col (f v) = P.col v)
    (hedge : ∀ e, ∃ j, f (P.l e) = Q.l j ∧ f (P.r e) = Q.r j) (hQ : Cabled Q k G) :
    Cabled P k G := by
  choose j hl hr using hedge
  have hi : Injective j := by
    intro e e' h
    apply hs
    exact Prod.ext (f.injective ((hl e).trans ((congrArg Q.l h).trans (hl e').symm)))
      (f.injective ((hr e).trans ((congrArg Q.r h).trans (hr e').symm)))
  let g : P.E ↪ Q.E := ⟨j,hi⟩
  let lift : CV P k ↪ CV Q k := (Embedding.refl Bool).sumMap (f.sumMap (g.prodMap (.refl _)))
  have pos (e : P.E) (i : Fin (k+2)) : lift (cpos P k e i) = cpos Q k (j e) i := by
    refine Fin.cases ?_ (fun a ↦ Fin.lastCases ?_ (fun a ↦ ?_) a) i
    · rw [cp_zero, cp_zero]
      change (Sum.inr (Sum.inl (f (P.l e))) : CV Q k) = _
      rw [hl]
    · rw [Fin.succ_last, cp_last, cp_last]
      change (Sum.inr (Sum.inl (f (P.r e))) : CV Q k) = _
      rw [hr]
    · simp only [cp_inner]; rfl
  obtain ⟨t, th, tp⟩ := hQ
  refine ⟨lift.trans t, ?_, ?_⟩
  · intro a
    change G.Adj (t (.inl (P.col a))) (t (.inr (.inl (f a))))
    rw [← hc a]; exact th (f a)
  · intro e i
    change G.Adj (t (lift _)) (t (lift _))
    rw [pos,pos]; exact tp (j e) i

private abbrev opp (P : Pattern) : Pattern where
  V := P.V
  E := P.E
  l := P.r
  r := P.l
  col := fun v ↦ !(P.col v)
  cl := by simp [P.cr]
  cr := by simp [P.cl]

/-- Exchanging the two hooks reverses every private connector. -/
private lemma flip_cable {Q : Pattern} {k : ℕ} {V : Type} {G : SimpleGraph V}
    (hQ : Cabled Q k G) : Cabled (opp Q) k G := by
  let neg : Bool ↪ Bool := ⟨Bool.not, by intro a b h; simpa using h⟩
  let lift : CV (opp Q) k ↪ CV Q k := neg.sumMap ((Embedding.refl Q.V).sumMap
    ((Embedding.refl Q.E).prodMap Fin.revPerm.toEmbedding))
  have pos (e : Q.E) (i : Fin (k+2)) : lift (cpos (opp Q) k e i) = cpos Q k e i.rev := by
    refine Fin.cases ?_ (fun a ↦ Fin.lastCases ?_ (fun a ↦ ?_) a) i
    · simp only [cp_zero, Fin.rev_zero, cp_last]; rfl
    · simp only [Fin.succ_last, cp_last, Fin.rev_last, cp_zero]; rfl
    · rw [Fin.rev_succ, Fin.rev_castSucc]
      change lift (cpos (opp Q) k e a.castSucc.succ) = cpos Q k e a.rev.castSucc.succ
      simp only [cp_inner]; rfl
  obtain ⟨t, th, tp⟩ := hQ
  refine ⟨lift.trans t, ?_, ?_⟩
  · intro a
    change G.Adj (t (.inl (!(!(Q.col a))))) (t (.inr (.inl a)))
    simpa using th a
  · intro e i
    change G.Adj (t (lift _)) (t (lift _))
    rw [pos,pos,Fin.rev_castSucc,Fin.rev_succ]
    exact (tp e i.rev).symm

/-- A rigid copy in the ordinary link graph lifts, even if its two parts
are exchanged. The source must not index the same edge more than once. -/
theorem copy_cable {P Q : Pattern} {k : ℕ} {V : Type} {G : SimpleGraph V}
    (hs : Injective fun e ↦ (P.l e,P.r e)) (rigid : P.Rigid)
    (hcopy : P.Into Q.graph) (hQ : Cabled Q k G) : Cabled P k G := by
  obtain ⟨f, hf⟩ := hcopy
  let c (v : P.V) := Q.col (f v)
  have cases' (e : P.E) : (∃ j, f (P.l e) = Q.l j ∧ f (P.r e) = Q.r j) ∨
      (∃ j, f (P.r e) = Q.l j ∧ f (P.l e) = Q.r j) := (hf e).2
  have proper (e : P.E) : c (P.l e) ≠ c (P.r e) := by
    rcases cases' e with ⟨j,h₁,h₂⟩ | ⟨j,h₁,h₂⟩ <;> simp [c,h₁,h₂,Q.cl,Q.cr]
  rcases rigid c proper with he | he
  · apply preserving hs f (congrFun he) _ hQ
    intro e
    rcases cases' e with h | ⟨j,_,hj⟩
    · exact h
    · simpa [c,hj,Q.cr,P.cl] using congrFun he (P.l e)
  · apply preserving (Q := opp Q) hs f _ _ (flip_cable hQ)
    · intro v
      change (!(c v)) = P.col v
      simp [he]
    · intro e
      rcases cases' e with ⟨j,hj,_⟩ | ⟨j,hr,hl⟩
      · simpa [c,hj,Q.cl,P.cl] using congrFun he (P.l e)
      · exact ⟨j,hl,hr⟩

end
end E571.LightLink
