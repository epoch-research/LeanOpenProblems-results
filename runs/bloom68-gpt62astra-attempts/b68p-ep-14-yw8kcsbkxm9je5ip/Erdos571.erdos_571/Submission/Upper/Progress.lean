import Submission.Upper.ProgressIterate

/-! # From legal moves and joins to the clean power

`wins_of_moves_joins` is the host theorem for the interfaces in `MarkDefs`.
Start by naming the unmarked original hubs. At the full marked set all roles
are used, exactly the roots are shared, and the forward template edges are
precisely the required edges of the certificate.
-/

namespace Erdos571.Hub.Mark
open Finset SimpleGraph Batch Alg

variable {h k t : ℕ} {a : Hubs h → ℕ}

private theorem legal_start : Legal ∅ (Sum.inl : Root a → Role a k) :=
  ⟨fun _ _ he ↦ Sum.inl.inj he,fun _ ↦ Or.inl rfl,fun _ ↦ Or.inl rfl⟩

private theorem hot_empty (l : Link a) : ¬hot ∅ l := by cases l <;> simp [hot]
private theorem hot_univ (l : Link a) : hot univ l := by cases l <;> simp [hot]

private theorem not_private_empty (x : Role a k) : ¬Priv ∅ x := by
  rcases x with r | i | ⟨l,j⟩ <;> simp [Priv,hot_empty]

private theorem initial_cert {V : Type} {G : SimpleGraph V} (f : Interval.Row a k G) (old : ℕ) :
    Cert G ∅ (Sum.inl : Root a → Role a k) f old := by
  refine ⟨fun _ x ↦ f x,?_,?_,?_⟩
  · intro _ x _; cases x <;> rfl
  · intro _ _ x _ ux _ he
    exact ⟨f.injective he,Or.inl (ux.resolve_right (not_private_empty x))⟩
  · intro _ x y hn; simp [Need,hot_empty] at hn

private theorem used_univ (x : Role a k) : Used univ x := by
  rcases x with r | i | ⟨l,j⟩ <;> simp [Used,Anchor,Priv,hot_univ]

private theorem not_anchor_inner (u : Inner a k) : ¬Anchor univ (.inr u : Role a k) := by
  cases u <;> simp [Anchor]

private theorem need_forward {x y : Role a k} (e : forward a k x y) : Need univ x y := by
  rcases e with ⟨i,hx,hy⟩ | ⟨l,j,hx,hy⟩
  · exact Or.inl ⟨i,mem_univ _,hx,hy⟩
  · exact Or.inr ⟨l,hot_univ l,j,hx,hy⟩

/-- Read a terminal certificate as an actual clean power at its named roots.
A fixed sheet exists since `t > 0`; its root values agree with every sheet. -/
theorem Cert.ample_univ {V : Type} {G : SimpleGraph V} {lab : Root a → Role a k} {f : Role a k → V}
    (cert : Cert G univ lab f t) (ht : 0 < t) : Ample (template a k) G t (fun r ↦ f (lab r)) := by
  obtain ⟨draw,anchor,clean,edge⟩ := cert
  let z₀ : Fin t := ⟨0,ht⟩
  let point : Root a ⊕ (Fin t × Inner a k) → V :=
    Sum.elim (fun r ↦ draw z₀ (.inl r)) (fun zu ↦ draw zu.1 (.inr zu.2))
  have collision z w x y := clean z w x y (used_univ x) (used_univ y)
  have inj : Function.Injective point := by
    rintro (r|⟨z,u⟩) (s|⟨w,v⟩) he
    · exact congrArg Sum.inl (Sum.inl.inj (collision z₀ z₀ (.inl r) (.inl s) he).1)
    · exact (Sum.inl_ne_inr (collision z₀ w (.inl r) (.inr v) he).1).elim
    · exact (Sum.inr_ne_inl (collision z z₀ (.inr u) (.inl s) he).1).elim
    · obtain ⟨role,sw⟩ := collision z w (.inr u) (.inr v) he
      exact congrArg Sum.inr (Prod.ext (sw.resolve_left (not_anchor_inner u)) (Sum.inr.inj role))
  let emb : Root a ⊕ (Fin t × Inner a k) ↪ V := ⟨point,inj⟩
  have agree (z : Fin t) (x : Role a k) : emb (sheet z x) = draw z x := by
    cases x with
    | inl r => exact (anchor z₀ (.inl r) (mem_univ _)).trans (anchor z (.inl r) (mem_univ _)).symm
    | inr _ => rfl
  refine ⟨powerCopyOfSheets emb ?_,fun r ↦ anchor z₀ (.inl r) (mem_univ _)⟩
  intro z x y e
  rw [agree,agree]
  exact e.elim (fun fw ↦ edge z x y (need_forward fw)) (fun bw ↦ (edge z y x (need_forward bw)).symm)

/-- Iterating the concrete interval classification, using only the stated move
and join interfaces, forces a clean power of the original template. -/
theorem wins_of_moves_joins (a : Hubs h → ℕ) (hk : 2 ≤ k) (ht : 0 < t) :
    HasMoves a hk → Joins a hk → Wins a k t := by
  intro moves joins s
  obtain ⟨c,old,run⟩ := full_certificate moves joins s t
  refine ⟨c,?_⟩
  intro n D L G _ O typed light deg budget big
  obtain ⟨f,_,lab,_,cert⟩ := run n D L G O ∅ Sum.inl legal_start typed light deg budget big
    (fun g _ ↦ initial_cert g old)
  obtain ⟨copy,_⟩ := cert.ample_univ ht
  exact copy.isContained

end Erdos571.Hub.Mark
