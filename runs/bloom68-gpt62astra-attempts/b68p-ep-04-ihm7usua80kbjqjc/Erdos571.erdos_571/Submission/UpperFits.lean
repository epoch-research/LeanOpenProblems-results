import Submission.UpperModel

/-! Pullback of a model along a color-aligned shape copy. All edges may be reversed
together; connectedness is not required. -/
namespace E571
open Finset StringPath

open scoped Classical in
theorem Shape.proper (T : Shape) : Proper T.graph T.side := by
  intro x y h; rcases h with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ <;> simp [T.left_side,T.right_side]

open scoped Classical in
theorem Shape.edge_card_le (T : Shape) : Fintype.card T.E ≤ T.graph.edgeFinset.card := by
  let f (i : T.E) : Sym2 T.V := s(T.left i, T.right i)
  simpa using card_le_card_of_injOn (s := univ) (t := T.graph.edgeFinset) f (by
    intro i _; exact SimpleGraph.mem_edgeFinset.2 (Or.inl ⟨i,rfl,rfl⟩)) (by
    intro i _ j _ he
    rcases Sym2.eq_iff.1 he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact T.simple (Prod.ext h₁ h₂)
    · simpa [T.left_side,T.right_side] using congrArg T.side h₁)

open scoped Classical in
/-- Lift a copy in the separated projection by pulling back its apex and edge routes. -/
theorem model_of_fits_shape (S T : Shape) (l : ℕ) {V : Type} {G : SimpleGraph V}
    (hfit : Fits S T.graph T.side) (hM : Model T l G) : Model S l G := by
  obtain ⟨f,b,hc,hadj⟩ := hfit
  obtain ⟨g,ga,ge⟩ := hM
  have hex i : ∃ j, f (S.left i) = (if b then T.right j else T.left j) ∧
      f (S.right i) = (if b then T.left j else T.right j) := by
    have h := hc (S.left i); rw [S.left_side, Bool.false_xor] at h
    rcases hadj i with ⟨j,hl,hr⟩ | ⟨j,hr,hl⟩
    · rw [←hl,T.left_side] at h; subst b; exact ⟨j,hl.symm,hr.symm⟩
    · rw [←hl,T.right_side] at h; subst b; exact ⟨j,hl.symm,hr.symm⟩
  choose j hl hr using hex
  have hj : Function.Injective j := by
    intro a c e; exact S.simple (Prod.ext (f.injective ((hl a).trans (e ▸ (hl c).symm)))
      (f.injective ((hr a).trans (e ▸ (hr c).symm))))
  let point : Bool ⊕ S.V → V := Sum.elim (fun s => g (apex T l (s.xor b))) (fun x => g (branch T l (f x)))
  have hi : Function.Injective point := by
    rintro (u|u) (v|v) he <;> have hh := g.injective he
    · change Sum.inl (u.xor b) = Sum.inl (v.xor b) at hh
      cases b <;> simpa using hh
    · cases hh
    · cases hh
    · simpa [branch,f.injective.eq_iff] using hh
  let A : Anchors S G := ⟨⟨point,hi⟩, fun v => by change G.Adj (g (apex T l ((S.side v).xor b))) (g (branch T l (f v))); rw [← hc]; exact ga (f v)⟩
  let raw i := fun r => g (pos T l (j i) r)
  let p i : StringPath V (l+1) := if b then rev (raw i) else raw i
  have first_raw i : first (raw i) = g (branch T l (T.left (j i))) := rfl
  have last_raw i : last (raw i) = g (branch T l (T.right (j i))) := by
    change g (pos T l (j i) (Fin.last l).succ) = _; simp only [pos, Fin.cases_succ, Fin.lastCases_last]
  have mid_raw i (r : Fin l) : raw i r.castSucc.succ = g (middle T l (j i) r) := by simp [raw,pos]
  have mid_rev (r : Fin l) : r.castSucc.succ.rev = r.rev.castSucc.succ := by
    apply Fin.ext; simp [Fin.val_rev]; omega
  apply A.model l p
  · intro i; cases b <;> simp [p, first_raw, last_raw, A,point,hl]
  · intro i; cases b <;> simp [p, first_raw, last_raw, A,point,hr]
  · intro i; cases b
    · exact ge (j i)
    · exact edges_rev (ge (j i))
  · intro i r hm; obtain ⟨s,-,hs⟩ := mem_image.1 hm
    cases b <;> cases s <;> simp only [A,point,Function.Embedding.coeFn_mk,p,Bool.false_eq_true,if_false,
      if_true,rev,mid_rev,mid_raw,Sum.elim_inl,Sum.elim_inr] at hs <;> cases g.injective hs
  · rintro ⟨i,r⟩ ⟨i',r'⟩ h; cases b <;> simp [p,rev,mid_rev,mid_raw,middle,g.injective.eq_iff,hj.eq_iff] at h ⊢ <;> exact h

end E571
