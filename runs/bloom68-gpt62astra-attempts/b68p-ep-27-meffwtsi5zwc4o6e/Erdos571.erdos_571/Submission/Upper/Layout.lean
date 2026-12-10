import Submission.Upper.Goals

/-! Realize a layout by routing the pattern edges one at a time. -/
namespace TuranLift
namespace LayoutProof
open Finset Function

variable {W E V : Type} {h : ℕ}

private abbrev Path (V : Type) (h : ℕ) := Fin (h+2) → V
private abbrev middle (i : Fin h) : Fin (h+2) := i.castSucc.succ

private theorem middle_injective : Injective (middle (h := h)) :=
  (Fin.succ_injective _).comp (Fin.castSucc_injective _)

/-- Assign the base vertices using `f` and the strand interiors using `p`. -/
private def place (f : Bool ⊕ W ↪ V) (p : E → Path V h) : EV W E h → V :=
  Sum.elim f (fun a : E × Fin h => p a.1 (middle a.2)) ∘ (Equiv.sumAssoc Bool W (E × Fin h)).symm

private structure Routed [Fintype V] (P : Pattern W E) (h : ℕ) (G : SimpleGraph V)
    (f : Bool ⊕ W ↪ V) (s : Finset E) (p : E → Path V h) : Prop where
  single : ∀ e ∈ s, p e ∈ walks G (h+1) (f (.inr (P.lo e))) (f (.inr (P.hi e))) ∧
    ∀ a i, p e (middle i) ≠ f a
  unique_pos : ∀ e ∈ s, ∀ d ∈ s, ∀ i j : Fin h,
    p e (middle i) = p d (middle j) → (e,i) = (d,j)

/-- Extend a partial routing. The image of the whole provisional vertex map
covers all previously used vertices and automatically satisfies the roominess
budget, even though no condition is imposed on the as-yet unrouted edges. -/
private theorem route [Fintype W] [Fintype E] [Fintype V] {P : Pattern W E} {G : SimpleGraph V}
    (f : Bool ⊕ W ↪ V)
    (hr : ∀ e, Roomy G (h+1) (f (.inr (P.lo e))) (f (.inr (P.hi e))) (Fintype.card (EV W E h)))
    (s : Finset E) : ∃ p, Routed P h G f s p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => f (.inl false), ⟨by simp, by simp⟩⟩
  | @insert e s he ih =>
    obtain ⟨p, hp⟩ := ih
    let used := univ.image (place f p)
    have bound : used.card ≤ Fintype.card (EV W E h) := card_image_le.trans_eq card_univ
    obtain ⟨q,hq,hiq,avoid⟩ := hr e used bound
    have fresh (i : Fin h) (u : EV W E h) : q (middle i) ≠ place f p u := by
      intro eq
      exact avoid (middle i) (Fin.succ_ne_zero _) (Fin.castSucc_ne_last i.succ)
        (eq ▸ mem_image_of_mem _ (mem_univ u))
    let p' := Function.update p e q
    have new_edge : p' e = q := Function.update_self ..
    have old_edge {d : E} (hd : d ∈ s) : p' d = p d :=
      Function.update_of_ne (ne_of_mem_of_not_mem hd he) _ _
    refine ⟨p', ⟨?_, ?_⟩⟩
    · rw [forall_mem_insert]
      constructor
      · rw [new_edge]
        refine ⟨hq, ?_⟩
        rintro (b | w) i
        · exact fresh i (.inl b)
        · exact fresh i (.inr (.inl w))
      · intro d hd
        rw [old_edge hd]
        exact hp.single d hd
    · intro d hd c hc i j eq
      rcases mem_insert.mp hd with hde | hd <;> rcases mem_insert.mp hc with hce | hc
      · subst d; subst c
        rw [new_edge] at eq
        exact congrArg (Prod.mk e) (middle_injective (hiq eq))
      · subst d
        rw [new_edge, old_edge hc] at eq
        exact (fresh i (.inr (.inr (c,j))) eq).elim
      · subst c
        rw [old_edge hd, new_edge] at eq
        exact (fresh j (.inr (.inr (d,i))) eq.symm).elim
      · rw [old_edge hd, old_edge hc] at eq
        exact hp.unique_pos d hd c hc i j eq

private theorem injective_place [Fintype E] [Fintype V] {P : Pattern W E} {G : SimpleGraph V}
    {f : Bool ⊕ W ↪ V} {p : E → Path V h} (hp : Routed P h G f univ p) : Injective (place f p) := by
  have interiors : Injective (fun a : E × Fin h => p a.1 (middle a.2)) := by
    rintro ⟨e,i⟩ ⟨d,j⟩ eq
    exact hp.unique_pos e (mem_univ _) d (mem_univ _) i j eq
  exact (f.injective.sumElim interiors (fun a ⟨e,i⟩ => ((hp.single e (mem_univ _)).2 a i).symm)).comp
    (Equiv.sumAssoc Bool W (E × Fin h)).symm.injective

private theorem read_strand {P : Pattern W E} {e : E} {f : Bool ⊕ W ↪ V} {p : E → Path V h}
    (h0 : p e 0 = f (.inr (P.lo e))) (hlast : p e (Fin.last (h+1)) = f (.inr (P.hi e)))
    (i : Fin (h+2)) : place f p (P.strand h e i) = p e i := by
  cases i using Fin.cases with
  | zero => exact h0.symm
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      simp only [Pattern.strand, chain, Fin.cons_succ, Fin.snoc_last]
      exact hlast.symm
    | cast i => simp only [Pattern.strand, chain, Fin.cons_succ, Fin.snoc_castSucc]; rfl

end LayoutProof

open LayoutProof SimpleGraph Finset in
theorem expanded_of_layout {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
    {P : Pattern W E} {h : ℕ} {G : SimpleGraph V} : Layout P h G → P.expanded h ⊑ G := by
  classical
  rintro ⟨f, hbase, hr⟩
  obtain ⟨p, hp⟩ := route f hr univ
  have spec (e : E) : WalkOK G (p e) ∧ p e 0 = f (.inr (P.lo e)) ∧
      p e (Fin.last (h+1)) = f (.inr (P.hi e)) := (mem_filter.mp (hp.single e (mem_univ _)).1).2
  have hs (e : E) (i : Fin (h+2)) := read_strand (spec e).2.1 (spec e).2.2 i
  refine ⟨⟨⟨place f p, ?_⟩, injective_place hp⟩⟩
  intro v w hvw
  rw [Pattern.expanded, fromEdgeSet_adj] at hvw
  rcases hvw.1 with ⟨u, he⟩ | ⟨⟨e,i⟩, he⟩
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hbase u
    · exact (hbase u).symm
  · have ha : G.Adj (place f p (P.strand h e i.castSucc)) (place f p (P.strand h e i.succ)) := by
      simpa only [hs] using (spec e).1 i
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ha
    · exact ha.symm

end TuranLift
