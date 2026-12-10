import Submission.Core
/-! Transport a routing along an occurrence in its underlying simple graph.
Coherence allows one global orientation change, implemented by swapping the
pins and reversing every private word. -/
namespace TurEx.Link
open SimpleGraph Finset Function
open scoped Classical

/-- Forget the orientation but not the incidence relation of a bipartite pattern. -/
def graph (Q : Pat) : SimpleGraph Q.V :=
  fromRel fun a b ↦ ∃ i, Q.left i = a ∧ Q.right i = b

theorem edge_bound (Q : Pat) [Fintype (graph Q).edgeSet] :
    Fintype.card Q.E ≤ (graph Q).edgeFinset.card := by
  classical
  change (univ : Finset Q.E).card ≤ _
  apply card_le_card_of_injOn (fun e ↦ s(Q.left e, Q.right e))
  · intro i _
    apply mem_edgeFinset.mpr
    apply ((graph Q).mem_edgeSet).mpr
    refine ⟨?_, Or.inl ⟨i,rfl,rfl⟩⟩
    intro he; have hh := congrArg Q.side he; simp [Q.sl,Q.sr] at hh
  · intro i _ j _ he
    rcases Sym2.eq_iff.mp he with hh | hh
    · exact Q.uniqueEdge (Prod.ext hh.1 hh.2)
    · have h := congrArg Q.side hh.1; simp [Q.sl,Q.sr] at h

private def mirror (Q : Pat) : Pat where
  V := Q.V
  E := Q.E
  side v := !(Q.side v)
  left := Q.right
  right := Q.left
  sl := by simp [Q.sr]
  sr := by simp [Q.sl]
  uniqueEdge := fun _ _ he ↦ Q.uniqueEdge (Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1)

private theorem stretch_rev {W : Type} {h : ℕ} (a b : W) (m : Fin h → W) (i : Fin (h+2)) :
    stretch b a (fun j ↦ m j.rev) i = stretch a b m i.rev := by
  unfold stretch
  rw [Fin.cons_rev, Fin.snoc_comp_rev]
  exact congrFun (Fin.cons_snoc_eq_snoc_cons b (m ∘ Fin.rev) a) i

variable {W : Type} {h : ℕ} {G : SimpleGraph W} {P Q : Pat}

private def mirrorRouting (r : Routing Q h G) : Routing (mirror Q) h G where
  pos := ((⟨Bool.not, @Bool.not_inj⟩ : Bool ↪ Bool).sumMap
    ((Function.Embedding.refl Q.V).sumMap ((Function.Embedding.refl Q.E).prodMap ⟨_, Fin.rev_injective⟩))).trans r.pos
  spoke v := by
    change G.Adj (r.pos (.inl (!(!(Q.side v))))) (r.pos (.inr (.inl v)))
    simpa using r.spoke v
  body e i := by
    let a := r.pos (.inr (.inl (Q.left e)))
    let b := r.pos (.inr (.inl (Q.right e)))
    let m (j : Fin h) := r.pos (.inr (.inr (e,j)))
    change G.Adj (stretch b a (fun j ↦ m j.rev) i.castSucc) (stretch b a (fun j ↦ m j.rev) i.succ)
    rw [stretch_rev,stretch_rev,Fin.rev_castSucc,Fin.rev_succ]
    exact (r.body e i.rev).symm

/-- In the aligned case the two endpoint maps determine an edge embedding. -/
private theorem aligned (r : Routing Q h G) (f : P.V ↪ Q.V)
    (hs : ∀ v, Q.side (f v) = P.side v)
    (ha : ∀ e, (graph Q).Adj (f (P.left e)) (f (P.right e))) : Nonempty (Routing P h G) := by
  classical
  have hedge (e) : ∃ i, Q.left i = f (P.left e) ∧ Q.right i = f (P.right e) := by
    rcases (ha e).2 with hi | ⟨i,_,hr⟩
    · exact hi
    · have hh := congrArg Q.side hr; simp [Q.sr,hs,P.sl] at hh
  choose g hg₁ hg₂ using hedge
  have hg : Injective g := by
    intro i j he
    apply P.uniqueEdge
    exact Prod.ext (f.injective ((hg₁ i).symm.trans ((congrArg Q.left he).trans (hg₁ j))))
      (f.injective ((hg₂ i).symm.trans ((congrArg Q.right he).trans (hg₂ j))))
  let g' : P.E ↪ Q.E := ⟨g,hg⟩
  let emb := ((Function.Embedding.refl Bool).sumMap (f.sumMap (g'.prodMap (Function.Embedding.refl (Fin h))))).trans r.pos
  refine ⟨⟨emb,?_,?_⟩⟩
  · intro v
    change G.Adj (r.pos (.inl (P.side v))) (r.pos (.inr (.inl (f v))))
    rw [←hs]; exact r.spoke (f v)
  · intro e i
    simpa [emb,g',hg₁,hg₂] using r.body (g e) i

theorem transport (hc : P.Coherent) (occ : P.Occ (graph Q)) (r : Routing Q h G) :
    Nonempty (Routing P h G) := by
  obtain ⟨f,hf⟩ := occ
  have hcol (e) : Q.side (f (P.left e)) ≠ Q.side (f (P.right e)) := by
    rcases (hf e).2 with ⟨i,hl,hr⟩ | ⟨i,hr,hl⟩ <;> simp [←hl,←hr,Q.sl,Q.sr]
  rcases hc (Q.side ∘ f) hcol with same | flipped
  · exact aligned r f (fun v ↦ congrFun same v) hf
  · apply aligned (mirrorRouting r) f
    · intro v; change (!(Q.side (f v))) = P.side v
      have he : Q.side (f v) = !(P.side v) := flipped v
      simp [he]
    · intro e
      refine ⟨(hf e).1,?_⟩
      rcases (hf e).2 with ⟨i,hl,hr⟩ | ⟨i,hl,hr⟩
      · exact Or.inr ⟨i,hr,hl⟩
      · exact Or.inl ⟨i,hr,hl⟩

end TurEx.Link
