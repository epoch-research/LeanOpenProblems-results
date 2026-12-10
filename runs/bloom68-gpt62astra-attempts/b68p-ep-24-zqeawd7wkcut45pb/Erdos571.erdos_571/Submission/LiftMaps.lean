import Submission.Pattern

/-! Functoriality of the anchored replacement. An occurrence in the graph of a
second pattern lifts, even when the occurrence interchanges the two parts. -/

namespace E571.Lift
noncomputable section
open SimpleGraph Finset
open scoped Classical

variable {V E X F W : Type} {k : ℕ} {G : SimpleGraph W}

private theorem comp_chain {A B : Type} (f : A → B) (a b : A) (m : Fin k → A) :
    f ∘ chain a b m = chain (f a) (f b) (f ∘ m) := by
  rw [chain, Fin.comp_cons, Fin.comp_snoc, chain]

private theorem reverse_chain {A : Type} (a b : A) (m : Fin k → A) :
    chain a b m ∘ Fin.rev = chain b a (m ∘ Fin.rev) := by
  rw [chain, Fin.cons_comp_rev, Fin.snoc_comp_rev, chain, Fin.cons_snoc_eq_snoc_cons]

/-- Change the names of the two parts and reverse every directed edge. -/
private def flip (Q : Pat X F) : Pat X F where
  l := Q.r
  r := Q.l
  side x := !(Q.side x)
  sl e := by simp [Q.sr]
  sr e := by simp [Q.sl]
  uniq _ _ h := Q.uniq (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

private theorem flip_graph (Q : Pat X F) : (flip Q).graph = Q.graph := by
  ext x y
  simp only [Pat.adj_graph, flip]
  exact exists_congr fun _ => by tauto

private theorem flip_found {Q : Pat X F} (hQ : Q.JFound k G) : (flip Q).JFound k G := by
  obtain ⟨f,ha,hpath⟩ := hQ
  let rev : JV X F k ↪ JV X F k := Equiv.boolNot.toEmbedding.sumMap
    ((Function.Embedding.refl X).sumMap ((Function.Embedding.refl F).prodMap Fin.revPerm.toEmbedding))
  refine ⟨rev.trans f, ?_, ?_⟩
  · intro x
    change G.Adj (f (.inl (!!(Q.side x)))) (f (.inr (.inl x)))
    simpa only [Bool.not_not] using ha x
  · intro e i
    have hr : rev ∘ (flip Q).jPath k e = Q.jPath k e ∘ Fin.rev := by
      unfold Pat.jPath
      rw [comp_chain, reverse_chain]
      rfl
    change G.Adj (f ((rev ∘ (flip Q).jPath k e) i.castSucc)) (f ((rev ∘ (flip Q).jPath k e) i.succ))
    rw [hr, Function.comp_apply, Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact (hpath e i.rev).symm

/-- Restrict the anchored copy along an aligned occurrence. -/
private theorem aligned {P : Pat V E} {Q : Pat X F} (f : V ↪ X)
    (hc : ∀ v, Q.side (f v) = P.side v)
    (ha : ∀ e, Q.graph.Adj (f (P.l e)) (f (P.r e))) (hQ : Q.JFound k G) : P.JFound k G := by
  have find (e : E) : ∃ t, Q.l t = f (P.l e) ∧ Q.r t = f (P.r e) := by
    obtain ⟨t,ht | ⟨hl,_⟩⟩ := Q.adj_graph.mp (ha e)
    · exact ⟨t,ht⟩
    · have h := Q.sl t
      rw [hl, hc, P.sr] at h
      contradiction
  choose t hl hr using find
  let edge : E ↪ F := ⟨t, by
    intro i j hij
    apply P.uniq; apply Prod.ext
    · exact f.injective ((hl i).symm.trans ((congrArg Q.l hij).trans (hl j)))
    · exact f.injective ((hr i).symm.trans ((congrArg Q.r hij).trans (hr j)))⟩
  let embed : JV V E k ↪ JV X F k := (Function.Embedding.refl Bool).sumMap
    (f.sumMap (edge.prodMap (Function.Embedding.refl (Fin k))))
  obtain ⟨g,hanchor,hstep⟩ := hQ
  refine ⟨embed.trans g, ?_, ?_⟩
  · intro v
    change G.Adj (g (.inl (P.side v))) (g (.inr (.inl (f v))))
    rw [← hc]; exact hanchor _
  · intro e i
    have he : embed ∘ P.jPath k e = Q.jPath k (t e) := by
      unfold Pat.jPath; rw [comp_chain, hl, hr]; rfl
    change G.Adj (g ((embed ∘ P.jPath k e) i.castSucc)) (g ((embed ∘ P.jPath k e) i.succ))
    rw [he]; exact hstep _ _

theorem found_of_occ {P : Pat V E} {Q : Pat X F} (h : P.Occ Q.graph Q.side)
    (hQ : Q.JFound k G) : P.JFound k G := by
  obtain ⟨f,b,hc,ha⟩ := h
  cases b with
  | false =>
    apply aligned f _ ha hQ
    intro v; cases hv : P.side v <;> simpa [hv] using hc v
  | true =>
    apply aligned (Q := flip Q) f _ (by rw [flip_graph]; exact ha) (flip_found hQ)
    intro v; change (!(Q.side (f v))) = _
    rw [hc]; cases P.side v <;> rfl

theorem proper_graph (Q : Pat X F) : Proper Q.graph Q.side := by
  intro x y h
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := Q.adj_graph.mp h <;> simp [Q.sl, Q.sr]

/-- Distinct directed edge slots are distinct undirected edges: the reverse
direction cannot agree since the sides of the endpoints are prescribed. -/
theorem card_edges [Fintype X] [Fintype F] (Q : Pat X F) :
    Fintype.card F ≤ Q.graph.edgeFinset.card := by
  classical
  rw [← card_univ]
  apply card_le_card_of_injOn (fun e => s(Q.l e,Q.r e))
  · intro e _; exact mem_edgeFinset.mpr ((mem_edgeSet _).mpr (Q.adj_graph.mpr ⟨e,Or.inl ⟨rfl,rfl⟩⟩))
  · intro i _ j _ hij
    rcases Sym2.eq_iff.mp hij with ⟨hl,hr⟩ | ⟨hl,_⟩
    · exact Q.uniq (Prod.ext hl hr)
    · have hi := Q.sl i
      rw [hl, Q.sr] at hi; contradiction

end
end E571.Lift
