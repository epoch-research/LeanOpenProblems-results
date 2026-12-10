import Submission.ApexGraph
import Submission.Incidence

/-! # Containment functoriality of coned subdivided graphs -/

open SimpleGraph Function
namespace Erdos571.Step

variable {X Y U V : Type*} {R : X → Y → Prop} {S : U → V → Prop} {k : ℕ}

private abbrev swapEdge (R : X → Y → Prop) : Edge R ≃ Edge (swap R) where
  toFun e := ⟨e.val.swap,e.prop⟩
  invFun e := ⟨e.val.swap,e.prop⟩
  left_inv e := by ext <;> rfl
  right_inv e := by ext <;> rfl

private def flipVertex (R : X → Y → Prop) (k : ℕ) : Vertex R k ≃ Vertex (swap R) k :=
  Equiv.sumCongr (Equiv.sumComm X Y) (Equiv.sumCongr Equiv.boolNot (Equiv.prodCongr (swapEdge R) (Fin.revPerm (n:=k))))

private lemma flip_node (e : Edge R) (i : Fin (k+2)) :
    flipVertex R k (node e i) = node (swapEdge R e) i.rev := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
  · simp only [node_zero, Fin.rev_zero, node_last]; rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨t,rfl⟩ | rfl
    · rw [node_mid, Fin.rev_succ, Fin.rev_castSucc, ← Fin.succ_castSucc, node_mid]; rfl
    · change flipVertex R k (node e (Fin.last (k+1))) = node _ (Fin.last (k+1)).rev
      rw [Fin.rev_last,node_last,node_zero]; rfl

-- Package preservation of both sorts of generating edges.
private lemma contained_of_terminal_map {W : Type*} {H : SimpleGraph W}
    (z : Vertex R k ↪ W)
    (hseg : ∀ e : Edge R, ∀ i : Fin (k+1), H.Adj (z (node e i.castSucc)) (z (node e i.succ)))
    (hspoke : ∀ w : X⊕Y, H.Adj (z (apex w.isLeft)) (z (old w))) :
    graph R k ⊑ H := by
  refine ⟨⟨⟨z,?_⟩,z.injective⟩⟩
  intro a b hab
  change _ ≠ _ ∧ _ at hab
  rcases hab.2 with (⟨e,i,rfl,rfl⟩|⟨w,rfl,rfl⟩) | (⟨e,i,rfl,rfl⟩|⟨w,rfl,rfl⟩)
  · exact hseg e i
  · exact (hspoke w).symm
  · exact (hseg e i).symm
  · exact hspoke w

private lemma contained_swap (R : X → Y → Prop) (k : ℕ) : graph R k ⊑ graph (swap R) k := by
  apply contained_of_terminal_map (flipVertex R k).toEmbedding
  · intro e i
    change (graph _ _).Adj (flipVertex R k _) (flipVertex R k _)
    rw [flip_node,flip_node,Fin.rev_castSucc,Fin.rev_succ]
    exact (adj_node _ _).symm
  · rintro (x|y)
    · exact adj_apex_old (.inr x)
    · exact adj_apex_old (.inl y)

private def embEdge (f : X ↪ U) (g : Y ↪ V) (h : ∀ {x y}, R x y → S (f x) (g y)) : Edge R ↪ Edge S where
  toFun e := ⟨(f e.val.1,g e.val.2),h e.prop⟩
  inj' _ _ h' := Subtype.ext (Prod.ext (f.injective (congrArg (fun t : Edge S => t.val.1) h'))
    (g.injective (congrArg (fun t : Edge S => t.val.2) h')))

private def embVertex (f : X ↪ U) (g : Y ↪ V) (h : ∀ {x y}, R x y → S (f x) (g y)) (k : ℕ) :
    Vertex R k ↪ Vertex S k := (f.sumMap g).sumMap
       ((Function.Embedding.refl Bool).sumMap ((embEdge f g h).prodMap (.refl (Fin k))))

private lemma emb_node (f : X ↪ U) (g : Y ↪ V) (h : ∀ {x y}, R x y → S (f x) (g y))
    (e : Edge R) (i : Fin (k+2)) :
    embVertex f g h k (node e i) = node (embEdge f g h e) i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
  · simp only [node_zero]; rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨t,rfl⟩ | rfl
    · simp only [node_mid]; rfl
    · change embVertex f g h k (node e (Fin.last (k+1))) = node _ (Fin.last (k+1))
      rw [node_last,node_last]; rfl

private lemma contained_ordered (h : incidenceGraph.HasOrderedCopy R S) (k : ℕ) :
    graph R k ⊑ graph S k := by
  obtain ⟨f,g,h⟩ := h
  apply contained_of_terminal_map (embVertex f g h k)
  · intro e i; rw [emb_node, emb_node]; exact adj_node _ _
  · rintro (x|y)
    · exact adj_apex_old (.inl (f x))
    · exact adj_apex_old (.inr (g y))

/-- Containment of the old bipartite connected graph lifts to its transformed
subdivision, even if the chosen copy interchanges the two color classes. -/
theorem mono_contained (hconn : (incidenceGraph R).Connected)
    (h : incidenceGraph R ⊑ incidenceGraph S) (k : ℕ) : graph R k ⊑ graph S k := by
  rcases (incidenceGraph.isContained_iff hconn).mp h with h | h
  · exact contained_ordered h k
  · exact (contained_ordered h k).trans (contained_swap _ k)

end Erdos571.Step
