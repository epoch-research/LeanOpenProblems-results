import Submission.PathModel

/-! # Converting a nontrivial vertex-simple word to a path -/

namespace EGPath

open SimpleGraph

variable {V : Type*}

private theorem chain_of_edges (G : SimpleGraph V) :
    ∀ l : List V, (∀ e ∈ edgeBag l, e ∈ G.edgeSet) → l.IsChain G.Adj
  | [], _ => .nil
  | [a], _ => .singleton a
  | a :: b :: t, h => .cons_cons (h s(a,b) (by simp [edgeBag]))
      (chain_of_edges G (b :: t) fun e he ↦ h e (Multiset.mem_add.mpr (Or.inr he)))

private theorem bag_eq_zip : ∀ l : List V,
    edgeBag l = (List.zipWith (s(·, ·)) l l.tail : Multiset (Sym2 V))
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by rw [edgeBag.eq_1, bag_eq_zip (b :: t)]; rfl

theorem realize_word (G : SimpleGraph V) (l : List V) (hs : Simple l)
    (hE : ∀ e ∈ edgeBag l, e ∈ G.edgeSet) (hne : edgeBag l ≠ 0) :
    ∃ P : EGPath.Path G, (P.w.edges : Multiset _) = edgeBag l ∧
      ({P.x, P.y} : Multiset V) = endBag l := by
  let w := Walk.ofSupport l hs.1 (chain_of_edges G l hE)
  have hsupp : w.support = l := Walk.support_ofSupport ..
  have hw : w.IsPath := w.isPath_def.mpr (by rw [hsupp]; exact hs.2)
  have he : (w.edges : Multiset _) = edgeBag l := by
    rw [Walk.edges_eq_zipWith_support, hsupp, bag_eq_zip]
  have hne' : ¬ w.Nil := fun h ↦
    hne (he ▸ (Multiset.coe_eq_zero w.edges).mpr (Walk.edges_eq_nil.mpr h))
  refine ⟨⟨_, _, w, hw, hw.nil_iff_eq.not.mp hne'⟩, he, ?_⟩
  simp only [endBag, List.head?_eq_some_head hs.1, List.getLast?_eq_some_getLast hs.1]
  rfl

end EGPath
