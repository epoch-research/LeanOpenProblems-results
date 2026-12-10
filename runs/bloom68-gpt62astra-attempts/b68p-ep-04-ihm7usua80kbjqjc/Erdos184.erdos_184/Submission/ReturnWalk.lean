import Submission.ReturnNodes

/-! Concatenate the joins along each itinerary. Keep track of where every
vertex and edge of the concatenation came from. -/

namespace EG.ReturnConstruction
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- The prefix through node `t`. Appending the next join requires exactly the
single edge from the current end to the next start. -/
private theorem stitch {n : ℕ} {lo hi : Fin (n + 1) → V}
    (p : ∀ j, G.Walk (lo j) (hi j)) (cross : ∀ j : Fin n, G.Adj (hi j.castSucc) (lo j.succ))
    (t : Fin (n + 1)) : ∃ w : G.Walk (lo 0) (hi t),
      (∀ v ∈ w.support, ∃ j, v ∈ (p j).support) ∧
      ∀ e ∈ w.edges, (∃ j, e ∈ (p j).edges) ∨ ∃ j : Fin n, e = s(hi j.castSucc, lo j.succ) := by
  induction t using Fin.induction with
  | zero => exact ⟨p 0, fun _ hv => ⟨0, hv⟩, fun _ he => .inl ⟨0, he⟩⟩
  | succ j ih =>
    obtain ⟨w, hs, he⟩ := ih
    refine ⟨w.append (.cons (cross j) (p j.succ)), ?_, ?_⟩
    · intro v hv
      simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hv
      rcases hv with h | rfl | h
      · exact hs v h
      · exact ⟨j.castSucc, (p j.castSucc).end_mem_support⟩
      · exact ⟨j.succ, h⟩
    · intro e hm
      simp only [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons] at hm
      rcases hm with h | h | h
      · exact he e h
      · exact .inr ⟨j, h⟩
      · exact .inl ⟨j.succ, h⟩

variable {I : Type*} [Fintype V] {W S : Finset V} {k : ℕ} {R : Routers G W S k} {B : Bridges R}

private theorem row {a b : I → V} (D : Blueprint B a b) (L : Linked R (src D) (dst D)) (i : I) :
    ∃ w : G.Walk (a i) (b i), (∀ v ∈ w.support, ∃ t, v ∈ (L.walk ⟨i, t⟩).support) ∧
      ∀ e ∈ w.edges, (∃ t, e ∈ (L.walk ⟨i, t⟩).edges) ∨ ∃ j, e = edge D ⟨i, j⟩ := by
  have cross (j : Fin (D.steps i)) : G.Adj (dst D ⟨i, j.castSucc⟩) (src D ⟨i, j.succ⟩) := by
    simpa only [dst_castSucc, src_succ] using bridge_adj D i j
  obtain ⟨w, hs, he⟩ := stitch (lo := fun t => src D ⟨i, t⟩) (hi := fun t => dst D ⟨i, t⟩)
    (fun t => L.walk ⟨i, t⟩) cross (Fin.last _)
  refine ⟨w.copy (src_zero D i) (dst_last D i), ?_, ?_⟩
  · simpa only [Walk.support_copy] using hs
  · simpa only [Walk.edges_copy, dst_castSucc, src_succ, edge] using he

/-- Recover a family of complementary routes from the simultaneous linkage
of itinerary nodes. Joins and crossings cannot share an edge: only crossings
have both ends in the terminal set. -/
theorem assemble [Fintype I] (P : Requests B I) (D : Blueprint B P.a P.b)
    (L : Linked R (src D) (dst D)) : Nonempty (Returns G B.A P.a P.b) := by
  classical
  choose w hs he using row D L
  have free (p : Node D) {e} (hm : e ∈ (L.walk p).edges) : e ∉ B.avail := by
    obtain ⟨v, hv, hT⟩ := L.notTT p e hm
    exact fun h => hT (mem_sdiff.mp (avail_ends h v hv)).1
  refine ⟨⟨w, ?_, ?_, ?_⟩⟩
  · intro i v hv hA
    obtain ⟨t, ht⟩ := hs i v hv
    rcases L.insideCluster ⟨i, t⟩ v ht with h | h | hc
    · rcases (src_spec D i t).1 with h' | h'
      · exact .inl (h.trans h')
      · exact False.elim ((mem_sdiff.mp h').2 (h ▸ hA))
    · rcases (dst_spec D i t).1 with h' | h'
      · exact .inr (h.trans h')
      · exact False.elim ((mem_sdiff.mp h').2 (h ▸ hA))
    · have iso := R.isolated _ (R.label_mem _ (src_mem P D ⟨i, t⟩))
      exact False.elim (disjoint_left.mp iso hc (B.subT hA))
  · intro i e hm
    rcases he i e hm with ⟨t, ht⟩ | ⟨j, rfl⟩
    · obtain ⟨v, hv, hT⟩ := L.notTT ⟨i, t⟩ e ht
      exact ⟨v, hv, fun h => hT (B.subT h)⟩
    · have hx := Sym2.mem_mk_left (D.x i j) (D.y i j)
      exact ⟨_, hx, (mem_sdiff.mp (avail_ends (D.bridge i j) _ hx)).2⟩
  · intro i i' hii
    apply Finset.disjoint_left.mpr
    intro e hm hm'
    rcases he i e (List.mem_toFinset.mp hm) with ⟨t, ht⟩ | ⟨j, hj⟩ <;>
      rcases he i' e (List.mem_toFinset.mp hm') with ⟨t', ht'⟩ | ⟨j', hj'⟩
    · have hn : (⟨i, t⟩ : Node D) ≠ ⟨i', t'⟩ := fun h => hii (congrArg Sigma.fst h)
      exact disjoint_left.mp (L.disj _ _ hn) (List.mem_toFinset.mpr ht) (List.mem_toFinset.mpr ht')
    · exact free _ ht (hj'.symm ▸ D.bridge i' j')
    · exact free _ ht' (hj.symm ▸ D.bridge i j)
    · have h : (⟨i, j⟩ : Crossing D) = ⟨i', j'⟩ := D.unique (hj.symm.trans hj')
      exact hii (congrArg Sigma.fst h)

end EG.ReturnConstruction
