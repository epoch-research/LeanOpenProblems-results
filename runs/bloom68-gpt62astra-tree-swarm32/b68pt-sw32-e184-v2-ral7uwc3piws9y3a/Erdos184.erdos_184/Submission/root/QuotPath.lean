import FormalConjecturesUtil

/-! # A path in the cluster quotient, with actual crossing-edge witnesses -/

namespace EG184
open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {x y : V}

/-- Quotient graph spanned by edges of one walk, forgetting movements inside a cluster. -/
def clusterGraph (p : G.Walk x y) (c : V → I) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ u v, s(u,v) ∈ p.edgeSet ∧ c u = i ∧ c v = j
  symm := ⟨by
    rintro i j ⟨h, u,v,he,hu,hv⟩
    exact ⟨h.symm, v,u, Sym2.eq_swap ▸ he, hv,hu⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

private theorem reach_via_quotient (K : SimpleGraph I) (c : V → I) (p : G.Walk x y)
    (h : ∀ {u v}, s(u,v) ∈ p.edgeSet → c u ≠ c v → K.Adj (c u) (c v)) :
    K.Reachable (c x) (c y) := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
    have htail : K.Reachable (c v) (c w) := ih (fun he => h (by simp only [Walk.edgeSet_cons]; exact Set.mem_insert_of_mem _ he))
    by_cases hc : c u = c v
    · exact hc ▸ htail
    · exact (h (by simp [Walk.edgeSet_cons]) hc).reachable.trans htail

theorem clusterGraph_reachable (p : G.Walk x y) (c : V → I) :
    (clusterGraph p c).Reachable (c x) (c y) :=
  reach_via_quotient _ c p (fun {u v} he h => ⟨h, u,v,he,rfl,rfl⟩)

/-- A simple quotient path; its edge at index `i` has an actual crossing edge as supplied by
`clusterPath_step`, and no unordered cluster pair is used twice by `pathStepKey_injective`. -/
noncomputable def clusterPath (p : G.Walk x y) (c : V → I) : (clusterGraph p c).Path (c x) (c y) :=
  Classical.choice <| (clusterGraph_reachable p c).elim_path fun q => ⟨q⟩

theorem clusterPath_step (p : G.Walk x y) (c : V → I) (i : Fin (clusterPath p c).val.length) :
    ∃ u v, s(u,v) ∈ p.edgeSet ∧ c u = (clusterPath p c).val.getVert i ∧
        c v = (clusterPath p c).val.getVert (i.val+1) :=
  ((clusterPath p c).val.adj_getVert_succ i.isLt).2

/-- In any simple path the unordered pairs of clusters of consecutive vertices are distinct. -/
theorem pathStepKey_injective {i j : I} {K : SimpleGraph I} (q : K.Path i j) :
    Function.Injective (fun l : Fin q.val.length => s(q.val.getVert l, q.val.getVert (l.val+1))) := by
  intro a b hab
  have ha : a.val < q.val.edges.length := by simpa using a.isLt
  have hb : b.val < q.val.edges.length := by simpa using b.isLt
  exact Fin.ext <| q.property.isTrail.edges_nodup.getElem_inj_iff.mp
    ((Walk.getElem_edges ha).trans (hab.trans (Walk.getElem_edges hb).symm))

end EG184
