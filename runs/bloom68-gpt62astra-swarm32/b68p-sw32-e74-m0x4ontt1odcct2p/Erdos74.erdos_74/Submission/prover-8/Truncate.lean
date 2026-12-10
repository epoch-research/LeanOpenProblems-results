import FormalConjecturesUtil

namespace Erdos74.Disproof

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {E : Set (Sym2 V)} {C : Set V}

/-- From a vertex with a short walk to a center we still have such a walk after deleting
edges whose endpoints are centers: truncate immediately on reaching a center. -/
theorem truncate_walk_to_centers
    (he : ∀ ⦃x y : V⦄, s(x,y) ∈ E → x ∈ C)
    {x y : V} (p : G.Walk x y) (hy : y ∈ C) :
    ∃ z ∈ C, ∃ q : (G.deleteEdges E).Walk x z, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hy, .nil, le_rfl⟩
  | @cons a b c h p ih =>
    by_cases hab : s(a,b) ∈ E
    · exact ⟨a, he hab, .nil, Nat.zero_le _⟩
    · obtain ⟨z, hz, q, hq⟩ := ih hy
      exact ⟨z, hz, .cons (deleteEdges_adj.mpr ⟨h, hab⟩) q, Nat.succ_le_succ hq⟩

theorem truncate_walk_from_centers
    (he : ∀ ⦃x y : V⦄, s(x,y) ∈ E → x ∈ C)
    {x y : V} (p : G.Walk x y) (hx : x ∈ C) :
    ∃ z ∈ C, ∃ q : (G.deleteEdges E).Walk z y, q.length ≤ p.length := by
  obtain ⟨z, hz, q, hq⟩ := truncate_walk_to_centers he p.reverse hx
  exact ⟨z, hz, q.reverse, by simpa using hq⟩

end Erdos74.Disproof
