import FormalConjecturesUtil

/-! # Bipartiteness of small vertex sets with no short odd closed walks -/

open SimpleGraph

namespace Erdos74

/-- A finite graph with no odd closed walk shorter than twice its order is bipartite:
use parity of distance to a chosen representative in each connected component. -/
private theorem small_bipartite_of_oddWalk_bound {W : Type*} [Fintype W]
    (H : SimpleGraph W) (h : ∀ x (p : H.Walk x x), p.length < 2 * Fintype.card W →
      ¬ Odd p.length) : H.IsBipartite := by
  classical
  let root (x : W) : W := Quot.out (H.connectedComponentMk x)
  have hr (x : W) : H.Reachable (root x) x :=
    ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk x))
  use fun x => (⟨H.dist (root x) x % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  intro x y hxy hc
  have hroot : root x = root y :=
    congrArg (fun c : H.ConnectedComponent => Quot.out c)
      (ConnectedComponent.connectedComponentMk_eq_of_adj hxy)
  have hval : H.dist (root x) x % 2 = H.dist (root y) y % 2 := congrArg Fin.val hc
  rw [← hroot] at hval
  obtain ⟨p, hp, hdistp⟩ := (hr x).exists_path_of_dist
  obtain ⟨q, hq, hdistq⟩ := ((hr x).trans hxy.reachable).exists_path_of_dist
  let l := (p.concat hxy).append q.reverse
  have hl : l.length = p.length + 1 + q.length := by simp [l]
  have hp' := hp.length_lt
  have hq' := hq.length_lt
  apply h (root x) l (by omega)
  exact Nat.odd_iff.mpr (by omega)

/-- In a stratum where the shortest odd rooted walk has length at least `r`,
a set of at most `r/2` vertices induces a bipartite graph. -/
theorem bipartite_small_stratum {V : Type*} (G : SimpleGraph V) (S : Set V)
    (C : Finset V) (r : ℕ)
    (hshort : ∀ v ∈ S, ∀ p : G.Walk v v, p.length < r → ¬ Odd p.length)
    (hcard : 2 * C.card ≤ r) : (G.induce (S ∩ (C : Set V))).IsBipartite := by
  classical
  let T := S ∩ (C : Set V)
  have hT : T.Finite := C.finite_toSet.subset Set.inter_subset_right
  let : Fintype T := hT.fintype
  let j : T → C := fun x => ⟨x.1, x.2.2⟩
  have hj : Function.Injective j := fun x y hxy => Subtype.ext (congrArg (fun z : C => z.val) hxy)
  have hTC : Fintype.card T ≤ C.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective j hj
  change (G.induce T).IsBipartite
  apply small_bipartite_of_oddWalk_bound
  intro x p hp
  let q : G.Walk x.1 x.1 := p.map (Embedding.induce T).toHom
  have hq : q.length = p.length := Walk.length_map _ _
  have hp' : q.length < r := by rw [hq]; omega
  intro ho
  apply hshort x.1 x.2.1 q hp'
  rwa [hq]

end Erdos74
