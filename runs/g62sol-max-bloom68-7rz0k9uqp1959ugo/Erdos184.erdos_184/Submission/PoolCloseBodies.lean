import Submission.Paths
import Submission.PoolSpokes
import Submission.RoutingLoads
import Submission.DFSCore

/-!
# Body graphs and assignment of endpoint spokes

Reserve the graph inside the union of the two pools, and both spoke graphs.
Every remaining edge misses one pool. Use distinct certified spokes at the
at most two endpoint occurrences of each vertex in its body path partition.
-/

namespace Erdos184.PoolClose

open SimpleGraph Pool Routing

variable {V I J : Type*}

/-- Reserving the union of the pools and any additional edges leaves two
edge-disjoint bodies, each supported off the corresponding pool. -/
theorem exists_body_split [DecidableEq V] {G S : SimpleGraph V} {s W₀ W₁ : Finset V}
    (hG : On G s) (h : Disjoint W₀ W₁) :
    ∃ H₀ H₁ : SimpleGraph V, H₀ ⊔ H₁ = G \ (DFS.restrict G (W₀ ∪ W₁) ⊔ S) ∧
      Disjoint H₀ H₁ ∧ On H₀ (s \ W₀) ∧ On H₁ (s \ W₁) := by
  let D := G \ (DFS.restrict G (W₀ ∪ W₁) ⊔ S)
  let H := DFS.restrict D (s \ W₀)
  have hH : H ≤ D := fun _ _ ha ↦ ha.1
  refine ⟨H, D \ H, ?_, disjoint_sdiff_self_right, fun _ _ ha ↦ ha.2, ?_⟩
  · rw [sup_comm, sdiff_sup_cancel hH]
  · have hv {v w : V} (ha : D.Adj v w) (hW : v ∈ W₁) : H.Adj v w := by
      obtain ⟨hvs, hws⟩ := hG ha.1
      have hv₀ : v ∉ W₀ := fun hv ↦ Finset.disjoint_left.mp h hv hW
      have hw₀ : w ∉ W₀ := fun hw ↦ ha.2 (Or.inl ⟨ha.1, Finset.mem_union_right _ hW,
        Finset.mem_union_left _ hw⟩)
      exact ⟨ha, Finset.mem_sdiff.mpr ⟨hvs, hv₀⟩, Finset.mem_sdiff.mpr ⟨hws, hw₀⟩⟩
    intro v w ha
    obtain ⟨hvs, hws⟩ := hG ha.1.1
    exact ⟨Finset.mem_sdiff.mpr ⟨hvs, fun hm ↦ ha.2 (hv ha.1 hm)⟩,
      Finset.mem_sdiff.mpr ⟨hws, fun hm ↦ ha.2 (hv ha.1.symm hm).symm⟩⟩

/-- The bounded-endpoint path partition on a finite support. The ambient
vertex type need not be finite. -/
theorem exists_supported_paths {H : SimpleGraph V} {S : Finset V} (hH : On H S) :
    ∃ (k : ℕ) (P : Fin k → Paths.Piece H), k ≤ S.card ∧
      (∀ j v, v ∈ (P j).walk.support → v ∈ S) ∧
      (∀ e ∈ H.edgeSet, ∃! j, e ∈ (P j).walk.edgeSet) ∧
      ∀ v, Paths.endpointCount P v ≤ 2 := by
  classical
  obtain ⟨k, Q, hk, he, hend⟩ := Paths.exists_path_partition (H.induce (S : Set V))
  let f : H.induce (S : Set V) →g H := (SimpleGraph.Embedding.induce (S : Set V)).toHom
  have hfinj : Function.Injective f := Subtype.val_injective
  let P (j : Fin k) : Paths.Piece H :=
    ⟨(Q j).start.val, (Q j).finish.val, (Q j).walk.map f, (Q j).simple.map hfinj,
      fun h ↦ (Q j).ne (Subtype.ext h)⟩
  have hep (j : Fin k) (b : Bool) : (P j).endpoint b = ((Q j).endpoint b).val := by
    cases b <;> rfl
  refine ⟨k, P, hk.trans_eq (Fintype.card_coe S), ?_, ?_, ?_⟩
  · intro j v hv
    change v ∈ ((Q j).walk.map f).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact u.property
  · intro e heG
    obtain ⟨⟨a, b⟩, rfl⟩ := e.exists_rep
    obtain ⟨ha, hb⟩ := hH (H.mem_edgeSet.mp heG)
    let e' : Sym2 (S : Set V) := s(⟨a, ha⟩, ⟨b, hb⟩)
    have he' : e' ∈ (H.induce (S : Set V)).edgeSet := heG
    have iff' (j : Fin k) : s(a, b) ∈ (P j).walk.edgeSet ↔ e' ∈ (Q j).walk.edgeSet := by
      change Sym2.map f e' ∈ ((Q j).walk.map f).edgeSet ↔ _
      rw [Walk.edgeSet_map]
      exact (Sym2.map.injective hfinj).mem_set_image
    obtain ⟨j, hj, hj'⟩ := he e' he'
    exact ⟨j, (iff' j).mpr hj, fun l hl ↦ hj' l ((iff' l).mp hl)⟩
  · intro v
    rw [Paths.endpointCount_eq_card]
    by_cases hv : v ∈ S
    · have h := hend ⟨v, hv⟩
      rw [Paths.endpointCount_eq_card] at h
      simpa only [hep, Subtype.ext_iff] using h
    · have hzero : (Finset.univ.filter (fun t : Fin k × Bool ↦ (P t.1).endpoint t.2 = v)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro t _ ht
        exact hv ((hep t.1 t.2).symm.trans ht ▸ ((Q t.1).endpoint t.2).property)
      rw [hzero, Finset.card_empty]
      decide

/-- Give distinct spoke slots to different endpoint occurrences of the
same vertex. -/
theorem exists_endpoint_slots [Fintype J] {H : SimpleGraph V} (P : J → Paths.Piece H)
    (h : ∀ v, Paths.endpointCount P v ≤ 2) :
    ∃ a : J × Bool → Bool, Function.Injective (fun t : J × Bool ↦ ((P t.1).endpoint t.2, a t)) := by
  classical
  let ep (t : J × Bool) := (P t.1).endpoint t.2
  have hcard (v : V) : Fintype.card {t : J × Bool // ep t = v} ≤ Fintype.card Bool := by
    rw [Fintype.card_subtype, Fintype.card_bool, ← Paths.endpointCount_eq_card]
    exact h v
  let emb (v : V) : {t : J × Bool // ep t = v} ↪ Bool :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (hcard v))
  let a (t : J × Bool) : Bool := emb (ep t) ⟨t, rfl⟩
  have ha (t : J × Bool) (v : V) (h : ep t = v) : a t = emb v ⟨t, h⟩ := by subst v; rfl
  refine ⟨a, fun t u htu ↦ ?_⟩
  have he : ep t = ep u := congrArg Prod.fst htu
  have hs : a t = a u := congrArg Prod.snd htu
  rw [ha t (ep u) he, ha u (ep u) rfl] at hs
  exact congrArg Subtype.val ((emb _).injective hs)

/-- Assigning distinct slots never uses more destinations than the complete
spoke assignment does. -/
theorem endpointLoad_slots_le_spokeLoad [DecidableEq V] [Fintype J]
    {ep : J × Bool → V} {a : J × Bool → Bool} {U : Finset V} {dest : V → Bool → V}
    (hU : ∀ t, ep t ∈ U) (ha : Function.Injective (fun t : J × Bool ↦ (ep t, a t))) (w : V) :
    endpointLoad Finset.univ (fun j ↦ dest (ep (j, false)) (a (j, false)))
      (fun j ↦ dest (ep (j, true)) (a (j, true))) w ≤ spokeLoad U dest w := by
  classical
  let S := Finset.univ.filter (fun t : J × Bool ↦ dest (ep t) (a t) = w)
  let D := (U ×ˢ Finset.univ).filter (fun t : V × Bool ↦ dest t.1 t.2 = w)
  have hS : S.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun t : J × Bool ↦ (ep t, a t)) _ ha.injOn
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU t, Finset.mem_univ _⟩,
      (Finset.mem_filter.mp ht).2⟩
  have hs : S.card = endpointLoad Finset.univ (fun j ↦ dest (ep (j, false)) (a (j, false)))
      (fun j ↦ dest (ep (j, true)) (a (j, true))) w := by
    simp only [S, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, endpointLoad, eq_comm, add_comm]
  have hd : D.card = spokeLoad U dest w := by
    simp only [D, Finset.card_filter, Finset.sum_product, Fintype.sum_bool, spokeLoad, add_comm]
  exact hs ▸ hd ▸ hS

end Erdos184.PoolClose
