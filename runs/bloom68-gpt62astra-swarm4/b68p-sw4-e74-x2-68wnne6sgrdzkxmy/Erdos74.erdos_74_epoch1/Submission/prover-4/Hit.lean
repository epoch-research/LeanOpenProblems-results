import Mathlib

/-! A finite branching witness for the absence of a small odd-walk transversal. -/

namespace E74Hit

open SimpleGraph

/-- Number of vertex places in the bounded search tree for a size-`k`
transversal of walks of length at most `R`. -/
def bound (R : ℕ) : ℕ → ℕ
  | 0 => R + 1
  | k + 1 => R + 1 + R * bound R k

/-- An obstruction to hitting all members of a bounded-rank set system with `k`
points has a small witness. The support of each member is recorded separately
from its set of eligible hitting points. -/
private theorem finite_witness {I E V : Type*} (edge : I → Finset E) (vert : I → Finset V)
    (R : ℕ) (he : ∀ t, (edge t).card ≤ R) (hv : ∀ t, (vert t).card ≤ R+1)
    (k : ℕ) (P : I → Prop)
    (nohit : ∀ D : Finset E, D.card ≤ k → ∃ t, P t ∧ Disjoint (edge t) D) :
    ∃ S : Finset V, S.card ≤ bound R k ∧ ∀ D : Finset E, D.card ≤ k →
      ∃ t, P t ∧ vert t ⊆ S ∧ Disjoint (edge t) D := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨t, ht, _⟩ := nohit ∅ (by simp)
    refine ⟨vert t, hv t, fun D hD => ?_⟩
    have h : D = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨t, ht, Finset.Subset.rfl, by simp [h]⟩
  | succ k ih =>
    obtain ⟨t, ht, _⟩ := nohit ∅ (by simp)
    have hbr (e : E) : ∃ T : Finset V, T.card ≤ bound R k ∧
        ∀ D : Finset E, D.card ≤ k →
          ∃ j, (P j ∧ e ∉ edge j) ∧ vert j ⊆ T ∧ Disjoint (edge j) D := by
      apply ih (fun j => P j ∧ e ∉ edge j)
      intro D hD
      obtain ⟨j, hj, hs⟩ := nohit (insert e D) ((Finset.card_insert_le e D).trans (by omega))
      obtain ⟨hj', hd⟩ := Finset.disjoint_insert_right.mp hs
      exact ⟨j, ⟨hj, hj'⟩, hd⟩
    choose T hcard hT using hbr
    refine ⟨vert t ∪ (edge t).biUnion T, ?_, fun D hD => ?_⟩
    · exact (Finset.card_union_le ..).trans (Nat.add_le_add (hv t)
        ((Finset.card_biUnion_le_card_mul (edge t) T _ (fun e _ => hcard e)).trans
          (Nat.mul_le_mul_right _ (he t))))
    · by_cases h : Disjoint (edge t) D
      · exact ⟨t, ht, Finset.subset_union_left, h⟩
      · obtain ⟨e, het, heD⟩ := Finset.not_disjoint_iff.mp h
        obtain ⟨j, ⟨hj, hej⟩, hsub, hd⟩ := hT e (D.erase e) (by
          rw [Finset.card_erase_of_mem heD]; omega)
        refine ⟨j, hj, ?_, ?_⟩
        · exact fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, het, hsub hx⟩)
        · simpa only [Finset.insert_erase heD] using (Finset.disjoint_insert_right.mpr ⟨hej, hd⟩)

private theorem even_of_proper_along {V : Type*} {G : SimpleGraph V} {a : V}
    (w : G.Walk a a) (c : V → Fin 2)
    (hc : ∀ {x y : V}, s(x,y) ∈ w.edges → c x ≠ c y) : Even w.length := by
  let H : SimpleGraph V := SimpleGraph.comap c (⊤ : SimpleGraph (Fin 2))
  have h2 : H.Colorable 2 := ⟨Coloring.mk c fun h => h⟩
  have hh (e : Sym2 V) : e ∈ w.edges → e ∈ H.edgeSet := by
    induction e using Sym2.inductionOn with
    | _ x y => exact fun he => hc he
  simpa only [Walk.length_transfer] using
    (two_colorable_iff_forall_loop_even.mp h2 a (w.transfer H hh))

/-- Small local edge bipartization implies a single small hitting set for all
short odd closed walks of `G`, even when `G` is infinite. -/
theorem hits_of_local {V : Type*} (G : SimpleGraph V) (R k : ℕ)
    (hlocal : ∀ S : Finset V, S.card ≤ bound R k → ∃ D : Finset (Sym2 V), D.card ≤ k ∧
      ∃ c : V → Fin 2, ∀ {x y : V}, x ∈ S → y ∈ S →
        (G.deleteEdges (D : Set (Sym2 V))).Adj x y → c x ≠ c y) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∀ a (w : (G.deleteEdges (D : Set (Sym2 V))).Walk a a),
      w.length ≤ R → Even w.length := by
  classical
  by_contra hn
  push Not at hn
  let I := {p : (a : V) × G.Walk a a // p.2.length ≤ R ∧ ¬ Even p.2.length}
  let edge (i : I) := i.val.2.edges.toFinset
  let vert (i : I) := i.val.2.support.toFinset
  have hedge (i : I) : (edge i).card ≤ R := i.val.2.edges.toFinset_card_le.trans
    (i.val.2.length_edges ▸ i.property.1)
  have hvert (i : I) : (vert i).card ≤ R+1 := i.val.2.support.toFinset_card_le.trans (by
    rw [Walk.length_support]; omega)
  have hav (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
      ∃ i : I, True ∧ Disjoint (edge i) D := by
    obtain ⟨a, p, hp, hodd⟩ := hn D hD
    let q := p.mapLe (G.deleteEdges_le (D : Set (Sym2 V)))
    have hlen : q.length = p.length := Walk.length_mapLe ..
    let i : I := ⟨⟨a, q⟩, hlen ▸ hp, hlen ▸ hodd⟩
    refine ⟨i, trivial, Finset.disjoint_left.mpr ?_⟩
    intro e he
    have hep : e ∈ p.edges := by simpa only [edge, i, List.mem_toFinset,
      q, Walk.edges_mapLe_eq_edges] using he
    exact fun h => ((G.edgeSet_deleteEdges _ ▸ p.edges_subset_edgeSet hep).2 h)
  obtain ⟨S, hcard, hS⟩ := finite_witness edge vert R hedge hvert k (fun _ => True) hav
  obtain ⟨D, hD, c, hc⟩ := hlocal S hcard
  obtain ⟨i, _, hiS, hiD⟩ := hS D hD
  apply i.property.2
  apply even_of_proper_along i.val.2 c
  intro x y he
  apply hc
  · exact hiS (List.mem_toFinset.mpr (i.val.2.fst_mem_support_of_mem_edges he))
  · exact hiS (List.mem_toFinset.mpr (i.val.2.snd_mem_support_of_mem_edges he))
  · exact deleteEdges_adj.mpr ⟨i.val.2.adj_of_mem_edges he,
      Finset.disjoint_left.mp hiD (List.mem_toFinset.mpr he)⟩

end E74Hit
