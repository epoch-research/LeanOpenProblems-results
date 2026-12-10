import FormalConjecturesUtil

/-! Bounded certificates for failure to hit the short odd closed walks. -/

open SimpleGraph

namespace Erdos74

/-- Size of a witness tree obtained by branching on the edges of one walk. -/
def hitBound (L : ℕ) : ℕ → ℕ
  | 0 => L + 1
  | k+1 => L + 1 + L * hitBound L k

/-- If every `k`-tuple of edges misses an obstruction, then this is already witnessed
by obstructions inside a bounded number of vertices. Here `P` restricts which
obstructions are allowed, `edges` gives the choices for hitting each one, and `verts`
records the cost of putting it inside a witness subgraph. -/
private theorem smallWitness {I A V : Type*} (edges : I → Finset A) (verts : I → Finset V)
    (L : ℕ) (he : ∀ i, (edges i).card ≤ L) (hv : ∀ i, (verts i).card ≤ L + 1)
    (k : ℕ) (P : I → Prop)
    (h : ∀ D : Finset A, D.card ≤ k → ∃ i, P i ∧ ∀ e ∈ edges i, e ∉ D) :
    ∃ S : Finset V, S.card ≤ hitBound L k ∧ ∀ D : Finset A, D.card ≤ k →
        ∃ i, P i ∧ (∀ e ∈ edges i, e ∉ D) ∧ verts i ⊆ S := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨i, hi, -⟩ := h ∅ (by simp)
    refine ⟨verts i, hv i, ?_⟩
    intro D hD
    have := Finset.card_eq_zero.mp (by omega : D.card = 0)
    subst D
    exact ⟨i, hi, by simp, Finset.Subset.rfl⟩
  | succ k ih =>
    obtain ⟨i, hi, -⟩ := h ∅ (by simp)
    have hbranch (e : A) : ∀ D : Finset A, D.card ≤ k →
        ∃ j, (P j ∧ e ∉ edges j) ∧ ∀ a ∈ edges j, a ∉ D := by
      intro D hD
      obtain ⟨j, hj, hm⟩ := h (insert e D) ((Finset.card_insert_le _ _).trans (by omega))
      refine ⟨j, ⟨hj, fun he ↦ hm e he (Finset.mem_insert_self ..)⟩, ?_⟩
      exact fun a ha h' ↦ hm a ha <| Finset.mem_insert_of_mem h'
    choose S hs hS using fun e : A ↦ ih _ (hbranch e)
    refine ⟨verts i ∪ (edges i).biUnion S, ?_, ?_⟩
    · calc
        _ ≤ (verts i).card + ((edges i).biUnion S).card := Finset.card_union_le ..
        _ ≤ L + 1 + ((edges i).card * hitBound L k) := Nat.add_le_add (hv _) <|
          Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ hs a)
        _ ≤ hitBound L (k+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (he i)) _
    · intro D hD
      by_cases hroot : ∀ e ∈ edges i, e ∉ D
      · exact ⟨i, hi, hroot, Finset.subset_union_left⟩
      push Not at hroot
      obtain ⟨e, hei, heD⟩ := hroot
      have hcard := Finset.card_erase_add_one heD
      obtain ⟨j, ⟨hj, hej⟩, havoid, hsub⟩ := hS e (D.erase e) (by omega)
      refine ⟨j, hj, ?_, ?_⟩
      · intro a ha hmem
        exact havoid a ha (Finset.mem_erase.mpr ⟨fun heq ↦ hej (heq ▸ ha), hmem⟩)
      · exact fun v hmem ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, hei, hsub hmem⟩)

theorem hitShort {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ S : Finset V, S.card ≤ hitBound L k →
        ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∀ (v : V) (w : (G.deleteEdges (D : Set (Sym2 V))).Walk v v),
          (∀ z ∈ w.support, z ∈ S) → Even w.length) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ∀ (v : V) (w : (G.deleteEdges (D : Set (Sym2 V))).Walk v v),
          w.length ≤ L → Even w.length := by
  classical
  by_contra hn
  let I := Σ v : V, {w : G.Walk v v // w.length ≤ L ∧ ¬ Even w.length}
  let edges : I → Finset (Sym2 V) := fun i ↦ i.2.val.edges.toFinset
  let verts : I → Finset V := fun i ↦ i.2.val.support.toFinset
  have he (i : I) : (edges i).card ≤ L := by
    exact i.2.val.edges.toFinset_card_le.trans (i.2.val.length_edges ▸ i.2.property.1)
  have hv (i : I) : (verts i).card ≤ L + 1 := by
    exact i.2.val.support.toFinset_card_le.trans (i.2.val.length_support ▸ Nat.add_le_add_right i.2.property.1 1)
  have hmiss (D : Finset (Sym2 V)) (hD : D.card ≤ k) :
      ∃ i : I, True ∧ ∀ e ∈ edges i, e ∉ D := by
    have hb : ¬ ∀ (v : V) (w : (G.deleteEdges (D : Set (Sym2 V))).Walk v v),
          w.length ≤ L → Even w.length := fun h' ↦ hn ⟨D, hD, h'⟩
    simp only [not_forall] at hb
    obtain ⟨v, w, hw, ho⟩ := hb
    let q := w.mapLe (G.deleteEdges_le D)
    have hq : q.length = w.length := Walk.length_mapLe _ _
    have heq : q.edges = w.edges := Walk.edges_mapLe_eq_edges _ _
    refine ⟨⟨v, q, hq ▸ hw, hq ▸ ho⟩, trivial, ?_⟩
    intro e he
    change e ∈ q.edges.toFinset at he
    rw [List.mem_toFinset, heq] at he
    have := w.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at this
    exact this.2
  obtain ⟨S, hs, hS⟩ := smallWitness edges verts L he hv k (fun _ ↦ True) hmiss
  obtain ⟨D, hD, hw⟩ := h S hs
  obtain ⟨⟨v, ⟨w, hl, ho⟩⟩, -, havoid, hsub⟩ := hS D hD
  have hp : ∀ e, e ∈ w.edges → e ∉ (D : Set (Sym2 V)) := fun e he ↦ havoid e (List.mem_toFinset.mpr he)
  let p := w.toDeleteEdges (D : Set (Sym2 V)) hp
  have hsp : p.support = w.support := Walk.support_transfer _ _
  have hle : p.length = w.length := Walk.length_transfer _ _
  exact ho (hle ▸ hw v p (fun z hz ↦ hsub (List.mem_toFinset.mpr (hsp ▸ hz))))

end Erdos74
