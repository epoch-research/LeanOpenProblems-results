import FormalConjecturesUtil

/-! Finite minimum-degree pruning with an explicit edge-loss bound. -/

namespace Erdos571
namespace Regularization

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Removing a vertex from an induced graph is the same as erasing it from the vertex set. -/
def induceEraseIso (G : SimpleGraph V) (S : Finset V) (v : V) (hv : v ∈ S) :
    (G.induce (S : Set V)).induce ({(⟨v, hv⟩ : (S : Set V))}ᶜ) ≃g
      G.induce (S.erase v : Set V) where
  toFun x := ⟨x.1.1, by
    simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨x.1.2, ?_⟩
    intro h
    apply x.2
    exact Subtype.ext h⟩
  invFun y := ⟨⟨y.1, (mem_erase.mp y.2).2⟩, by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    exact (mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma card_induce_erase_add_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (hv : v ∈ S) :
    (G.induce (S.erase v : Set V)).edgeFinset.card +
        (G.induce (S : Set V)).degree ⟨v, hv⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  classical
  rw [← (induceEraseIso G S v hv).card_edgeFinset_eq]
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (degree_le_card_edgeFinset _ _)

/-- There is an induced subgraph of minimum degree at least `d`, with at most `d` edges
lost per removed vertex.  The empty graph is allowed when all edges can be discarded. -/
lemma exists_dense_core (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∃ S : Finset V,
      (∀ v : (S : Set V), d ≤ (G.induce (S : Set V)).degree v) ∧
      G.edgeFinset.card ≤ (G.induce (S : Set V)).edgeFinset.card +
        d * (Fintype.card V - S.card) := by
  classical
  let score : Finset V → ℤ := fun S =>
    ((G.induce (S : Set V)).edgeFinset.card : ℤ) - d * (S.card : ℤ)
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) score
    (by simp)
  have hmax : ∀ T : Finset V, score T ≤ score S := by
    intro T
    exact hS T (mem_univ _)
  refine ⟨S, ?_, ?_⟩
  · intro v
    have h := hmax (S.erase v.1)
    have he := card_induce_erase_add_degree G S v.1 v.2
    have hc : (S.erase v.1).card + 1 = S.card := by
      rw [card_erase_of_mem v.2]
      have := card_pos.mpr ⟨v.1, v.2⟩
      omega
    dsimp [score] at h
    have he' : ((G.induce (S.erase v.1 : Set V)).edgeFinset.card : ℤ) +
        (G.induce (S : Set V)).degree v = (G.induce (S : Set V)).edgeFinset.card := by
      exact_mod_cast he
    have hc' : ((S.erase v.1).card : ℤ) + 1 = S.card := by exact_mod_cast hc
    have hd : (d : ℤ) ≤ (G.induce (S : Set V)).degree v := by nlinarith
    exact_mod_cast hd
  · have h := hmax Finset.univ
    have he : (G.induce (Finset.univ : Finset V)).edgeFinset.card = G.edgeFinset.card := by
      let e : G.induce (Finset.univ : Finset V) ≃g G :=
        { toFun := Subtype.val
          invFun := fun v => ⟨v, mem_univ v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact e.card_edgeFinset_eq
    have hcard : S.card ≤ Fintype.card V := card_le_univ S
    dsimp [score] at h
    rw [he] at h
    have h' : (G.edgeFinset.card : ℤ) ≤
        (G.induce (S : Set V)).edgeFinset.card + d * ((Fintype.card V : ℤ) - S.card) := by
      linarith
    exact_mod_cast h'

end Regularization
end Erdos571

