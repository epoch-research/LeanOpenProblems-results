import FormalConjecturesUtil

/-! Finite labels for the anchored-graph heavy case. -/

namespace Erdos571.CK
open Finset Function
open scoped Classical

/-- Label all old vertices in a common grid part, retaining an extra helper vertex.
One can then use just the labels of left-hand old vertices. -/
lemma exists_left_labels (U : Type*) [Fintype U] {V : Type*} (A : Finset V)
    (hc : Fintype.card U + 1 ≤ A.card) :
    ∃ (f : U ↪ V) (a : V), a ∈ A ∧ a ∉ Set.range f ∧ ∀ i, f i ∈ A := by
  classical
  obtain ⟨a,ha⟩ : A.Nonempty := card_pos.mp (by omega)
  have h' : Fintype.card U ≤ (A.erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨f,hf⟩ := Embedding.exists_of_card_le_finset h'
  refine ⟨f,a,ha,fun ⟨i,hi⟩ => ?_,fun i => (mem_erase.mp (hf (Set.mem_range_self i))).2⟩
  exact (mem_erase.mp (hf (Set.mem_range_self i))).1 hi

noncomputable def portBlock {U V : Type*} [Fintype U] (z a : V) (f : U ↪ V) : Finset V :=
  insert z (insert a (univ.map f))

@[simp] lemma left_mem_portBlock {U V : Type*} [Fintype U] (z a : V) (f : U ↪ V) (i : U) :
    f i ∈ portBlock z a f := by classical simp [portBlock]
@[simp] lemma pivot_mem_portBlock {U V : Type*} [Fintype U] (z a : V) (f : U ↪ V) :
    z ∈ portBlock z a f := by classical simp [portBlock]
@[simp] lemma helper_mem_portBlock {U V : Type*} [Fintype U] (z a : V) (f : U ↪ V) :
    a ∈ portBlock z a f := by classical simp [portBlock]
lemma card_portBlock_le {U V : Type*} [Fintype U] (z a : V) (f : U ↪ V) :
    (portBlock z a f).card ≤ Fintype.card U + 2 := by
  classical
  have h1 := card_insert_le a (univ.map f)
  have h2 := card_insert_le z (insert a (univ.map f))
  simp only [card_map, card_univ] at h1
  change (insert z (insert a (univ.map f))).card ≤ _
  omega

end Erdos571.CK
