import Submission.EG184.Defs

/-! # Transporting cuts and expansion to an induced vertex type -/

namespace EG184

variable {V : Type*}

/-- Forgetting the subtype on both shores preserves the number of oriented incidences. -/
theorem cut_induce_eq_map (G : SimpleGraph V) (P : Finset V) (a b : Finset P) :
    cut (G.induce (P : Set V)) a b =
      cut G (a.map (Function.Embedding.subtype (· ∈ P))) (b.map (Function.Embedding.subtype (· ∈ P))) := by
  classical
  rw [cut, cut, ← Finset.prodMap_map_product, Finset.filter_map, Finset.card_map]
  rfl

/-- Expansion inside `P` is exactly expansion on the full induced vertex type.
No finiteness assumption on the ambient `V` is needed. -/
theorem expOn_induce_iff (G : SimpleGraph V) (P : Finset V) {h : ℝ} :
    ExpOn G P h ↔ ExpOn (G.induce (P : Set V)) Finset.univ h := by
  classical
  -- Use the same equality decision on subtype shores as in the definition of `ExpOn`.
  let : DecidableEq P := Classical.decEq P
  let i : P ↪ V := Function.Embedding.subtype (· ∈ P)
  have htop : Finset.univ.map i = P := Finset.attach_map_val
  have hdiff (t : Finset P) : (Finset.univ \ t).map i = P \ t.map i := by
    rw [Finset.map_sdiff, htop]
  constructor
  · intro he t _
    have ht := he (t.map i) (fun _ hx ↦ Finset.property_of_mem_map_subtype t hx)
    rwa [← hdiff, Finset.card_map, Finset.card_map, ← cut_induce_eq_map] at ht
  · intro he a ha
    let t := a.subtype (· ∈ P)
    have ht : t.map i = a := Finset.subtype_map_of_mem (fun _ hx ↦ ha hx)
    rw [← ht, ← hdiff, Finset.card_map, Finset.card_map, ← cut_induce_eq_map]
    exact he t (Finset.subset_univ _)

end EG184
