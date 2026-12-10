import Submission.Router

/-! A maximum packing is maximal, so its conflict neighborhoods cover the family. -/

noncomputable section
open scoped Classical
open Finset
namespace Erdos571.LightRoute

/-- Retain distinct links and distinct entries within each private slot. An
ordered layering will ensure that entries in *different* slots never agree. -/
theorem pack {E B V : Type} [DecidableEq B] [DecidableEq V] {k L : ℕ} (P : Finset E) (link : E → B) (mid : E → Fin k → V)
    (he : ∀ t ∈ P, (P.filter fun p => link p = link t).card ≤ L)
    (hm : ∀ t ∈ P, ∀ i, (P.filter fun p => mid p i = mid t i).card ≤ L^2) :
    ∃ T ⊆ P, Set.InjOn link T ∧ (∀ i, Set.InjOn (fun p => mid p i) T) ∧
      P.card ≤ (L + k*L^2) * T.card := by
  let ok (T : Finset E) := Set.InjOn link T ∧ ∀ i, Set.InjOn (fun p => mid p i) T
  let candidates := P.powerset.filter ok
  obtain ⟨T,hT,hmax⟩ := candidates.exists_max_image card ⟨∅, by simp [candidates, ok]⟩
  obtain ⟨hsub, hinj, hslot⟩ := mem_filter.mp hT
  have hTP := mem_powerset.mp hsub
  let hits (t : E) (i : Fin k) := P.filter fun p => mid p i = mid t i
  let block (t : E) := (P.filter fun p => link p = link t) ∪ univ.biUnion (hits t)
  have cost (t : E) (ht : t ∈ T) : (block t).card ≤ L + k*L^2 := by
    apply (card_union_le ..).trans (Nat.add_le_add (he t (hTP ht)) ?_)
    simpa only [card_univ, Fintype.card_fin] using
      card_biUnion_le_card_mul univ (hits t) (L^2) (fun i _ => hm t (hTP ht) i)
  refine ⟨T, hTP, hinj, hslot, ?_⟩
  suffices cover : P ⊆ T.biUnion block by
    exact (card_le_card cover).trans ((card_biUnion_le_card_mul T block _ cost).trans_eq (mul_comm ..))
  intro p hp
  by_contra hmiss
  have miss {t} (ht : t ∈ T) : p ∉ block t := fun h => hmiss (mem_biUnion.mpr ⟨t,ht,h⟩)
  have fresh : link p ∉ link '' (T : Set E) := by
    rintro ⟨t,ht,htp⟩
    exact miss ht (mem_union_left _ (mem_filter.mpr ⟨hp,htp.symm⟩))
  have hpt : p ∉ T := fun ht => fresh ⟨p,ht,rfl⟩
  have hnew : insert p T ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hTP), ?_⟩
    simp only [ok, coe_insert, Set.injOn_insert (show p ∉ (T : Set E) from hpt)]
    refine ⟨⟨hinj,fresh⟩, fun i => ⟨hslot i, ?_⟩⟩
    rintro ⟨t,ht,htp⟩
    exact miss ht (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hp,htp.symm⟩⟩))
  have h := hmax _ hnew
  simp [card_insert_of_notMem hpt] at h

end Erdos571.LightRoute
