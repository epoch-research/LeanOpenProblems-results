import Submission.NonFano.GadgetLayout

/-! # A 1000-rich uniform wiring contains the gadget

Even if we block all 138 sample slots (including the unused ones) and
reserve five different neighbors for *every* demand, the common-neighbor
lists have ample room. No separation assumption is needed here.
-/

namespace NonFano.Gadget
open StarTest SignalLayout Finset ThickUI.Aux

private noncomputable def demandIndex : Demand ≃ Fin 115 := Fintype.equivFinOfCardEq (by decide)

/-- Pad the size-four lists to five while packing, then restrict back to the
actual private vertices. -/
private noncomputable def padded : Priv ↪ Fin 115 × Fin 5 where
  toFun q := (demandIndex q.1, Fin.castLE (size_le_five q.1) q.2)
  inj' := by
    rintro ⟨d,j⟩ ⟨e,k⟩ h
    obtain rfl : d = e := demandIndex.injective (congrArg Prod.fst h)
    exact congrArg (Sigma.mk d) ((Fin.castLE_inj (hmn := size_le_five d)).mp (congrArg Prod.snd h))

theorem noGroupWire_of_free {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hf : graph.Free G) : NoGroupWire 23 4 1000 G := by
  rintro X ⟨w⟩
  let fixed := univ.map w.vertex
  let S (i : Fin 115) := neighbors G w.sample (demandIndex.symm i)
  have hS (i : Fin 115) : 1000 ≤ (S i).card := w.rich _ _ _
  let good (i : Fin 115) (e : Fin 5 → V) := ∀ k, e k ∈ S i
  obtain ⟨u, huv, hu⟩ := pack_indexed 115 fixed good (by
    intro i used hlim
    have hlim' : used.card ≤ 713 := by simpa [fixed] using hlim
    have room := le_card_sdiff used (S i)
    obtain ⟨e, he⟩ := pick_from (ι := Fin 5) (S i \ used) (by
      rw [Fintype.card_fin]; have := hS i; omega)
    exact ⟨e, fun k => (mem_sdiff.mp (he k)).2, fun k => (mem_sdiff.mp (he k)).1⟩)
  apply hf (copy_of_packed w.sample w.injective w.incident (padded.trans u) ?_ ?_)
  · intro p q h
    exact huv (padded q) (h ▸ mem_map_of_mem w.vertex (mem_univ p))
  · rintro ⟨d,j⟩
    change u (demandIndex d, Fin.castLE (size_le_five d) j) ∈ neighbors G w.sample d
    simpa only [S, Equiv.symm_apply_apply] using hu (demandIndex d) (Fin.castLE (size_le_five d) j)

end NonFano.Gadget
