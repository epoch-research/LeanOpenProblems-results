import Submission.GaugeTerminal

/-! # Universe-independent transport on actual finite gauge rosters -/

namespace Erdos104.GaugeTerminal
open Finset
universe u v

private lemma mem_map_equiv {I J : Type*} (f : I ≃ J) (s : Finset I) (j : J) :
    j ∈ s.map f.toEmbedding ↔ f.symm j ∈ s := by
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    simpa using hi
  · intro h
    exact Finset.mem_map.mpr ⟨_,h,f.apply_symm_apply j⟩

/-- Same numerical quota even when the field and the site roster occupy unrelated universes. -/
theorem produce_any (d R : ℕ) (hd : 0 < d) : ∃ m : ℕ, 0 < m ∧
    ∀ {F : Type u} {I : Type v} [Field F] [CharZero F] [Fintype I] {z w : I → F} {h : F → ℤ} {H : ℤ},
      (r : GaugeRow z w h d m R H) → HeightCut.Rules h → Function.Injective z →
      Function.Injective w → m ≤ Fintype.card I →
      ∃ c : Fin 4 → F, c≠0 ∧ (Fintype.card I)^2 ≤ m*(PairedFront.hits r.pairs z w c).card := by
  classical
  obtain ⟨m,hm,bound⟩ := produce.{u} d R hd
  refine ⟨m,hm,?_⟩
  intro F I _ _ _ z w h H r rh hz hw hn
  let J := ULift.{u} (Fin (Fintype.card I))
  let e : I ≃ J := (Fintype.equivFin I).trans Equiv.ulift.symm
  let f := e.prodCongr e
  let E := r.pairs.map f.toEmbedding
  let φ (s : E) : r.pairs := ⟨f.symm s.val,(mem_map_equiv f r.pairs s.val).mp s.prop⟩
  have hcJ : Fintype.card J = Fintype.card I := Fintype.card_congr e.symm
  let S : GaugeRow (z ∘ e.symm) (w ∘ e.symm) h d m R H :=
    ⟨E,by simpa [hcJ,E] using r.dense, r.gamma ∘ e.symm, r.ratio ∘ φ,
      fun s ↦ r.law (φ s), fun s ↦ r.low (φ s), fun s ↦ r.high (φ s)⟩
  obtain ⟨c,hc,hh⟩ := bound S rh (hz.comp e.symm.injective) (hw.comp e.symm.injective) (hn.trans hcJ.ge)
  have hmap : PairedFront.hits S.pairs (z ∘ e.symm) (w ∘ e.symm) c =
      (PairedFront.hits r.pairs z w c).map f.toEmbedding := by
    ext s
    rw [mem_map_equiv]
    simp only [PairedFront.hits,Finset.mem_filter,Function.comp_apply]
    exact and_congr_left' (mem_map_equiv f r.pairs s)
  exact ⟨c,hc,by simpa only [hcJ,hmap,Finset.card_map] using hh⟩

end Erdos104.GaugeTerminal
