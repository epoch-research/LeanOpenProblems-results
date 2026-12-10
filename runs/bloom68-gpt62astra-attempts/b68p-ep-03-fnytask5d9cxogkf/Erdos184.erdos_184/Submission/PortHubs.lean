import Submission.PortSpokes

/-! A circuit finder for a multigraph specified by two hub maps, with no simplicity
assumption on those maps. In a minimal overfull hub set, Hall gives distinct outgoing
edges. A periodic orbit then gives the desired loop, parallel pair, or longer circuit. -/
namespace EG.Port
open Finset
variable {I V X : Type*}

/-- Choose distinct incident segments at all hubs of a nonempty subsystem. Both ports of
each chosen segment stay in the subsystem. -/
theorem hub_representatives [DecidableEq I] [DecidableEq V] (L R : I → V)
    (H : Finset V) (A : Finset I) (hon : ∀ i ∈ A, L i ∈ H ∧ R i ∈ H) (hd : H.card < A.card) :
    ∃ K ⊆ H, K.Nonempty ∧ ∃ pick : ↥K → I, Function.Injective pick ∧
      ∀ x, pick x ∈ A ∧ L (pick x) ∈ K ∧ R (pick x) ∈ K ∧ ((x:V) = L (pick x) ∨ (x:V) = R (pick x)) := by
  classical
  induction H using Finset.strongInductionOn generalizing A with
  | _ H ih =>
    let inside := fun (K : Finset V) => A.filter (fun i => L i ∈ K ∧ R i ∈ K)
    by_cases small : ∃ K ⊂ H, K.card < (inside K).card
    · obtain ⟨K,hK,h⟩ := small
      obtain ⟨B,hB,hne,p,hinj,hp⟩ := ih K hK (inside K) (fun _ hi => (mem_filter.mp hi).2) h
      exact ⟨B,hB.trans hK.subset,hne,p,hinj,fun x => ⟨(mem_filter.mp (hp x).1).1,(hp x).2⟩⟩
    let N := fun x : ↥H => A.filter (fun i => (x:V) = L i ∨ (x:V) = R i)
    have hall (Y : Finset ↥H) : Y.card ≤ (Y.biUnion N).card := by
      rcases Y.eq_empty_or_nonempty with rfl|hne
      · simp
      let B := Y.image Subtype.val
      have hB : B ⊆ H := by rintro v hv; obtain ⟨x,_,rfl⟩ := mem_image.mp hv; exact x.2
      have hcard : B.card = Y.card := card_image_of_injective _ Subtype.val_injective
      let K := H\B
      have hK : K ⊂ H := by
        obtain ⟨x,hx⟩ := hne
        exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨x,x.2,fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ hx)⟩
      have bnd : (inside K).card ≤ K.card := le_of_not_gt (fun h => small ⟨K,hK,h⟩)
      have sub : A \ Y.biUnion N ⊆ inside K := by
        intro i hi
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        have notB (v : V) (hv : v = L i ∨ v = R i) : v ∉ B := by
          intro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
          exact hn (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hi,hv⟩⟩)
        exact mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨(hon i hi).1,notB _ (.inl rfl)⟩,
          mem_sdiff.mpr ⟨(hon i hi).2,notB _ (.inr rfl)⟩⟩
      have hc₁ := (card_le_card sub).trans bnd
      have hc₂ := card_sdiff_add_card_eq_card (show Y.biUnion N ⊆ A from
        biUnion_subset_iff_forall_subset.mpr (fun _ _ => filter_subset ..))
      have hc₃ : K.card + B.card = H.card := card_sdiff_add_card_eq_card hB
      omega
    obtain ⟨p,hp,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
    exact ⟨H,Subset.rfl,⟨L i,(hon i hi).1⟩,p,hp,fun x => ⟨(mem_filter.mp (hN x)).1,(hon _ (mem_filter.mp (hN x)).1).1,
      (hon _ (mem_filter.mp (hN x)).1).2,(mem_filter.mp (hN x)).2⟩⟩

/-- A cyclic sequence with no repeated start vertices, for an arbitrary endofunction on a
nonempty finite type (no permutation assumption). -/
theorem orbit [Finite X] (f : X → X) (x₀ : X) :
    ∃ (p : ℕ → X) (n : ℕ), 0 < n ∧ p n = p 0 ∧ (∀ k, p (k+1) = f (p k)) ∧ Set.InjOn p (Set.Iio n) := by
  open Function in
  have point (i j : ℕ) (hlt : i < j) (he : f^[i] x₀ = f^[j] x₀) :
      ∃ x, x ∈ Function.periodicPts f := by
    refine ⟨f^[i] x₀,Function.mk_mem_periodicPts (tsub_pos_of_lt hlt) ?_⟩
    change f^[j-i] (f^[i] x₀) = f^[i] x₀
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hlt.le,he]
  obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] x₀)
  obtain ⟨x,hx⟩ := (lt_or_gt_of_ne hn).elim (fun h => point i j h he) (fun h => point j i h he.symm)
  refine ⟨fun k => f^[k] x,Function.minimalPeriod f x,Function.minimalPeriod_pos_of_mem_periodicPts hx,
    Function.isPeriodicPt_minimalPeriod f x,fun k => Function.iterate_succ_apply' f k x,Function.iterate_injOn_Iio_minimalPeriod⟩

end EG.Port
