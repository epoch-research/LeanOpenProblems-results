import Mathlib

/-! Global disjoint packing, from `Research571/HubTransferPacking.lean`. -/
namespace HubTransfer571

/-- Sparsify a system of representative links with globally bounded token load.
This includes links with empty interior (as when k=1). -/
theorem thin_global {E V : Type*} [DecidableEq V] (S : Finset E)
    (f : E → Finset V) (width load : ℕ)
    (hwidth : ∀ e ∈ S, (f e).card ≤ width)
    (hload : ∀ v, (S.filter (fun e => v ∈ f e)).card ≤ load) :
    ∃ T : Finset E, T ⊆ S ∧ (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (f a) (f b)) ∧
      S.card ≤ T.card * (width * load + 1) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨x,hx⟩ := hS
      let C := (f x).biUnion (fun v => S.filter (fun e => v ∈ f e))
      let B := insert x C
      have hCS : C ⊆ S := by
        intro e he
        obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp hv).1
      have hBS : B ⊆ S := Finset.insert_subset hx hCS
      have hxB : x ∈ B := Finset.mem_insert_self _ _
      have hC : C.card ≤ width * load :=
        (Finset.card_biUnion_le_card_mul _ _ _ (fun v _ => hload v)).trans
          (Nat.mul_le_mul_right _ (hwidth _ hx))
      have hB : B.card ≤ width * load + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hC 1)
      have hxrest : x ∉ S \ B := fun h => (Finset.mem_sdiff.mp h).2 hxB
      have hlt : S \ B ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun h => hxrest (h.symm ▸ hx)⟩
      obtain ⟨T,hT,hdis,hsize⟩ := ih (S \ B) hlt
        (fun e he => hwidth e (Finset.sdiff_subset he))
        (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (hload v))
      have hnew : ∀ e ∈ T, Disjoint (f x) (f e) := by
        intro e he
        obtain ⟨heS,heB⟩ := Finset.mem_sdiff.mp (hT he)
        apply Finset.disjoint_left.mpr
        intro v hv hv'
        apply heB
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨heS,hv'⟩⟩)
      refine ⟨insert x T, Finset.insert_subset hx (hT.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hax | haT
        · subst a
          exact hnew b ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hab))
        · rcases Finset.mem_insert.mp hb with hbx | hbT
          · subst b
            exact (hnew a haT).symm
          · exact hdis a haT b hbT hab
      · have hcount := Finset.card_sdiff_add_card_eq_card hBS
        rw [Finset.card_insert_of_notMem (fun h => hxrest (hT h)), Nat.add_mul, Nat.one_mul]
        omega
    · have h : S = ∅ := by simpa using hS
      subst S
      exact ⟨∅, by simp, by simp, by simp⟩

end HubTransfer571
