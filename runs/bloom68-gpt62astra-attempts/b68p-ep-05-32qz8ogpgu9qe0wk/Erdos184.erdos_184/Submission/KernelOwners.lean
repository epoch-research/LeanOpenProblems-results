import Submission.KernelRoot

/-! Jobs belonging to different owners use disjoint sets of tail ends. -/
namespace EG184.Kernel
open Finset

/-- Carry out the private-arm closures, recording the matched tails and the
virtual partner of each, as witnessed in the *input* graph `E`. -/
theorem spend_roots (endp : EndPaths ℕ) (E : ES) (T P : Block) (o : ℕ → ℕ) (hs : Simple E)
    (hTP : Disjoint T P) (ho : ∀ t ∈ T, o t ∈ P ∧ s(t,o t) ∈ E)
    (hinc : ∀ t v, s(t,v) ∈ E → t ∉ P → t ∈ T ∧ v ∈ P) :
    ∃ (Z : Block) (g : ℕ → ℕ) (R : ES), Z ⊆ T ∧
      (∀ t ∈ Z, g t ∈ P.erase (o t) ∧ s(t,g t) ∈ E) ∧
      (∀ t ∈ Z, ∀ u ∈ Z, o t = o u → g t = g u → t = u) ∧
      Strip E R (4*T.card) ∧ verts R ⊆ P ∪ Z := by
  classical
  let ts (r : ℕ) := T.filter (o · = r)
  have hjob (r : ℕ) : Nonempty (RootJob E (ts r) P r) := by
    by_cases hr : r ∈ P
    · exact root_job endp E (ts r) P r hs hr (hTP.mono_left (filter_subset ..)) (by
        intro t ht; obtain ⟨hT,rfl⟩ := mem_filter.mp ht; exact (ho t hT).2)
    · have he : ts r = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro t ht; obtain ⟨hT,he⟩ := mem_filter.mp ht; exact hr (he ▸ (ho t hT).1))
      rw [he]; exact ⟨⟨∅,fun _ => 0,∅,le_rfl,by simp,by simp,empty_subset _,by simpa using Pay.zero,by simp⟩⟩
  let job (r : ℕ) := (hjob r).some
  let Z := T.filter (fun t => t ∈ (job (o t)).used)
  let g (t : ℕ) := (job (o t)).partner t
  let C := P.biUnion fun r => (job r).paid
  have hin : C ⊆ E := biUnion_subset.mpr fun r _ => (job r).inside.trans cross_sub
  have hpair : (P : Set ℕ).PairwiseDisjoint fun r => (job r).paid := by
    intro r _ r' _ hne
    have hd : Disjoint (ts r) (ts r') := Finset.disjoint_left.mpr fun t ht ht' =>
      hne ((mem_filter.mp ht).2.symm.trans (mem_filter.mp ht').2)
    exact (cross_disjoint hd (hTP.mono_left (filter_subset ..))).mono (job r).inside (job r').inside
  have hsum : (∑ r ∈ P, (ts r).card) = T.card := (card_eq_sum_card_fiberwise (fun t ht => (ho t ht).1)).symm
  have hpay : Pay C (4*T.card) := by
    rw [← hsum, mul_sum]; exact Pay.biUnion (fun r _ => (job r).pay) hpair
  refine ⟨Z,g,E \ C,filter_subset ..,?_,?_,⟨sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self hin]; exact hpay⟩,?_⟩
  · intro t ht; exact (job (o t)).matched _ (mem_filter.mp ht).2
  · intro t ht u hu hor hg
    have ht' := (mem_filter.mp ht).2
    have hu' := (mem_filter.mp hu).2
    change (job (o t)).partner t = (job (o u)).partner u at hg
    rw [hor] at ht' hg
    exact (job (o u)).unique ht' hu' hg
  · have outside {t v} (he : s(t,v) ∈ E \ C) (h : t ∉ P) : t ∈ Z := by
      obtain ⟨heE,hc⟩ := mem_sdiff.mp he
      obtain ⟨ht,hv⟩ := hinc _ _ heE h
      by_contra hh
      have hu : t ∉ (job (o t)).used := fun hm => hh (mem_filter.mpr ⟨ht,hm⟩)
      have hown : t ∈ ts (o t) := mem_filter.mpr ⟨ht,rfl⟩
      exact hc (mem_biUnion.mpr ⟨o t,(ho _ ht).1,(job _).cover t (mem_sdiff.mpr ⟨hown,hu⟩) v hv heE⟩)
    intro x hx; obtain ⟨e,he,hx⟩ := mem_verts.mp hx
    by_cases h : x ∈ P
    · exact mem_union_left _ h
    · apply mem_union_right; revert he hx
      induction e using Sym2.ind with | _ a b =>
        intro he hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact outside he h
        · exact outside (swap_mem.mp he) h

end EG184.Kernel
