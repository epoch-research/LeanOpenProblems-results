import Submission.EG.Traces

/-! A maximum-cardinality even subgraph leaves at most `W.card` edges outside it.
We bound the remainder by counting the degree-parity signatures of its subsets. -/

namespace EG

open scoped symmDiff

private theorem even_card_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Even (s ∆ t).card ↔ (Even s.card ↔ Even t.card) := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
    ← Finset.card_sdiff_add_card_inter s t, ← Finset.card_sdiff_add_card_inter t s,
    Finset.inter_comm t s]
  simp only [Nat.even_add]
  tauto

private theorem even_nbr_symmDiff (W : Finset ℕ) (A B : Edges) (v : ℕ) :
    Even (nbr W (A ∆ B) v).card ↔ (Even (nbr W A v).card ↔ Even (nbr W B v).card) := by
  have hn : nbr W (A ∆ B) v = nbr W A v ∆ nbr W B v := by
    ext u
    simp only [nbr, Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hn, even_card_symmDiff]

/-- With more edges than vertices, two distinct edge subsets have the same
parities on `W`. Their symmetric difference is nonempty and even. -/
private theorem exists_even_subset {W : Finset ℕ} {R : Edges} (h : W.card < R.card) :
    ∃ C : Edges, C ⊆ R ∧ C.Nonempty ∧ EvenDeg W C := by
  let sig (A : Edges) := W.filter fun v => Even (nbr W A v).card
  have maps : Set.MapsTo sig R.powerset W.powerset := fun _ _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hc : W.powerset.card < R.powerset.card := by
    simpa only [Finset.card_powerset] using Nat.pow_lt_pow_right (by decide : 1 < 2) h
  obtain ⟨A, hA, B, hB, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc maps
  refine ⟨A ∆ B, Finset.symmDiff_subset_union.trans
    (Finset.union_subset (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB)),
    Finset.symmDiff_nonempty.mpr hne, ?_⟩
  intro v hv
  apply (even_nbr_symmDiff W A B v).mpr
  have hm : v ∈ sig A ↔ v ∈ sig B := by rw [heq]
  simpa only [sig, Finset.mem_filter, hv, true_and] using hm

/-- Removing at most `W.card` edges suffices to make all degrees on `W` even. -/
theorem parity_reduce {W : Finset ℕ} {E : Edges} (h : On W E) :
    ∃ F : Edges, F ⊆ E ∧ F.card ≤ W.card ∧ EvenDeg W (E \ F) := by
  classical
  let good := E.powerset.filter fun A => On W A ∧ EvenDeg W A
  obtain ⟨G, hG, hmax⟩ := good.exists_max_image Finset.card ⟨∅, by simp [good, On, EvenDeg, nbr]⟩
  have hGE : G ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hG).1
  have heG : EvenDeg W G := (Finset.mem_filter.mp hG).2.2
  refine ⟨E \ G, Finset.sdiff_subset, ?_, by rwa [Finset.sdiff_sdiff_eq_self hGE]⟩
  by_contra! hbig
  obtain ⟨C, hC, hn, heC⟩ := exists_even_subset hbig
  have hd : Disjoint G C := disjoint_sdiff_self_right.mono_right hC
  have heGC : EvenDeg W (G ∪ C) := by
    rw [← Finset.symmDiff_eq_union hd]
    intro v hv
    exact (even_nbr_symmDiff W G C v).mpr (iff_of_true (heG v hv) (heC v hv))
  have hsub : G ∪ C ⊆ E := Finset.union_subset hGE (hC.trans Finset.sdiff_subset)
  have hle := hmax (G ∪ C) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hsub, fun e he => h e (hsub he), heGC⟩)
  rw [Finset.card_union_of_disjoint hd] at hle
  have := Finset.card_pos.mpr hn
  omega

end EG
