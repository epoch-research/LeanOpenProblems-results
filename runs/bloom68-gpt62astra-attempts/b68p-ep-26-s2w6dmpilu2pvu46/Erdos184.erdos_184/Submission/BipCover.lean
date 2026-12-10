import Submission.OrderTour
import Submission.SplitTour

/-! A bipartite graph on `S` admits a partition into at most `2 * S.card`
cycles and singleton edges. -/

namespace EG

open scoped symmDiff

/-- The odd-degree vertices of an edge set, with neighborhoods taken in `S`. -/
private def oddVerts (S : VS) (F : ES) : VS :=
  S.filter fun x => Odd (nb F S x).card

private lemma card_symmDiff_mod_two {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card % 2 = (s.card + t.card) % 2 := by
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at ht
  have hd : Disjoint (s \ t) (t \ s) := Finset.sdiff_disjoint.mono_right Finset.sdiff_subset
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  omega

/-- Symmetric difference adds degree parities. -/
private lemma oddVerts_symmDiff (S : VS) (F G : ES) :
    oddVerts S (F ∆ G) = oddVerts S F ∆ oddVerts S G := by
  ext x
  have hn : nb (F ∆ G) S x = nb F S x ∆ nb G S x := by
    ext y
    simp only [nb, Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  simp only [oddVerts, Finset.mem_filter, Finset.mem_symmDiff, hn, Nat.odd_iff,
    card_symmDiff_mod_two]
  by_cases hx : x ∈ S <;> simp [hx]
  omega

/-- More edges than vertices force two edge subsets with the same odd vertices.
Their symmetric difference is a nonempty subset with no odd vertex. -/
private lemma evenSubset (S : VS) (F : ES) (hlt : S.card < F.card) :
    ∃ T ⊆ F, T.Nonempty ∧ oddVerts S T = ⊥ := by
  have hc : S.powerset.card < F.powerset.card := by
    simpa only [Finset.card_powerset] using Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
  have hm : Set.MapsTo (oddVerts S) (↑F.powerset) (↑S.powerset) :=
    fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  obtain ⟨U, hU, V, hV, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  refine ⟨U ∆ V, Finset.symmDiff_subset_union.trans ?_, Finset.symmDiff_nonempty.mpr hne, ?_⟩
  · exact Finset.union_subset (Finset.mem_powerset.mp hU) (Finset.mem_powerset.mp hV)
  · rw [oddVerts_symmDiff, heq, symmDiff_self]

/-- A smallest subset with the same degree parities as `E` has at most `S.card`
edges: deleting a nonempty even subset would contradict minimality. -/
private lemma smallCorrection (E : ES) (S : VS) :
    ∃ F ⊆ E, F.card ≤ S.card ∧ ∀ x ∈ S, Even (nb (E \ F) S x).card := by
  classical
  let candidates := E.powerset.filter fun F => oddVerts S F = oddVerts S E
  have hE : E ∈ candidates := by simp [candidates]
  obtain ⟨F, hF, least⟩ := candidates.exists_min_image Finset.card ⟨E, hE⟩
  obtain ⟨hFE, hpar⟩ := Finset.mem_filter.mp hF
  have hsub := Finset.mem_powerset.mp hFE
  refine ⟨F, hsub, ?_, ?_⟩
  · by_contra! hlarge
    obtain ⟨T, hTF, hne, hzero⟩ := evenSubset S F hlarge
    have hsmaller : F \ T ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hsub), ?_⟩
      rw [← symmDiff_of_ge (show T ≤ F from hTF), oddVerts_symmDiff, hzero, symmDiff_bot]
      exact hpar
    have hmin := least _ hsmaller
    have hsum := Finset.card_sdiff_add_card_eq_card hTF
    have hpos := Finset.card_pos.mpr hne
    omega
  · have heven : oddVerts S (E \ F) = ∅ := by
      rw [← symmDiff_of_ge (show F ≤ E from hsub), oddVerts_symmDiff]
      exact Finset.symmDiff_eq_empty.mpr hpar.symm
    simpa only [oddVerts, Finset.filter_eq_empty_iff, Nat.not_odd_iff_even] using heven

/-- Covers on a pairwise edge-disjoint family combine with additive cost. -/
private lemma cover_biUnion {α : Type*} {F : Finset α} {g : α → ES} {k : α → ℕ}
    (hd : (F : Set α).PairwiseDisjoint g) (hc : ∀ i ∈ F, Cov (g i) (k i)) :
    Cov (F.biUnion g) (∑ i ∈ F, k i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using Cov.empty
  | @insert a F ha ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem (s := (F : Set α)) ha] at hd
    rw [Finset.forall_mem_insert] at hc
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact hc.1.union (ih hd.1 hc.2) ((Finset.disjoint_biUnion_right ..).mpr hd.2)

private lemma evenCover {E : ES} {S A : VS} (h : On E S)
    (hb : ∀ e ∈ E, e.1 ∈ A ↔ e.2 ∉ A) (hev : ∀ x ∈ S, Even (nb E S x).card) :
    Cov E S.card := by
  obtain ⟨W, hp, ht, hk⟩ := orderTours h hev
  have hc (w) (hw : w ∈ W) : Cov (we w) (drops w) :=
    (splitTour h hb (ht w hw) (hp.subset hw)).mono (Nat.sub_le _ _)
  rw [← hp.2]
  exact (cover_biUnion hp.1 hc).mono hk

/-- An edge partition of a bipartite graph into at most twice as many cycles and
singleton edges as there are vertices. -/
theorem bipCover {E : ES} {S A : VS} (h : On E S)
    (hb : ∀ e ∈ E, (e.1 ∈ A) ↔ (e.2 ∉ A)) : Cov E (2 * S.card) := by
  obtain ⟨F, hFE, hsize, hev⟩ := smallCorrection E S
  have hB : On (E \ F) S := h.mono Finset.sdiff_subset (by rfl)
  have hc := evenCover hB (fun e he => hb e (Finset.sdiff_subset he)) hev
  have hu := hc.union (Cov.singles F) Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hFE] at hu
  exact hu.mono (by omega)

end EG
