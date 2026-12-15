import Mathlib

/-!
# Exact isolated-vertex reduction and bipartite double-cover bounds

This file is independent of `Submission.Spec`. Copies are non-induced.  It
checks the elementary finite facts used in `RectangularJoin713.md`; it does
not claim the rationality conclusion for a general forbidden graph.
-/

open SimpleGraph Finset

namespace Erdos713Rectangular

universe u v

/-- In a host large enough to accommodate every vertex of `H`, a copy of the
induced graph on its non-isolated vertices extends to a copy of all of `H`.
This also covers the empty forbidden graph and empty host. -/
theorem contained_of_induce_support_contained
    {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V)
    (hcard : Fintype.card U ≤ Fintype.card V)
    (hcopy : (H.induce H.support) ⊑ G) : H ⊑ G := by
  classical
  obtain ⟨f⟩ := hcopy
  let s : Finset U := H.support.toFinset
  let g : U → V := fun a =>
    if ha : a ∈ H.support then f ⟨a, ha⟩ else
      Classical.choice (Fintype.card_pos_iff.mp
        (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨a⟩) hcard))
  have hg_support (a : U) (ha : a ∈ H.support) : g a = f ⟨a, ha⟩ := by
    simp [g, ha]
  have hgs : Set.InjOn g s := by
    intro a ha b hb hab
    have ha' : a ∈ H.support := by simpa [s] using ha
    have hb' : b ∈ H.support := by simpa [s] using hb
    have hab' : f ⟨a, ha'⟩ = f ⟨b, hb'⟩ := by
      simpa only [hg_support a ha', hg_support b hb'] using hab
    exact congrArg Subtype.val (f.injective hab')
  have hsub : s.image g ⊆ (Finset.univ : Finset V) := Finset.subset_univ _
  have hsmall : (s.image g).card ≤ Fintype.card U :=
    (Finset.card_image_le.trans (Finset.card_le_univ s))
  have hbig : Fintype.card U ≤ (Finset.univ : Finset V).card := by
    simpa using hcard
  obtain ⟨t, hst, _htu, htcard⟩ :=
    Finset.exists_subsuperset_card_eq hsub hsmall hbig
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq htcard.symm hst hgs
  let hom : H →g G := ⟨fun a => (e a : V), by
    intro a b hab
    have ha : a ∈ H.support := hab.mem_support_left
    have hb : b ∈ H.support := hab.mem_support_right
    have hae : (e a : V) = f ⟨a, ha⟩ := by
      rw [he a (by simpa [s] using ha), hg_support a ha]
    have hbe : (e b : V) = f ⟨b, hb⟩ := by
      rw [he b (by simpa [s] using hb), hg_support b hb]
    change G.Adj (e a : V) (e b : V)
    rw [hae, hbe]
    exact f.toHom.map_adj hab⟩
  have hinj : Function.Injective hom := by
    intro a b hab
    apply e.injective
    exact Subtype.ext hab
  exact ⟨⟨hom, hinj⟩⟩

/-- For sufficiently large arbitrary hosts, deleting all isolated vertices of
    the forbidden graph does not change the freeness predicate. -/
theorem free_iff_induce_support_free
    {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V)
    (hcard : Fintype.card U ≤ Fintype.card V) :
    H.Free G ↔ (H.induce H.support).Free G := by
  constructor
  · intro hfree hcopy
    exact hfree (contained_of_induce_support_contained H G hcard hcopy)
  · intro hfree hcopy
    exact hfree ((SimpleGraph.Embedding.induce (G := H) H.support).isContained.trans hcopy)

/-- Maximum edges in an `H`-free bipartite host with the two given part sizes.
    Copies of `H` are ordinary and are not constrained to one orientation. -/
noncomputable def rectangularNumber (m n : ℕ) {U : Type u}
    (H : SimpleGraph U) : ℕ :=
  open Classical in
  Finset.sup {G : SimpleGraph (Fin m ⊕ Fin n) |
    G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧ H.Free G} (#·.edgeFinset)

/-- A rectangular host is a special ordinary host. -/
theorem rectangularNumber_le_extremalNumber
    {U : Type u} (H : SimpleGraph U) (m n : ℕ) :
    rectangularNumber m n H ≤ extremalNumber (m + n) H := by
  classical
  unfold rectangularNumber
  refine Finset.sup_le ?_
  intro G hG
  have hfree : H.Free G := (Finset.mem_filter.mp hG).2.2
  have hb := card_edgeFinset_le_extremalNumber hfree
  simpa only [Fintype.card_sum, Fintype.card_fin] using hb

/-- The exact isolated-vertex reduction also holds for rectangular hosts,
    without assuming anything about the part sizes individually. -/
theorem rectangularNumber_eq_induce_support_of_card_le
    {U : Type u} [Fintype U] (H : SimpleGraph U) (m n : ℕ)
    (hcard : Fintype.card U ≤ m + n) :
    rectangularNumber m n H = rectangularNumber m n (H.induce H.support) := by
  classical
  unfold rectangularNumber
  congr 1
  ext G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hGcard : Fintype.card U ≤ Fintype.card (Fin m ⊕ Fin n) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using hcard
  exact and_congr_right fun _ => free_iff_induce_support_free H G hGcard

/-- Mathlib's complete-bipartite Zarankiewicz function has the same uncolored
    definition as the general rectangular number. -/
theorem rectangularNumber_completeBipartite (m n s t : ℕ) :
    rectangularNumber m n (completeBipartiteGraph (Fin s) (Fin t)) =
      zarankiewicz m n s t := rfl

/-- Replacing the forbidden graph by an isomorphic graph preserves the
    rectangular extremal number. -/
theorem rectangularNumber_congr_forbidden
    {U : Type u} {W : Type v} {H : SimpleGraph U} {K : SimpleGraph W}
    (e : H ≃g K) (m n : ℕ) : rectangularNumber m n H = rectangularNumber m n K := by
  classical
  unfold rectangularNumber
  congr 1
  ext G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => free_congr_left e


/-- Swapping the host parts leaves the uncolored rectangular problem
    unchanged, even when the forbidden graph is disconnected. -/
theorem rectangularNumber_symm {U : Type u} (H : SimpleGraph U) (m n : ℕ) :
    rectangularNumber m n H = rectangularNumber n m H := by
  classical
  have hdir (a b : ℕ) : rectangularNumber a b H ≤ rectangularNumber b a H := by
    unfold rectangularNumber
    refine Finset.sup_le ?_
    intro G hG
    have hc := (Finset.mem_filter.mp hG).2
    let e : Fin a ⊕ Fin b ≃ Fin b ⊕ Fin a := Equiv.sumComm _ _
    have hmap : G.map e.toEmbedding ≤ completeBipartiteGraph (Fin b) (Fin a) := by
      rw [map_le_iff_le_comap]
      intro x y hxy
      have hcross := hc.1 hxy
      cases x <;> cases y <;> simp_all [e, completeBipartiteGraph]
    have hfree : H.Free (G.map e.toEmbedding) :=
      (free_congr_right (Iso.map e G)).mp hc.2
    have hmem : G.map e.toEmbedding ∈
        (Finset.univ.filter fun G' : SimpleGraph (Fin b ⊕ Fin a) =>
          G' ≤ completeBipartiteGraph (Fin b) (Fin a) ∧ H.Free G') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmap, hfree⟩
    have hle := @Finset.le_sup _ _ _ _ _ (#·.edgeFinset) (G.map e.toEmbedding) hmem
    have hedge : (G.map e.toEmbedding).edgeFinset.card = G.edgeFinset.card := by
      simpa only [Function.Embedding.coeFn_mk] using (Iso.map e G).card_edgeFinset_eq.symm
    convert hle using 1
    simp_rw [← Fintype.card_coe, mem_edgeFinset] at hedge ⊢
    exact hedge.symm
  exact le_antisymm (hdir m n) (hdir n m)

/-- Thus the ordinary extremal numbers agree exactly after the original
    forbidden order; no asymptotic, connectedness, or bipartiteness is needed. -/
theorem extremalNumber_eq_induce_support_of_card_le
    {U : Type u} [Fintype U] (H : SimpleGraph U) (n : ℕ)
    (hcard : Fintype.card U ≤ n) :
    extremalNumber n H = extremalNumber n (H.induce H.support) := by
  classical
  apply le_antisymm
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    have hfree' : (H.induce H.support).Free G :=
      (free_iff_induce_support_free H G (by simpa using hcard)).mp hfree
    simpa using card_edgeFinset_le_extremalNumber hfree'
  · exact (SimpleGraph.Embedding.induce (G := H) H.support).isContained.extremalNumber_le

/-- Existing mathlib double-cover bound, specialized to the unresolved
    `K₄,₄` case.  Its Zarankiewicz definition forbids an ordinary, uncolored
    `K₄,₄` copy. -/
theorem K44_balanced_double_cover_lower (n : ℕ) :
    2 * extremalNumber n (completeBipartiteGraph (Fin 4) (Fin 4)) ≤
      zarankiewicz n n 4 4 := by
  exact two_mul_extremalNumber_le_zarankiewicz_symm
    (α := Fin 4) (β := Fin 4) (by simp) (by simp)

/-- The reverse-side universal bound for the same balanced rectangle. -/
theorem K44_balanced_host_upper (n : ℕ) :
    zarankiewicz n n 4 4 ≤
      extremalNumber (n + n) (completeBipartiteGraph (Fin 4) (Fin 4)) := by
  exact zarankiewicz_le_extremalNumber
    (α := Fin 4) (β := Fin 4) (by simp) (by simp)

/-- The complete-bipartite double-cover lower bound remains valid when any
    number of isolated vertices are added to the forbidden graph. -/
theorem balanced_double_cover_lower_of_complete_support
    {U : Type u} [Fintype U] (H : SimpleGraph U) (s t n : ℕ)
    (hs : 0 < s) (ht : 0 < t) (hcard : Fintype.card U ≤ n)
    (hcore : (H.induce H.support) ≃g completeBipartiteGraph (Fin s) (Fin t)) :
    2 * extremalNumber n H ≤ rectangularNumber n n H := by
  classical
  let : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hcard' : Fintype.card U ≤ n + n := by omega
  rw [extremalNumber_eq_induce_support_of_card_le H n hcard,
    extremalNumber_congr_right hcore,
    rectangularNumber_eq_induce_support_of_card_le H n n hcard',
    rectangularNumber_congr_forbidden hcore,
    rectangularNumber_completeBipartite]
  exact two_mul_extremalNumber_le_zarankiewicz_symm
    (α := Fin s) (β := Fin t) (by simp) (by simp)

end Erdos713Rectangular

#print axioms Erdos713Rectangular.contained_of_induce_support_contained
#print axioms Erdos713Rectangular.free_iff_induce_support_free
#print axioms Erdos713Rectangular.rectangularNumber_le_extremalNumber
#print axioms Erdos713Rectangular.rectangularNumber_eq_induce_support_of_card_le
#print axioms Erdos713Rectangular.rectangularNumber_completeBipartite
#print axioms Erdos713Rectangular.rectangularNumber_congr_forbidden
#print axioms Erdos713Rectangular.rectangularNumber_symm
#print axioms Erdos713Rectangular.extremalNumber_eq_induce_support_of_card_le
#print axioms Erdos713Rectangular.K44_balanced_double_cover_lower
#print axioms Erdos713Rectangular.K44_balanced_host_upper
#print axioms Erdos713Rectangular.balanced_double_cover_lower_of_complete_support
