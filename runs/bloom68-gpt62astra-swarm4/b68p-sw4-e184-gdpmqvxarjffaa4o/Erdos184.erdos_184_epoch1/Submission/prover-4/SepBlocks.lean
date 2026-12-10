import Submission.SepDefs

/-! # Connected blocks of a finite vertex set -/

namespace EG184.Sep

open SimpleGraph

/-- The components of the graph restricted to `T` cover `T` and are closed under
adjacency within `T`. -/
theorem exists_blocks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (T : Finset V) :
    ∃ D : Finset (Finset V),
      (∀ B ∈ D, B ⊆ T ∧ ConnIn G B ∧ ∀ x ∈ B, ∀ y ∈ T, G.Adj x y → y ∈ B) ∧
      (∀ x ∈ T, ∃ B ∈ D, x ∈ B) := by
  classical
  let block (a : V) := T.filter fun z => ∃ p : G.Walk a z, ∀ t ∈ p.support, t ∈ T
  have hmem {a z : V} : z ∈ block a ↔ z ∈ T ∧ ∃ p : G.Walk a z, ∀ t ∈ p.support, t ∈ T :=
    Finset.mem_filter
  -- Every vertex of a witnessing walk is itself reached by a prefix of that walk.
  have hin {a x : V} (p : G.Walk a x) (hp : ∀ t ∈ p.support, t ∈ T) :
      ∀ t ∈ p.support, t ∈ block a := by
    intro t ht
    exact hmem.mpr ⟨hp t ht, p.takeUntil t ht,
      fun z hz => hp z (p.support_takeUntil_subset_support ht hz)⟩
  refine ⟨T.image block, ?_, ?_⟩
  · intro B hB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
    refine ⟨fun _ hx => (hmem.mp hx).1, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨p, hp⟩ := (hmem.mp hx).2
      obtain ⟨q, hq⟩ := (hmem.mp hy).2
      refine ⟨p.reverse.append q, ?_⟩
      intro t ht
      simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at ht
      exact ht.elim (hin p hp t) (hin q hq t)
    · intro x hx y hy hxy
      obtain ⟨p, hp⟩ := (hmem.mp hx).2
      refine hmem.mpr ⟨hy, p.concat hxy, ?_⟩
      intro z hz
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hp z hz
      · exact hy
  · intro x hx
    refine ⟨block x, Finset.mem_image_of_mem block hx, hmem.mpr ⟨hx, Walk.nil, ?_⟩⟩
    simpa using hx

/-- If the union has weight at least `r` but every member has weight less than `r`,
a subfamily already has union of weight between `r` and `2 * r`. -/
theorem exists_medium_union {V : Type*} [DecidableEq V] (D : Finset (Finset V))
    (w : Finset V) (r : ℕ) (hr : 0 < r) (ht : r ≤ ((D.biUnion id) ∩ w).card)
    (hl : ∀ b ∈ D, (b ∩ w).card < r) :
    ∃ E ⊆ D, r ≤ ((E.biUnion id) ∩ w).card ∧ ((E.biUnion id) ∩ w).card ≤ 2*r := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have : r ≤ 0 := by simpa using ht
    omega
  | insert b D _ ih =>
    by_cases hD : r ≤ ((D.biUnion id) ∩ w).card
    · obtain ⟨E, hE, hmed⟩ := ih hD (fun a ha => hl a (Finset.mem_insert_of_mem ha))
      exact ⟨E, hE.trans (Finset.subset_insert _ _), hmed⟩
    · refine ⟨insert b D, fun _ hx => hx, ht, ?_⟩
      rw [Finset.biUnion_insert, id_eq, Finset.union_inter_distrib_right]
      have hb := hl b (Finset.mem_insert_self b D)
      have hsum := Finset.card_union_le (b ∩ w) ((D.biUnion id) ∩ w)
      omega

/-- A nonempty adjacency-closed block left after erasing `u` from a connected set
has a neighbor of `u`. -/
theorem exists_port {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C B : Finset V) (u : V) (hc : ConnIn G C) (hu : u ∈ C) (hb : B.Nonempty)
    (hs : B ⊆ C.erase u) (hclosed : ∀ x ∈ B, ∀ y ∈ C.erase u, G.Adj x y → y ∈ B) :
    ∃ x ∈ B, G.Adj x u := by
  classical
  obtain ⟨b, hb⟩ := hb
  obtain ⟨p, hp⟩ := hc b (Finset.mem_of_mem_erase (hs hb)) u hu
  have huB : u ∉ B := fun h => Finset.notMem_erase _ _ (hs h)
  obtain ⟨d, hd, hdB, hdB'⟩ := p.exists_boundary_dart (B : Set V) hb huB
  have hsnd : d.snd ∈ C :=
    hp _ ((Walk.mem_darts_iff_fst_snd_infix_support.mp hd).subset (by simp))
  have hdu : d.snd = u := by
    by_contra h
    exact hdB' (hclosed _ hdB _ (Finset.mem_erase.mpr ⟨h, hsnd⟩) d.adj)
  exact ⟨d.fst, hdB, hdu ▸ d.adj⟩

end EG184.Sep
