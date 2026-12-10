import Submission.Basic

/-!
# Bipartite neighborhoods of finitely many deleted edges

Walks in a neighborhood can be compressed using a finite auxiliary graph on its
centers.  The compressed walks need only lie in the ambient graph: this is enough
for the short-even-walk hypothesis and avoids any local finiteness assumption.
-/

open SimpleGraph

namespace E74

universe u v
variable {V : Type u} {W : Type v}

lemma vicinity_mono {G : SimpleGraph V} {r s : ℕ} {Z T : Finset V}
    (hrs : r ≤ s) (hZT : Z ⊆ T) : vicinity G r Z ⊆ vicinity G s T := by
  rintro x ⟨z, hz, p, hp⟩
  exact ⟨z, hZT hz, p, hp.trans hrs⟩

lemma vicinity_mono_radius {G : SimpleGraph V} {r s : ℕ} {Z : Finset V}
    (hrs : r ≤ s) : vicinity G r Z ⊆ vicinity G s Z :=
  vicinity_mono hrs (Finset.Subset.refl _)

lemma vicinity_mono_centers {G : SimpleGraph V} {r : ℕ} {Z T : Finset V}
    (hZT : Z ⊆ T) : vicinity G r Z ⊆ vicinity G r T :=
  vicinity_mono le_rfl hZT

lemma vicinity_mono_graph {G H : SimpleGraph V} {r : ℕ} {Z : Finset V}
    (hGH : G ≤ H) : vicinity G r Z ⊆ vicinity H r Z := by
  rintro x ⟨z, hz, p, hp⟩
  exact ⟨z, hz, p.map (.ofLE hGH), by simpa using hp⟩

lemma mem_vicinity_of_mem {G : SimpleGraph V} {r : ℕ} {Z : Finset V} {z : V}
    (hz : z ∈ Z) : z ∈ vicinity G r Z :=
  ⟨z, hz, .nil, Nat.zero_le _⟩

lemma subset_vicinity (G : SimpleGraph V) (r : ℕ) (Z : Finset V) :
    (Z : Set V) ⊆ vicinity G r Z :=
  fun _ hz => mem_vicinity_of_mem hz

@[simp] lemma vicinity_zero (G : SimpleGraph V) (Z : Finset V) :
    vicinity G 0 Z = (Z : Set V) := by
  apply Set.Subset.antisymm
  · rintro x ⟨z, hz, p, hp⟩
    have hzx : z = x := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    exact hzx ▸ hz
  · exact subset_vicinity G 0 Z

lemma vicinity_step {G : SimpleGraph V} {r : ℕ} {Z : Finset V} {x y : V}
    (hx : x ∈ vicinity G r Z) (hxy : G.Adj x y) : y ∈ vicinity G (r + 1) Z := by
  obtain ⟨z, hz, p, hp⟩ := hx
  exact ⟨z, hz, p.concat hxy, by simpa using Nat.add_le_add_right hp 1⟩

/-- A walk starting at an endpoint can discard its prefix through the last deleted edge. -/
lemma exists_walk_deleteEdges_from_endpoints {G : SimpleGraph V} {F : Finset (Sym2 V)}
    {x y : V} (p : G.Walk x y) (hx : x ∈ endpoints F) :
    ∃ z ∈ endpoints F, ∃ q : (G.deleteEdges (F : Set (Sym2 V))).Walk z y,
      q.length ≤ p.length := by
  classical
  induction p using Walk.concatRec with
  | @Hnil x => exact ⟨x, hx, .nil, le_rfl⟩
  | @Hconcat x y z p hyz ih =>
    by_cases he : s(y, z) ∈ F
    · exact ⟨z, right_mem_endpoints he, .nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, q, hq⟩ := ih hx
      have hyz' : (G.deleteEdges (F : Set (Sym2 V))).Adj y z :=
        deleteEdges_adj.mpr ⟨hyz, he⟩
      exact ⟨a, ha, q.concat hyz', by simpa using Nat.add_le_add_right hq 1⟩

/-- Deleting edges does not change the neighborhood of the set of all their endpoints. -/
lemma vicinity_deleteEdges_eq (G : SimpleGraph V) (F : Finset (Sym2 V)) (r : ℕ) :
    vicinity (G.deleteEdges (F : Set (Sym2 V))) r (endpoints F) =
      vicinity G r (endpoints F) := by
  apply Set.Subset.antisymm
  · exact vicinity_mono_graph (deleteEdges_le _)
  · rintro y ⟨x, hx, p, hp⟩
    obtain ⟨z, hz, q, hq⟩ := exists_walk_deleteEdges_from_endpoints p hx
    exact ⟨z, hz, q, hq.trans hp⟩

/-- A finite radius-`r` cover gives a bounded ambient walk between any two vertices
connected in the covered graph.  Neither graph needs to be finite. -/
lemma exists_bounded_walk_of_finite_centers
    {G : SimpleGraph V} {H : SimpleGraph W} (f : H →g G) (Z : Finset V) (r : ℕ)
    (hcover : ∀ x : W, ∃ z ∈ Z, ∃ p : G.Walk z (f x), p.length ≤ r)
    {x y : W} (hxy : H.Reachable x y) :
    ∃ p : G.Walk (f x) (f y), p.length < Z.card * (2 * r + 1) := by
  classical
  have hcover' : ∀ x : W, ∃ z : Z, ∃ p : G.Walk z.val (f x), p.length ≤ r := by
    intro x
    obtain ⟨z, hz, p, hp⟩ := hcover x
    exact ⟨⟨z, hz⟩, p, hp⟩
  choose center path hpath using hcover'
  let K : SimpleGraph Z := {
    Adj := fun a b => a ≠ b ∧ ∃ p : G.Walk a.val b.val, p.length ≤ 2 * r + 1
    symm := ⟨by
      rintro a b ⟨hab, p, hp⟩
      exact ⟨hab.symm, p.reverse, by simpa using hp⟩⟩
    loopless := ⟨by rintro a ⟨haa, _⟩; exact haa rfl⟩ }
  have hreach : ∀ {a b : W}, H.Reachable a b → K.Reachable (center a) (center b) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons a b c hab p ih =>
      have hstep : K.Reachable (center a) (center b) := by
        by_cases hc : center a = center b
        · rw [hc]
        · apply SimpleGraph.Adj.reachable
          refine ⟨hc, ((path a).concat (f.map_adj hab)).append (path b).reverse, ?_⟩
          simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
          have ha := hpath a
          have hb := hpath b
          omega
      exact hstep.trans ih
  have hlift : ∀ {a b : Z} (p : K.Walk a b),
      ∃ q : G.Walk a.val b.val, q.length ≤ p.length * (2 * r + 1) := by
    intro a b p
    induction p with
    | nil => exact ⟨.nil, by simp⟩
    | @cons a b c hab p ih =>
      obtain ⟨e, he⟩ := hab.2
      obtain ⟨q, hq⟩ := ih
      refine ⟨e.append q, ?_⟩
      simp only [Walk.length_append, Walk.length_cons]
      nlinarith
  obtain ⟨p, hp⟩ := (hreach hxy).exists_isPath
  have hpcard : p.length < Z.card := by simpa using hp.length_lt
  obtain ⟨q, hq⟩ := hlift p
  refine ⟨((path x).reverse.append q).append (path y), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have hx := hpath x
  have hy := hpath y
  nlinarith

/-- Root-path parity colors a graph whenever reachable pairs have bounded walks
in an ambient graph with no sufficiently short odd closed walks. -/
lemma isBipartite_of_bounded_walks
    {G : SimpleGraph V} {H : SimpleGraph W} (f : H →g G) {D L : ℕ}
    (heven : ShortEven G L) (hL : 2 * D + 1 ≤ L)
    (hbound : ∀ {x y : W}, H.Reachable x y →
      ∃ p : G.Walk (f x) (f y), p.length ≤ D) : H.IsBipartite := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro c
  obtain ⟨root, hroot⟩ := c.nonempty_supp
  have hpaths : ∀ a : c, ∃ p : G.Walk (f root) (f a.val), p.length ≤ D := by
    intro a
    exact hbound (c.reachable_of_mem_supp hroot a.property)
  choose path hpath using hpaths
  use fun a => Fin.ofNat 2 (path a).length
  intro a b hab heq
  have hab' : G.Adj (f a.val) (f b.val) := f.map_adj hab
  let p := ((path a).concat hab').append (path b).reverse
  have hp : p.length ≤ L := by
    dsimp [p]
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have ha := hpath a
    have hb := hpath b
    omega
  have he := heven (f root) p hp
  have hmod : (path a).length % 2 = (path b).length % 2 := by
    simpa using congrArg Fin.val heq
  simp only [p, Walk.length_append, Walk.length_concat, Walk.length_reverse,
    Nat.even_iff] at he
  omega

/-- The neighborhood of a finite set of centers is bipartite if all ambient
closed walks up to twice the finite-center walk bound plus one are even. -/
lemma vicinity_isBipartite_of_shortEven {G : SimpleGraph V} (Z : Finset V) (r : ℕ)
    {L : ℕ} (heven : ShortEven G L) (hL : 2 * (Z.card * (2 * r + 1)) + 1 ≤ L) :
    (G.induce (vicinity G r Z)).IsBipartite := by
  let f : G.induce (vicinity G r Z) →g G := (Embedding.induce _).toHom
  apply isBipartite_of_bounded_walks f heven hL
  intro x y hxy
  obtain ⟨p, hp⟩ := exists_bounded_walk_of_finite_centers f Z r
    (fun x => x.property) hxy
  exact ⟨p, hp.le⟩

/-- Deleting a finite set of edges makes the neighborhood of their endpoints
bipartite, provided all closed walks up to the displayed bound are even. -/
theorem deleteEdges_vicinity_isBipartite {G : SimpleGraph V}
    (F : Finset (Sym2 V)) (r : ℕ) {L : ℕ}
    (heven : ShortEven (G.deleteEdges (F : Set (Sym2 V))) L)
    (hL : 8 * F.card * (r + 1) + 1 ≤ L) :
    ((G.deleteEdges (F : Set (Sym2 V))).induce
      (vicinity G r (endpoints F))).IsBipartite := by
  rw [← vicinity_deleteEdges_eq G F r]
  apply vicinity_isBipartite_of_shortEven (endpoints F) r heven
  have hcard := endpoints_card F
  nlinarith

end E74
