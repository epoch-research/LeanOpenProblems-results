import Submission.ThickAPI

/-! # Missing-color layers for main words

Assign each unordered edge one color absent from both its ends. The three resulting
layers have bounded-end path decompositions on their color-avoiding supports.
Concatenating those path lists keeps one slot per occurrence, adds their endpoint
loads, and gives a single `Fin` index without any reindexing of the tiling.
-/

namespace E184.Thick

/-- Bounded paths on an arbitrary graph. This is the type of `@E184.exists_bounded_paths`
with `hload` and `tload` unfolded, so no path-solver module is needed here. -/
abbrev PathSolver : Prop :=
  ∀ {v : Nodes} {e : Edges}, IsGraph v e → ∃ ps : List (List ℕ),
    Tiles (ps.map pedges) e ∧ (∀ p ∈ ps, PathIn e p ∧ ∀ z ∈ p, z ∈ v) ∧
    ps.length ≤ 2 * v.card ∧ ∀ z : ℕ,
      (ps.map List.head?).count (some z) + (ps.map List.getLast?).count (some z) ≤ 5

/-- The tiling already implies `pedges p ⊆ e`, so a solver only needs to supply
simplicity, length, and vertex support for its individual paths. -/
theorem pathSolver_of_list_solver (solve : ∀ (v : Nodes) (e : Edges), IsGraph v e →
    ∃ ps : List (List ℕ), Tiles (ps.map pedges) e ∧
      (∀ p ∈ ps, p.Nodup ∧ 2 ≤ p.length ∧ p.toFinset ⊆ v) ∧ ps.length ≤ 2 * v.card ∧
      ∀ z : ℕ, (ps.map List.head?).count (some z) + (ps.map List.getLast?).count (some z) ≤ 5) :
    PathSolver := by
  intro v e hg
  obtain ⟨ps, ht, hp, hn, he⟩ := solve v e hg
  refine ⟨ps, ht, ?_, hn, he⟩
  intro p hm
  obtain ⟨hnd, hl, hs⟩ := hp p hm
  refine ⟨⟨hnd, hl, ?_⟩, fun z hz => hs (List.mem_toFinset.mpr hz)⟩
  intro q hq
  rw [← ht.2, mem_union_iff]
  exact ⟨pedges p, List.mem_map_of_mem hm, hq⟩

/-- The disjoint layer of an edge is chosen on `Sym2`, not on an ordering of its ends. -/
private theorem missing_layers {W : Nodes} {E : Edges} (χ : ℕ → Fin 3) (hg : IsGraph W E) :
    ∃ es : Fin 3 → Edges, (es 0 ∪ es 1) ∪ es 2 = E ∧
      (Pairwise fun i j => Disjoint (es i) (es j)) ∧
      ∀ c, IsGraph (W.filter fun z => χ z ≠ c) (es c) := by
  classical
  have third : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
  have missing (q : Edge) : ∃ c : Fin 3, ∀ z ∈ q, χ z ≠ c := by
    induction q using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨c, hx, hy⟩ := third (χ x) (χ y)
      exact ⟨c, Sym2.ball.mpr ⟨hx, hy⟩⟩
  choose tag avoid using missing
  let es (c : Fin 3) := E.filter fun q => tag q = c
  refine ⟨es, ?_, ?_, ?_⟩
  · have cases3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    ext q
    simp only [es, Finset.mem_union, Finset.mem_filter]
    rcases cases3 (tag q) with h | h | h <;> tauto
  · intro i j hij
    exact Finset.disjoint_left.mpr fun q hi hj =>
      hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  · intro c x y h
    obtain ⟨hq, hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hx, hy, hxy⟩ := hg hq
    exact ⟨Finset.mem_filter.mpr ⟨hx, hc ▸ avoid _ x (Sym2.mem_mk_left x y)⟩,
      Finset.mem_filter.mpr ⟨hy, hc ▸ avoid _ y (Sym2.mem_mk_right x y)⟩, hxy⟩

private theorem distinct_ends {p : List ℕ} (hn : p.Nodup) (hl : 2 ≤ p.length) :
    ∃ x y, p.head? = some x ∧ p.getLast? = some y ∧ x ≠ y := by
  match p with
  | [] | [_] => simp at hl
  | x :: y :: t =>
    have ne : y :: t ≠ [] := List.cons_ne_nil y t
    refine ⟨x, (y :: t).getLast ne, rfl,
      (List.getLast?_cons_of_ne_nil ne).trans (List.getLast?_eq_some_getLast ne), ?_⟩
    intro h
    exact (List.nodup_cons.mp hn).1 (h ▸ List.getLast_mem ne)

/-- Count list occurrences, not distinct values: the domain of the filter is the slot type. -/
private theorem card_slots_eq_count {α β : Type*} [DecidableEq β] [BEq β] [LawfulBEq β]
    (l : List α) (f : α → β) (b : β) :
    (Finset.univ.filter (fun i : Fin l.length => f (l.get i) = b)).card = (l.map f).count b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (Finset.univ.filter (fun i : Fin (l.length + 1) => f ((a :: l).get i) = b)).card = _
    rw [Fin.card_filter_univ_succ' (n := l.length) (fun i => f ((a :: l).get i) = b)]
    simp only [List.get_cons_zero, List.get_cons_succ', ih, List.map_cons, List.count_cons, beq_iff_eq]
    exact Nat.add_comm _ _

private theorem end_slots_le (ps : List (List ℕ)) (x y : Fin ps.length → ℕ)
    (hx : ∀ j, (ps.get j).head? = some (x j)) (hy : ∀ j, (ps.get j).getLast? = some (y j))
    (z : ℕ) : (Finset.univ.filter (fun j => x j = z ∨ y j = z)).card ≤
      (ps.map List.head?).count (some z) + (ps.map List.getLast?).count (some z) := by
  rw [← card_slots_eq_count ps List.head? (some z), ← card_slots_eq_count ps List.getLast? (some z)]
  simp only [hx, hy, Option.some.injEq, Finset.filter_or]
  exact Finset.card_union_le _ _

private theorem slot_tiles {ps : List (List ℕ)} {E : Edges} (ht : Tiles (ps.map pedges) E) :
    (Pairwise fun i j : Fin ps.length => Disjoint (pedges (ps.get i)) (pedges (ps.get j))) ∧
      Finset.univ.biUnion (fun j => pedges (ps.get j)) = E := by
  constructor
  · have hp : ps.Pairwise (fun p q => Disjoint (pedges p) (pedges q)) := List.pairwise_map.mp ht.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp.rel_get_of_lt h
    · exact (hp.rel_get_of_lt h).symm
  · ext q
    rw [← ht.2, mem_union_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_map]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, ⟨_, ps.get_mem j, rfl⟩, hj⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨j, hq⟩

/-- Running a bounded path solver once per missing color partitions the edges into at
most `6 * W.card` simple words, with at most fifteen end slots at every vertex. -/
theorem words_of_path_solver (solve : PathSolver) (W : Nodes) (E : Edges) (χ : ℕ → Fin 3)
    (hg : IsGraph W E) : ∃ n ≤ 6 * W.card, Nonempty (Words (J := Fin n) W E χ) := by
  classical
  obtain ⟨es, hcover, hdisj, hgraph⟩ := missing_layers χ hg
  choose paths ht hp hlen hload using fun c => solve (hgraph c)
  let ps := (paths 0 ++ paths 1) ++ paths 2
  have tiles : Tiles (ps.map pedges) E := by
    have h01 := tiles_append (ht 0) (ht 1) (hdisj (show (0 : Fin 3) ≠ 1 by decide))
    have h2 : Disjoint (es 0 ∪ es 1) (es 2) := Finset.disjoint_union_left.mpr
      ⟨hdisj (show (0 : Fin 3) ≠ 2 by decide), hdisj (show (1 : Fin 3) ≠ 2 by decide)⟩
    simpa only [ps, List.map_append, hcover] using tiles_append h01 (ht 2) h2
  have layer (j : Fin ps.length) : ∃ c, ps.get j ∈ paths c := by
    rcases List.mem_append.mp (ps.get_mem j) with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  choose c hc using layer
  have good (j : Fin ps.length) := hp (c j) (ps.get j) (hc j)
  choose x y hx hy hxy using fun j => distinct_ends (good j).1.1 (good j).1.2.1
  obtain ⟨sep, span⟩ := slot_tiles tiles
  refine ⟨ps.length, ?_, ⟨{
    word := ps.get
    c := c
    x := x
    y := y
    nodup := fun j => (good j).1.1
    start := hx
    finish := hy
    distinct := hxy
    inside := fun j u hu => Finset.mem_filter.mp ((good j).2 u hu)
    separate := sep
    span := span
    ends := ?_
  }⟩⟩
  · have bound (a : Fin 3) : (paths a).length ≤ 2 * W.card :=
      (hlen a).trans (Nat.mul_le_mul_left 2 (Finset.card_filter_le W _))
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    simp only [ps, List.length_append]
    omega
  · intro z _
    apply (end_slots_le ps x y hx hy z).trans
    have h0 := hload 0 z
    have h1 := hload 1 z
    have h2 := hload 2 z
    simp only [ps, List.map_append, List.count_append]
    omega

end E184.Thick
