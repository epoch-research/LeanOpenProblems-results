import Submission.VertexStatement
import Submission.PathsCover
import Submission.Collapse

/-! Closing the paths of a path partition through a disjoint vertex reserve. -/

namespace EG.ApproxPacking
open Finset

private theorem steps_append (a : ℕ) (s t : List ℕ) :
    steps a (s ++ t) = steps a s ++ steps ((a :: s).getLast (by simp)) t := by
  induction s generalizing a with
  | nil => rfl
  | cons b s ih => simp only [List.cons_append, steps, List.getLast_cons_cons, ih]

/-- Append just the interior of a return path. The closing step of the cycle
is the last step of the return path, even if the original path has just one edge. -/
private theorem cycE_append_middle {l : List ℕ} (hl : l ≠ []) (m : List ℕ) :
    cycE (l ++ m) = pathE l ∪ pathE (l.getLast hl :: (m ++ [l.head hl])) := by
  cases l with
  | nil => contradiction
  | cons a s =>
    change (steps a ((s ++ m) ++ [a])).toFinset =
      (steps a s).toFinset ∪ (steps ((a :: s).getLast _) (m ++ [a])).toFinset
    rw [List.append_assoc, steps_append, List.toFinset_append]

private theorem pathE_reverse (l : List ℕ) : pathE l.reverse = pathE l := by
  ext e
  simp only [← PathsCover.links_finset, List.mem_toFinset, ← List.count_pos_iff,
    PathsCover.count_links_rev]

private theorem strip_ends {p : List ℕ} {a b : ℕ} (hh : p.head? = some a)
    (ht : p.getLast? = some b) (hn : 3 ≤ p.length) :
    ∃ m : List ℕ, p = a :: (m ++ [b]) ∧ m ≠ [] := by
  obtain ⟨s, rfl⟩ := List.head?_eq_some_iff.mp hh
  have hs : s ≠ [] := by rintro rfl; simp at hn
  rw [List.getLast?_cons_of_ne_nil hs] at ht
  obtain ⟨m, rfl⟩ := List.getLast?_eq_some_iff.mp ht
  exact ⟨m, rfl, by rintro rfl; simp at hn⟩

/-- Every edge of a path with nonempty interior has at least one interior endpoint. -/
private theorem steps_touch {u v : ℕ} {m : List ℕ} {U : Vert} (hn : m ≠ [])
    (h : ∀ x ∈ m, x ∈ U) : ∀ e ∈ steps u (m ++ [v]), ∃ x ∈ e, x ∈ U := by
  induction m generalizing u with
  | nil => contradiction
  | cons b m ih =>
    have hb : b ∈ U := h b (by simp)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨b, Sym2.mem_mk_right .., hb⟩
    · by_cases hm : m = []
      · subst m
        have heq : e = s(b,v) := List.mem_singleton.mp he
        subst e
        exact ⟨b, Sym2.mem_mk_left .., hb⟩
      · exact ih hm (fun x hx => h x (List.mem_cons_of_mem b hx)) e he

/-- The reversed connector contributes only its interior to the vertex list
of the cycle. All connector edges, unlike the edges of the given path, touch `U`. -/
private theorem close_path {l p : List ℕ} {U A : Vert} {E : Edges} {n : ℕ}
    (hne : l ≠ []) (hlen : 2 ≤ l.length) (hnd : l.Nodup) (avoid : ∀ x ∈ l, x ∉ U)
    (hr : RoutePath E A n (l.head hne) (l.getLast hne) p) (hp : 3 ≤ p.length)
    (hU : routeInterior (l.head hne) (l.getLast hne) p ⊆ U) :
    Piece (pathE l ∪ pathE p) ∧ ∀ e ∈ pathE p, ∃ x ∈ e, x ∈ U := by
  obtain ⟨m, hm, hneM⟩ := strip_ends (p := p.reverse) (by simpa using hr.last_eq)
    (by simpa using hr.head_eq) (by simpa using hp)
  have nd : (l.getLast hne :: (m ++ [l.head hne])).Nodup := hm ▸ (by simpa using hr.nodup : p.reverse.Nodup)
  have middle := List.nodup_append.mp nd.tail
  have memU (x : ℕ) (hx : x ∈ m) : x ∈ U := by
    apply hU
    apply mem_routeInterior.mpr
    have hm' : x ∈ p.reverse := by rw [hm]; simp [hx]
    refine ⟨List.mem_reverse.mp hm', middle.2.2 x hx _ (by simp), ?_⟩
    rintro rfl
    exact (List.nodup_cons.mp nd).1 (List.mem_append_left _ hx)
  have edges : pathE p = pathE (l.getLast hne :: (m ++ [l.head hne])) := by
    rw [← hm, pathE_reverse]
  refine ⟨Or.inr ⟨l ++ m, List.nodup_append.mpr ⟨hnd, middle.1,
    fun x hx y hy hxy => avoid x hx (hxy ▸ memU y hy)⟩, ?_, ?_⟩, ?_⟩
  · have := List.length_pos_iff.mpr hneM
    rw [List.length_append]; omega
  · rw [cycE_append_middle hne, edges]
  · rw [edges]
    exact fun e he => steps_touch hneM memU e (List.mem_toFinset.mp he)

/-- Pack all edges away from `U`, at a cost of at most one cycle per path.
The supports of distinct cycles may meet, but their edges are disjoint. -/
theorem pack_with_reserve {A U : Vert} {E : Edges} {n : ℕ}
    (hOn : On (A \ U) (inside E (A \ U)))
    (route : ∀ (t : ℕ) (u v : Fin t → ℕ), t ≤ A.card →
      (∀ i, u i ∈ A \ U ∧ v i ∈ A \ U ∧ u i ≠ v i) →
      (∀ x, routeOccurrences univ u v x ≤ 2) → ∃ p : Fin t → List ℕ,
      (∀ i, RoutePath E A n (u i) (v i) (p i) ∧ 3 ≤ (p i).length ∧
        routeInterior (u i) (v i) (p i) ⊆ U) ∧
        Pairwise (fun i j => Disjoint (pathE (p i)) (pathE (p j)))) :
    ∃ Z ⊆ inside E A, inside E (A \ U) ⊆ Z ∧ cost Z ≤ A.card := by
  classical
  obtain ⟨D, part, hsize, load⟩ := paths_cover hOn
  let idx := D.equivFin.symm
  let l (i : Fin D.card) : List ℕ := idx i
  have mem (i) : l i ∈ D := (idx i).property
  have len (i) := part.length (l i) (mem i)
  have ne (i) : l i ≠ [] := by intro h; have := len i; simp [h] at this
  let u (i) := (l i).head (ne i)
  let v (i) := (l i).getLast (ne i)
  have ends (i) : u i ∈ A \ U ∧ v i ∈ A \ U ∧ u i ≠ v i := by
    refine ⟨part.vertices _ (mem i) _ (List.head_mem (ne i)),
      part.vertices _ (mem i) _ (List.getLast_mem (ne i)), fun h => ?_⟩
    obtain ⟨x, hx⟩ := (List.Nodup.head_eq_getLast_iff (ne i) (part.nodup _ (mem i))).mp h
    have := len i; simp [hx] at this
  have occurrences (x) : routeOccurrences univ u v x = pathEndLoad D x := calc
    _ = ∑ i : Fin D.card, pathEndsAt (l i) x := by
      apply sum_congr rfl; intro i _
      simp only [pathEndsAt, List.head?_eq_some_head (ne i), List.getLast?_eq_some_getLast (ne i),
        Option.some.injEq, u, v, eq_comm (a := x)]
    _ = ∑ j : D, pathEndsAt j.val x := idx.sum_comp (fun j : D => pathEndsAt j.val x)
    _ = _ := sum_attach D (fun s => pathEndsAt s x)
  have ht := hsize.trans (card_le_card (sdiff_subset : A \ U ⊆ A))
  obtain ⟨p, path, dis⟩ := route D.card u v ht ends (fun x => (occurrences x).le.trans (load x))
  let cycle (i : Fin D.card) := pathE (l i) ∪ pathE (p i)
  have closed (i) := close_path (ne i) (len i) (part.nodup _ (mem i))
    (fun x hx => (mem_sdiff.mp (part.vertices _ (mem i) x hx)).2)
    (path i).1 (path i).2.1 (path i).2.2
  have old (i) : pathE (l i) ⊆ inside E (A \ U) := part.cover ▸ subset_biUnion_of_mem pathE (mem i)
  have cross (i j) : Disjoint (pathE (l i)) (pathE (p j)) := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨x, hx, hxU⟩ := (closed j).2 e hf
    exact (mem_sdiff.mp ((mem_filter.mp (old i he)).2 x hx)).2 hxU
  have sep : (↑(univ : Finset (Fin D.card)) : Set (Fin D.card)).PairwiseDisjoint cycle := by
    intro i _ j _ hij
    have ho := part.disjoint (mem i) (mem j) ((Subtype.val_injective.comp idx.injective).ne hij)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ho, cross i j⟩,
      disjoint_union_right.mpr ⟨(cross j i).symm, dis hij⟩⟩
  refine ⟨univ.biUnion cycle, ?_, ?_, ?_⟩
  · apply biUnion_subset.mpr; intro i _
    exact union_subset ((old i).trans (inside_mono Subset.rfl sdiff_subset)) (path i).1.edges_inside
  · intro e he
    obtain ⟨q, hq, heq⟩ := mem_biUnion.mp (part.cover.symm ▸ he)
    obtain ⟨i, hi⟩ := idx.surjective ⟨q, hq⟩
    have hi' : l i = q := congrArg Subtype.val hi
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _ (hi' ▸ heq)⟩
  · calc
      cost (univ.biUnion cycle) ≤ ∑ i, cost (cycle i) := cost_biUnion_le univ cycle sep
      _ ≤ ∑ _i : Fin D.card, 1 := sum_le_sum fun i _ => cost_piece_le_one (closed i).1
      _ = D.card := by simp
      _ ≤ A.card := ht

end EG.ApproxPacking
