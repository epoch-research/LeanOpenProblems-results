import Submission.Base

/-!
# Refining edge partitions and joining path words

All statements use the finite edge sets of `E184`. The list of tiles is ordered for
bookkeeping, but the edges themselves are unordered pairs. For paths, the last vertex
of each segment is charged to the *next* segment, so that disjointness is tested on
`dropLast` of the segments rather than on their full vertex sets.
-/

namespace E184

section Partitions

/-- A tile is contained in the union even without a disjointness hypothesis. -/
theorem subset_union_of_mem {f : Edges} {l : List Edges} (hf : f ∈ l) : f ⊆ Union l :=
  fun _ hq => mem_union_iff.mpr ⟨f, hf, hq⟩

theorem Tiles.subset_of_mem {f e : Edges} {l : List Edges} (ht : Tiles l e) (hf : f ∈ l) :
    f ⊆ e := ht.2 ▸ subset_union_of_mem hf

theorem disjoint_union_iff {f : Edges} {l : List Edges} :
    Disjoint f (Union l) ↔ ∀ g ∈ l, Disjoint f g := by
  constructor
  · intro h g hg
    exact h.mono_right (subset_union_of_mem hg)
  · intro h
    apply Finset.disjoint_left.mpr
    intro q hq hU
    obtain ⟨g, hg, hqg⟩ := mem_union_iff.mp hU
    exact Finset.disjoint_left.mp (h g hg) hq hqg

@[simp] theorem tiles_nil : Tiles [] ∅ := ⟨.nil, rfl⟩

@[simp] theorem tiles_singleton (f : Edges) : Tiles [f] f := ⟨by simp, by simp⟩

theorem Tiles.perm {l t : List Edges} {e : Edges} (h : Tiles l e) (hp : l.Perm t) :
    Tiles t e := by
  refine ⟨hp.pairwise h.1 (fun hd => hd.symm), ?_⟩
  rw [← h.2]
  ext q
  simp only [mem_union_iff, hp.mem_iff]

/-- Removing the leading tile subtracts exactly its edges. -/
theorem Tiles.tail {f e : Edges} {l : List Edges} (h : Tiles (f :: l) e) : Tiles l (e \ f) := by
  obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h.1
  exact ⟨ht, by rw [← h.2, union_cons, Finset.union_sdiff_cancel_left (disjoint_union_iff.mpr hd)]⟩

/-- Erasing one occurrence works even if the list contains empty tiles. -/
theorem Tiles.erase {f e : Edges} {l : List Edges} (ht : Tiles l e) (hf : f ∈ l) :
    Tiles (l.erase f) (e \ f) :=
  (ht.perm (List.perm_cons_erase hf)).tail

/-- Reinsert the untouched edges after taking disjoint tiles out of a source. -/
theorem Tiles.with_remainder {g e : Edges} {l : List Edges} (ht : Tiles l g) (hsub : g ⊆ e) :
    Tiles ((e \ g) :: l) e := by
  rw [← ht.2] at hsub ⊢
  exact ⟨List.pairwise_cons.mpr ⟨disjoint_union_iff.mp Finset.disjoint_sdiff.symm, ht.1⟩,
    Finset.sdiff_union_of_subset hsub⟩

/-- Subtract already-used edges from every tile and from their source. -/
theorem Tiles.sdiff {e : Edges} {l : List Edges} (ht : Tiles l e) (used : Edges) :
    Tiles (l.map (· \ used)) (e \ used) := by
  obtain ⟨hd, rfl⟩ := ht
  refine ⟨List.pairwise_map.mpr (hd.imp (fun h => h.mono Finset.sdiff_subset Finset.sdiff_subset)), ?_⟩
  induction l with
  | nil => simp
  | cons f l ih => simp only [List.map_cons, union_cons, Finset.union_sdiff_distrib, ih hd.of_cons]

/-- Put an explicit list of tiles back alongside a tiling of the residual graph. -/
theorem Tiles.append_sdiff {e f : Edges} {l t : List Edges} (ht : Tiles l f) (hf : f ⊆ e)
    (hr : Tiles t (e \ f)) : Tiles (l ++ t) e := by
  simpa only [Finset.union_sdiff_of_subset hf] using tiles_append ht hr Finset.disjoint_sdiff

/-- Exact edge count for a tiling, even in the presence of empty tiles. -/
theorem Tiles.sum_card {l : List Edges} {e : Edges} (ht : Tiles l e) :
    (l.map Finset.card).sum = e.card := by
  obtain ⟨hd, rfl⟩ := ht
  induction l with
  | nil => rfl
  | cons f l ih =>
    obtain ⟨hf, hl⟩ := List.pairwise_cons.mp hd
    simp only [List.map_cons, List.sum_cons, ih hl, union_cons,
      Finset.card_union_of_disjoint (disjoint_union_iff.mpr hf)]

/-- Concatenate lists of finer tiles, indexed by an arbitrary list of disjoint regions. -/
theorem tiles_flatMap {α : Type*} {s : List α} {g : α → Edges} {parts : α → List Edges}
    (hd : (s.map g).Pairwise Disjoint) (ht : ∀ i ∈ s, Tiles (parts i) (g i)) :
    Tiles (s.flatMap parts) (Union (s.map g)) := by
  induction s with
  | nil => exact tiles_nil
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.pairwise_cons.mp hd
    exact tiles_append (ht i (by simp)) (ih hs (fun j hj => ht j (by simp [hj])))
      (disjoint_union_iff.mpr hi)

/-- Refine a tiling without changing its total edge set. -/
theorem Tiles.flatMap {α : Type*} {s : List α} {g : α → Edges} {e : Edges}
    {parts : α → List Edges} (ht : Tiles (s.map g) e) (hf : ∀ i ∈ s, Tiles (parts i) (g i)) :
    Tiles (s.flatMap parts) e := ht.2 ▸ tiles_flatMap ht.1 hf

@[simp] theorem hasParts_empty : HasParts ∅ 0 := ⟨[], tiles_nil, by simp, le_rfl⟩

theorem Piece.hasParts {e : Edges} (h : Piece e) : HasParts e 1 :=
  ⟨[e], tiles_singleton _, by simpa, le_rfl⟩

theorem hasParts_singleton {x y : ℕ} (hxy : x ≠ y) : HasParts {s(x,y)} 1 :=
  Piece.hasParts (Or.inr ⟨x, y, hxy, rfl⟩)

/-- Combine regional piece budgets, counting multiplicities in the index list. -/
theorem hasParts_list_union {α : Type*} {s : List α} {g : α → Edges} {k : α → ℕ}
    (hd : (s.map g).Pairwise Disjoint) (hp : ∀ i ∈ s, HasParts (g i) (k i)) :
    HasParts (Union (s.map g)) (s.map k).sum := by
  induction s with
  | nil => exact hasParts_empty
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.pairwise_cons.mp hd
    exact hasParts_union (hp i (by simp)) (ih hs (fun j hj => hp j (by simp [hj])))
      (disjoint_union_iff.mpr hi)

theorem Tiles.hasParts {α : Type*} {s : List α} {g : α → Edges} {e : Edges} {k : α → ℕ}
    (ht : Tiles (s.map g) e) (hp : ∀ i ∈ s, HasParts (g i) (k i)) :
    HasParts e (s.map k).sum := ht.2 ▸ hasParts_list_union ht.1 hp

/-- It suffices to partition a chosen subset and the set of unused edges. -/
theorem hasParts_of_sdiff {e f : Edges} {a b : ℕ} (hf : f ⊆ e)
    (hp : HasParts f a) (hr : HasParts (e \ f) b) : HasParts e (a + b) := by
  simpa only [Finset.union_sdiff_of_subset hf] using hasParts_union hp hr Finset.disjoint_sdiff

/-- Charge one part per peeled piece; the supplied budget is for the residual graph only. -/
theorem hasParts_of_tiles_sdiff {e : Edges} {l : List Edges} {k : ℕ}
    (hd : l.Pairwise Disjoint) (hsub : Union l ⊆ e) (hp : ∀ f ∈ l, Piece f)
    (hrest : HasParts (e \ Union l) k) : HasParts e (l.length + k) :=
  hasParts_of_sdiff hsub ⟨l, ⟨hd, rfl⟩, hp, le_rfl⟩ hrest

/-- Explicit tiling with one singleton for every edge. -/
theorem tiles_singletons (e : Edges) : Tiles (e.toList.map (fun q => {q})) e := by
  constructor
  · simpa only [List.pairwise_map, Finset.disjoint_singleton, List.nodup_iff_pairwise_ne] using e.nodup_toList
  · ext q
    simp

theorem IsGraph.piece_singleton {v : Nodes} {e : Edges} (hg : IsGraph v e)
    {q : Edge} (hq : q ∈ e) : Piece {q} := by
  induction q using Sym2.inductionOn with
  | _ x y => exact Or.inr ⟨x, y, (hg hq).2.2, rfl⟩

/-- All-singles fallback, with no bound on the label range and no extra additive cost. -/
theorem IsGraph.hasParts_card {v : Nodes} {e : Edges} (hg : IsGraph v e) : HasParts e e.card := by
  refine ⟨_, tiles_singletons e, ?_, by simp⟩
  intro f hf
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
  exact hg.piece_singleton (Finset.mem_toList.mp hq)

end Partitions

section PathWords

/-- Splitting at a specified joint vertex creates no new edge. -/
theorem wordEdges_append_joint (u : List ℕ) (x : ℕ) (v : List ℕ) :
    wordEdges (u ++ x :: v) = wordEdges (u ++ [x]) ++ wordEdges (x :: v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u => exact congrArg (s(a,b) :: ·) ih

/-- Endpoint matching does not need separate proofs of nonemptiness. -/
abbrev EndMatches (p q : List ℕ) : Prop := p.getLast? = q.head?

theorem append_tail_eq_dropLast_append {p q : List ℕ} (h : EndMatches p q) :
    p ++ q.tail = p.dropLast ++ q := by
  cases q with
  | nil =>
    have hp := List.getLast?_eq_none_iff.mp h
    simp [hp]
  | cons x q =>
    have hp := List.dropLast_append_getLast? (l := p) x h
    simpa using congrArg (· ++ q) hp.symm

theorem wordEdges_dropLast_append {p q : List ℕ} (h : EndMatches p q) :
    wordEdges (p.dropLast ++ q) = wordEdges p ++ wordEdges q := by
  cases q with
  | nil =>
    have hp := List.getLast?_eq_none_iff.mp h
    simp [hp]
  | cons x q => rw [wordEdges_append_joint, List.dropLast_append_getLast? (l := p) x h]

/-- Both copies of the common endpoint are represented by a single vertex in the join. -/
theorem pedges_append {p q : List ℕ} (h : EndMatches p q) :
    pedges (p ++ q.tail) = pedges p ∪ pedges q := by
  simp only [append_tail_eq_dropLast_append h, pedges, wordEdges_dropLast_append h,
    List.toFinset_append]

theorem wordEdges_reverse : ∀ p : List ℕ, wordEdges p.reverse = (wordEdges p).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => calc
      wordEdges (a :: b :: t).reverse = wordEdges (t.reverse ++ b :: [a]) := by simp
      _ = wordEdges ((b :: t).reverse) ++ [s(b,a)] := by rw [wordEdges_append_joint]; simp
      _ = (wordEdges (a :: b :: t)).reverse := by
        rw [wordEdges_reverse (b :: t)]
        simp [Sym2.eq_swap (a := b) (b := a)]

@[simp] theorem pedges_reverse (p : List ℕ) : pedges p.reverse = pedges p := by
  ext q
  simp [pedges, wordEdges_reverse]

theorem PathIn.reverse {e : Edges} {p : List ℕ} (hp : PathIn e p) : PathIn e p.reverse :=
  ⟨by simpa using hp.1, by simpa using hp.2.1, by simpa using hp.2.2⟩

/-- Each endpoint of a traversed edge actually occurs in the vertex word. -/
theorem mem_of_mem_wordEdges {p : List ℕ} {e : Edge} {x : ℕ} (he : e ∈ wordEdges p) (hx : x ∈ e) :
    x ∈ p := by
  induction p with
  | nil => simp at he
  | cons a p ih =>
    cases p with
    | nil => simp at he
    | cons b p =>
      rcases List.mem_cons.mp he with rfl | h
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem length_wordEdges : ∀ p : List ℕ, (wordEdges p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: p => by simp [length_wordEdges (b :: p)]

theorem nodup_wordEdges_of_nodup {p : List ℕ} (hn : p.Nodup) : (wordEdges p).Nodup := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hn
      exact List.nodup_cons.mpr ⟨fun he => ha (mem_of_mem_wordEdges he (Sym2.mem_mk_left a b)),
        ih hrest⟩

theorem pedges_card_of_nodup {p : List ℕ} (hn : p.Nodup) : (pedges p).card = p.length - 1 :=
  (List.toFinset_card_of_nodup (nodup_wordEdges_of_nodup hn)).trans (length_wordEdges p)

/-- Closing a simple word of length at least three does not repeat an undirected edge. -/
theorem nodup_wordEdges_close {p : List ℕ} (hn : p.Nodup) (hl : 3 ≤ p.length) :
    (wordEdges (p ++ p.head?.toList)).Nodup := by
  match p with
  | [] | [_] | [_, _] => simp at hl
  | a :: b :: c :: t =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hn
    have hb := (List.nodup_cons.mp hr).1
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
    have hb' : b ∉ (c :: t) ++ [a] := by simpa [and_assoc] using And.intro hb hab.symm
    have hr' := (List.perm_append_singleton a (b :: c :: t)).nodup_iff.mpr hn
    refine List.nodup_cons.mpr ⟨?_, nodup_wordEdges_of_nodup hr'⟩
    change s(a,b) ∉ s(b,c) :: wordEdges ((c :: t) ++ [a])
    rw [List.mem_cons, not_or]
    refine ⟨?_, fun he => hb' (mem_of_mem_wordEdges he (Sym2.mem_mk_right a b))⟩
    intro he
    rcases Sym2.eq_iff.mp he with h | h
    · exact hab h.1
    · exact ha (by simp [h.1])

/-- A closed walk word gives a cycle precisely in the convention of `CyclePiece`:
remove the repeated end vertex before passing the word to `cedges`. -/
theorem cyclePiece_of_closed_walk {p : List ℕ} (hclosed : EndMatches p p)
    (hn : p.dropLast.Nodup) (hl : 4 ≤ p.length) : CyclePiece (pedges p) := by
  refine ⟨p.dropLast, hn, by rw [List.length_dropLast]; omega, ?_⟩
  rw [cedges, List.head?_dropLast, if_pos (by omega), ← hclosed, List.dropLast_eq_take,
    List.take_append_getLast?]

end PathWords

section SegmentChains

/-- Vertices contributed by the segments, excluding each outgoing joint. -/
def segmentBody (ps : List (List ℕ)) : List ℕ := ps.flatMap List.dropLast

/-- The walk includes the terminal vertex after the half-open body. -/
def segmentWord (ps : List (List ℕ)) : List ℕ :=
  segmentBody ps ++ (ps.getLast?.bind List.getLast?).toList

@[simp] theorem segmentBody_cons (p : List ℕ) (ps : List (List ℕ)) :
    segmentBody (p :: ps) = p.dropLast ++ segmentBody ps := rfl

@[simp] theorem segmentWord_nil : segmentWord [] = [] := rfl

@[simp] theorem segmentWord_singleton (p : List ℕ) : segmentWord [p] = p := by
  change (p.dropLast ++ []) ++ p.getLast?.toList = p
  simp [List.dropLast_eq_take]

theorem segmentWord_cons_cons (p q : List ℕ) (ps : List (List ℕ)) :
    segmentWord (p :: q :: ps) = p.dropLast ++ segmentWord (q :: ps) := by
  simp only [segmentWord, segmentBody_cons, List.getLast?_cons_cons, List.append_assoc]

private theorem head?_dropLast_append_segment {p : List ℕ} (hl : 2 ≤ p.length) (r : List ℕ) :
    (p.dropLast ++ r).head? = p.head? := by
  match p with
  | [] | [_] => simp at hl
  | _ :: _ :: _ => rfl

theorem segmentBody_head? {ps : List (List ℕ)} (hl : ∀ p ∈ ps, 2 ≤ p.length) :
    (segmentBody ps).head? = ps.head?.bind List.head? := by
  cases ps with
  | nil => rfl
  | cons p ps => exact head?_dropLast_append_segment (hl p (by simp)) _

theorem segmentWord_head?_cons {p : List ℕ} (ps : List (List ℕ)) (hl : 2 ≤ p.length) :
    (segmentWord (p :: ps)).head? = p.head? := by
  rw [segmentWord, segmentBody_cons, List.append_assoc]
  exact head?_dropLast_append_segment hl _

/-- Ordered edge lists concatenate, not merely their underlying finsets. -/
theorem wordEdges_segmentWord {ps : List (List ℕ)} (hl : ∀ p ∈ ps, 2 ≤ p.length)
    (hj : ps.IsChain EndMatches) : wordEdges (segmentWord ps) = ps.flatMap wordEdges := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp
    | cons q ps =>
      obtain ⟨hpq, hqs⟩ := List.isChain_cons_cons.mp hj
      have hq : 2 ≤ q.length := hl q (by simp)
      have h : EndMatches p (segmentWord (q :: ps)) := hpq.trans (segmentWord_head?_cons ps hq).symm
      rw [segmentWord_cons_cons, wordEdges_dropLast_append h,
        ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hqs]
      rfl

/-- The open walk uses exactly the union of the segment edge sets. -/
theorem pedges_segmentWord {ps : List (List ℕ)} (hl : ∀ p ∈ ps, 2 ≤ p.length)
    (hj : ps.IsChain EndMatches) : pedges (segmentWord ps) = Union (ps.map pedges) := by
  ext q
  simp [pedges, wordEdges_segmentWord hl hj]

/-- Closing a matching chain introduces no extra edge when the last end meets the first start. -/
theorem cedges_segmentBody {ps : List (List ℕ)} (hl : ∀ p ∈ ps, 2 ≤ p.length)
    (hj : ps.IsChain EndMatches) (hc : ps.getLast?.bind List.getLast? = ps.head?.bind List.head?) :
    cedges (segmentBody ps) = Union (ps.map pedges) := by
  rw [cedges, segmentBody_head? hl, ← hc]
  exact pedges_segmentWord hl hj

theorem length_segmentBody (ps : List (List ℕ)) :
    (segmentBody ps).length = (ps.map (fun p => p.length - 1)).sum := by
  simp only [segmentBody, List.length_flatMap, List.length_dropLast]

theorem nodup_segmentBody {ps : List (List ℕ)} (hn : ∀ p ∈ ps, p.Nodup)
    (hd : ps.Pairwise (fun p q => p.dropLast.Disjoint q.dropLast)) : (segmentBody ps).Nodup :=
  List.nodup_flatMap.mpr ⟨fun p hp => (hn p hp).sublist p.dropLast_sublist, hd⟩

/-- Glue a cyclic list of paths. Distinct segments may meet at joints: only their
half-open vertex lists must be disjoint. The final length test counts *edges*.
There is no separate edge-disjointness or nonemptiness assumption. -/
theorem cyclePiece_of_segments {ps : List (List ℕ)}
    (hp : ∀ p ∈ ps, p.Nodup ∧ 2 ≤ p.length) (hj : ps.IsChain EndMatches)
    (hc : ps.getLast?.bind List.getLast? = ps.head?.bind List.head?)
    (hd : ps.Pairwise (fun p q => p.dropLast.Disjoint q.dropLast))
    (hl : 3 ≤ (ps.map (fun p => p.length - 1)).sum) : CyclePiece (Union (ps.map pedges)) :=
  ⟨segmentBody ps, nodup_segmentBody (fun p h => (hp p h).1) hd, length_segmentBody ps ▸ hl,
    (cedges_segmentBody (fun p h => (hp p h).2) hj hc).symm⟩

/-- The single cyclic-chain condition obtained by appending the first segment again
is equivalent to the open-chain and wrap conditions used in the gluing lemmas. -/
theorem cyclic_endMatches_iff (ps : List (List ℕ)) :
    (ps ++ ps.head?.toList).IsChain EndMatches ↔ ps.IsChain EndMatches ∧
      ps.getLast?.bind List.getLast? = ps.head?.bind List.head? := by
  rw [List.isChain_append]
  cases ps with
  | nil => simp
  | cons p ps => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil p ps),
      EndMatches]

/-- The very same hypotheses also give a *tiling* of the cycle by segment edge sets,
so an edge cannot have been consumed by two different segments. -/
theorem tiles_of_segments {ps : List (List ℕ)}
    (hp : ∀ p ∈ ps, p.Nodup ∧ 2 ≤ p.length) (hj : ps.IsChain EndMatches)
    (hc : ps.getLast?.bind List.getLast? = ps.head?.bind List.head?)
    (hd : ps.Pairwise (fun p q => p.dropLast.Disjoint q.dropLast))
    (hl : 3 ≤ (ps.map (fun p => p.length - 1)).sum) : Tiles (ps.map pedges) (cedges (segmentBody ps)) := by
  have hs (p) (h : p ∈ ps) := (hp p h).2
  have hn : (ps.flatMap wordEdges).Nodup := by
    rw [← wordEdges_segmentWord hs hj, segmentWord, hc, ← segmentBody_head? hs]
    exact nodup_wordEdges_close (nodup_segmentBody (fun p h => (hp p h).1) hd) (length_segmentBody ps ▸ hl)
  refine ⟨List.pairwise_map.mpr ((List.nodup_flatMap.mp hn).2.imp ?_), (cedges_segmentBody hs hj hc).symm⟩
  intro a b hab
  exact Finset.disjoint_left.mpr fun _ ha hb => hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

end SegmentChains
end E184
