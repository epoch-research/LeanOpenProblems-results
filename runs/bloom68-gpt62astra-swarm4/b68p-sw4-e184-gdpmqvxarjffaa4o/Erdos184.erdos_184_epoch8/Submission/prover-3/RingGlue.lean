import Submission.EarDefs

/-!
# Gluing an ear ring

`Segment.ofWalk` expresses a route in the segment representation, without changing
its vertices or edges. `EarRing.part_glue` counts one cycle for a glued ring,
or two single-edge parts if closing the ring traverses a single edge twice.
-/

namespace EG

universe u v
variable {V : Type u}

namespace Segment
open SimpleGraph
variable {G : SimpleGraph V} {x y : V}

/-- The segment of a walk between distinct endpoints, with just the internal vertices in `mid`. -/
def ofWalk (p : G.Walk x y) (_hxy : x ≠ y) : Segment V :=
  ⟨x, p.support.tail.dropLast, y⟩

@[simp] theorem src_ofWalk (p : G.Walk x y) (hxy : x ≠ y) : (ofWalk p hxy).src = x := rfl
@[simp] theorem dst_ofWalk (p : G.Walk x y) (hxy : x ≠ y) : (ofWalk p hxy).dst = y := rfl

theorem mid_ofWalk (p : G.Walk x y) (hxy : x ≠ y) :
    (ofWalk p hxy).mid = p.support.tail.dropLast := rfl

@[simp] theorem word_ofWalk (p : G.Walk x y) (hxy : x ≠ y) :
    (ofWalk p hxy).word = p.support := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons h p => simp [word, ofWalk]

@[simp] theorem edges_ofWalk (p : G.Walk x y) (hxy : x ≠ y) :
    (ofWalk p hxy).edges = p.edges := by
  rw [edges, word_ofWalk, links, Walk.edges_eq_zipWith_support]

theorem edges_multiset_ofWalk (p : G.Walk x y) (hxy : x ≠ y) :
    (↑(ofWalk p hxy).edges : Multiset (Sym2 V)) = ↑p.edges := by rw [edges_ofWalk]

/-- In particular any upper bound on the route length also bounds `mid.length + 1`. -/
theorem length_mid_ofWalk (p : G.Walk x y) (hxy : x ≠ y) :
    (ofWalk p hxy).mid.length + 1 = p.length := by
  simpa [word] using congrArg List.length (word_ofWalk p hxy)

theorem nodup_word_ofWalk (p : G.Walk x y) (hxy : x ≠ y) (hp : p.IsPath) :
    (ofWalk p hxy).word.Nodup := by simpa using hp.support_nodup

/-- The interior of a path has no repetitions and contains neither endpoint. -/
theorem interior_ofWalk (p : G.Walk x y) (hxy : x ≠ y) (hp : p.IsPath) :
    (ofWalk p hxy).mid.Nodup ∧ x ∉ (ofWalk p hxy).mid ∧ y ∉ (ofWalk p hxy).mid := by
  have hw := nodup_word_ofWalk p hxy hp
  change (x :: ((ofWalk p hxy).mid ++ [y])).Nodup at hw
  obtain ⟨hx, ht⟩ := List.nodup_cons.mp hw
  obtain ⟨hm, _, hd⟩ := List.nodup_append'.mp ht
  exact ⟨hm, fun h ↦ hx (List.mem_append_left _ h), List.disjoint_singleton.mp hd⟩

theorem disjoint_mid_endpoints_ofWalk (p : G.Walk x y) (hxy : x ≠ y) (hp : p.IsPath) :
    (ofWalk p hxy).mid.Disjoint [x, y] := by
  obtain ⟨_, hx, hy⟩ := interior_ofWalk p hxy hp
  intro v hv hh
  rcases List.mem_cons.mp hh with rfl | h
  · exact hx hv
  · exact hy (List.mem_singleton.mp h ▸ hv)

/-- Transfers endpoint-excepted support predicates (e.g. a pool and forbidden set)
from the path to its segment's interior. -/
theorem mem_mid_ofWalk_iff (p : G.Walk x y) (hxy : x ≠ y) (hp : p.IsPath) (v : V) :
    v ∈ (ofWalk p hxy).mid ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by
  obtain ⟨_, hx, hy⟩ := interior_ofWalk p hxy hp
  rw [← word_ofWalk p hxy, word, src_ofWalk, dst_ofWalk]
  simp only [List.mem_cons, List.mem_append]
  grind

/-- Bundled route-support conversion. The canonical witness, if desired without a choice, is
`ofWalk p hxy`; its edge lists are equal even before taking the multiset quotient. -/
theorem exists_ofPath (p : G.Walk x y) (hp : p.IsPath) (hxy : x ≠ y) :
    ∃ q : Segment V, q.src = x ∧ q.dst = y ∧ q.mid = p.support.tail.dropLast ∧
      q.word = p.support ∧ (↑q.edges : Multiset (Sym2 V)) = ↑p.edges ∧ q.mid.Nodup ∧
      q.mid.Disjoint [x, y] ∧ q.mid.length + 1 = p.length :=
  ⟨ofWalk p hxy, rfl, rfl, rfl, word_ofWalk p hxy, edges_multiset_ofWalk p hxy,
    (interior_ofWalk p hxy hp).1, disjoint_mid_endpoints_ofWalk p hxy hp, length_mid_ofWalk p hxy⟩

end Segment

namespace EarRing
variable {C : Type v}

/-- Vertices in traversal order, *excluding* the repeated terminal vertex. Each ear contributes
its whole word, and the connecting route after it contributes just its interior. -/
def gluedVertices (r : EarRing V C) (q : Fin r.n → Segment V) : List V :=
  (List.finRange r.n).flatMap (fun i => (r.ears i).word ++ (q i).mid)

/-- The circular concatenation, based at the source of ear zero. -/
def gluedWord (r : EarRing V C) (q : Fin r.n → Segment V) : List V :=
  r.gluedVertices q ++ [(r.ears ⟨0, r.pos⟩).src]

theorem gluedVertices_perm (r : EarRing V C) (q : Fin r.n → Segment V) :
    (r.gluedVertices q).Perm (r.vertices ++ (List.ofFn q).flatMap Segment.mid) := by
  simpa only [gluedVertices, vertices, List.ofFn_eq_map, List.flatMap_map] using
    (List.flatMap_append_perm (List.finRange r.n) (fun i => (r.ears i).word)
      (fun i => (q i).mid)).symm

theorem nodup_gluedVertices (r : EarRing V C) (q : Fin r.n → Segment V)
    (hr : r.vertices.Nodup) (hm : ((List.ofFn q).flatMap Segment.mid).Nodup)
    (hd : r.vertices.Disjoint ((List.ofFn q).flatMap Segment.mid)) :
    (r.gluedVertices q).Nodup :=
  (r.gluedVertices_perm q).nodup_iff.mpr (List.nodup_append'.mpr ⟨hr, hm, hd⟩)

/-- Splice vertex words at a shared vertex without losing or repeating an edge occurrence. -/
private theorem links_splice (a : List V) (x : V) (b : List V) :
    links (a ++ x :: b) = links (a ++ [x]) ++ links (x :: b) := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    cases a with
    | nil => rfl
    | cons z a => exact congrArg (s(y, z) :: ·) ih

/-- A linear list of blocks, each represented by its initial vertex and its tail. The equality
`halign` aligns the two endpoint lists, including both boundary vertices. -/
private theorem chain_links {ι : Type*} (s : ι → V) (t : ι → List V) (d : ι → V)
    (l : List ι) (x z : V) (halign : l.map s ++ [z] = x :: l.map d) :
    ∃ b, l.flatMap (fun i => s i :: t i) ++ [z] = x :: b ∧
      links (x :: b) = l.flatMap (fun i => links ((s i :: t i) ++ [d i])) := by
  induction l generalizing x with
  | nil =>
    obtain rfl : z = x := (List.cons.inj halign).1
    exact ⟨[], rfl, rfl⟩
  | cons i l ih =>
    obtain ⟨rfl, ht⟩ := List.cons.inj halign
    obtain ⟨b, hword, he⟩ := ih (d i) ht
    refine ⟨t i ++ d i :: b, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.cons_append, List.append_assoc, hword]
    · exact (links_splice (s i :: t i) (d i) b).trans (by rw [he]; rfl)

/-- Listing the successors gives precisely the same order with its first vertex moved to the end. -/
private theorem map_succ_align (r : EarRing V C) (f : Fin r.n → V) :
    List.ofFn f ++ [f ⟨0, r.pos⟩] = f ⟨0, r.pos⟩ :: List.ofFn (fun i => f (r.succ i)) := by
  obtain ⟨n, hn, e, c⟩ := r
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    let next (i : Fin (n + 1)) : Fin (n + 1) := ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ hn⟩
    have hc (i : Fin n) : next i.castSucc = i.succ :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt))
    have hl : next (Fin.last n) = 0 := Fin.ext (Nat.mod_self (n + 1))
    change List.ofFn f ++ [f 0] = f 0 :: List.ofFn (fun i => f (next i))
    rw [List.ofFn_succ (f := f), List.ofFn_succ' (fun i => f (next i))]
    simp only [List.cons_append, List.concat_eq_append, hc, hl]

/-- Edge identity before passing to multisets: no edge is inserted at a join, and every edge
of each segment occurs in the assembled word in its original order. -/
theorem links_gluedWord (r : EarRing V C) (q : Fin r.n → Segment V)
    (hsrc : ∀ i, (q i).src = (r.ears i).dst)
    (hdst : ∀ i, (q i).dst = (r.ears (r.succ i)).src) :
    links (r.gluedWord q) =
      (List.finRange r.n).flatMap (fun i => (r.ears i).edges ++ (q i).edges) := by
  let s (i : Fin r.n) := (r.ears i).src
  let t (i : Fin r.n) := (r.ears i).mid ++ (r.ears i).dst :: (q i).mid
  let d (i : Fin r.n) := (q i).dst
  let z := s ⟨0, r.pos⟩
  have halign : (List.finRange r.n).map s ++ [z] = z :: (List.finRange r.n).map d := by
    simpa only [List.ofFn_eq_map, s, z, d, hdst] using map_succ_align r s
  have hb (i) : (r.ears i).word ++ (q i).mid = s i :: t i := by
    simp [Segment.word, s, t]
  have he (i) : links ((s i :: t i) ++ [d i]) = (r.ears i).edges ++ (q i).edges := by
    simpa only [Segment.edges, Segment.word, hsrc, s, t, d, List.cons_append,
      List.append_assoc] using links_splice ((r.ears i).src :: (r.ears i).mid) (r.ears i).dst
        ((q i).mid ++ [(q i).dst])
  obtain ⟨b, hword, hlinks⟩ := chain_links s t d (List.finRange r.n) z z halign
  unfold gluedWord gluedVertices
  simp_rw [hb]
  rw [hword, hlinks]
  simp only [he]

private theorem coe_flatMap_finRange {α : Type*} {n : ℕ} (f : Fin n → List α) :
    (↑((List.finRange n).flatMap f) : Multiset α) = ∑ i, (↑(f i) : Multiset α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ← Multiset.coe_add,
      ih, Fin.sum_univ_succ]

/-- Edge identity in the exact multiset representation of partitions. -/
theorem edges_gluedWord (r : EarRing V C) (q : Fin r.n → Segment V)
    (hsrc : ∀ i, (q i).src = (r.ears i).dst)
    (hdst : ∀ i, (q i).dst = (r.ears (r.succ i)).src) :
    (↑(links (r.gluedWord q)) : Multiset (Sym2 V)) =
      r.edges + ∑ i, (↑(q i).edges : Multiset (Sym2 V)) := by
  rw [r.links_gluedWord q hsrc hdst]
  simp only [edges, List.ofFn_eq_map, List.flatMap_map, coe_flatMap_finRange, ← Multiset.coe_add,
    Finset.sum_add_distrib]

/-- There really are at least two preterminal vertices: even the first ear contributes both
of its endpoints. This holds before imposing any simplicity hypotheses. -/
theorem gluedVertices_eq_cons (r : EarRing V C) (q : Fin r.n → Segment V) :
    ∃ t, r.gluedVertices q = (r.ears ⟨0, r.pos⟩).src :: t ∧ 0 < t.length := by
  obtain ⟨n, hn, e, c⟩ := r
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    change ∃ t, (List.finRange (n + 1)).flatMap (fun i => (e i).word ++ (q i).mid) =
      (e 0).src :: t ∧ 0 < t.length
    rw [List.finRange_succ, List.flatMap_cons]
    simp only [Segment.word, List.cons_append]
    refine ⟨_, rfl, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Except in the two-vertex case, the assembled word itself is a legal simple cycle. -/
theorem cycleSeq_gluedWord (r : EarRing V C) (q : Fin r.n → Segment V)
    (hn : (r.gluedVertices q).Nodup) (hlen : 3 ≤ (r.gluedVertices q).length) :
    CycleSeq (r.gluedWord q) := by
  obtain ⟨t, ht, _⟩ := r.gluedVertices_eq_cons q
  refine ⟨_, t, by rw [gluedWord, ht, List.cons_append], ht ▸ hn, ?_⟩
  simpa [ht] using hlen

private theorem part_of_closed (x : V) (t : List V) (hn : (x :: t).Nodup) (ht : 0 < t.length) :
    Part (↑(links (x :: (t ++ [x]))) : Multiset (Sym2 V)) 2 := by
  cases t with
  | nil => simp at ht
  | cons y ys =>
    cases ys with
    | nil =>
      -- The digon is not a `CycleSeq`. Pay for its two edge occurrences separately.
      have hxy : x ≠ y := by simpa using hn
      refine ⟨[[x, y], [y, x]], ?_, rfl, by simp⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl ⟨_, _, rfl, hxy⟩
      · obtain rfl := List.mem_singleton.mp hp
        exact Or.inl ⟨_, _, rfl, hxy.symm⟩
    | cons z zs =>
      refine ⟨[x :: ((y :: z :: zs) ++ [x])], ?_, by simp, by simp⟩
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact Or.inr ⟨_, _, rfl, hn, by simp⟩

/-- Closing an ear ring costs at most two pieces, with exactly the multiset sum of the ear
and connector edges. Shortness of the prescribed ears is not needed. -/
theorem part_glue (r : EarRing V C) (q : Fin r.n → Segment V)
    (hr : r.vertices.Nodup)
    (hsrc : ∀ i, (q i).src = (r.ears i).dst)
    (hdst : ∀ i, (q i).dst = (r.ears (r.succ i)).src)
    (hm : ((List.ofFn q).flatMap Segment.mid).Nodup)
    (hd : r.vertices.Disjoint ((List.ofFn q).flatMap Segment.mid)) :
    Part (r.edges + ∑ i, (↑(q i).edges : Multiset (Sym2 V))) 2 := by
  obtain ⟨t, ht, htlen⟩ := r.gluedVertices_eq_cons q
  have hn := r.nodup_gluedVertices q hr hm hd
  rw [← r.edges_gluedWord q hsrc hdst, gluedWord, ht, List.cons_append]
  exact part_of_closed _ t (ht ▸ hn) htlen

/-- Distinctness needed to ask the route oracle for a path. This works even when the ring has
only one ear: all destinations are disjoint from all sources. -/
theorem dst_ne_src (r : EarRing V C) (hr : r.vertices.Nodup) (i j : Fin r.n) :
    (r.ears i).dst ≠ (r.ears j).src := by
  let rest (a : Segment V) := a.mid ++ [a.dst]
  have h := List.map_append_flatMap_perm (List.ofFn r.ears) Segment.src rest
  have hsep := (List.nodup_append'.mp (h.symm.nodup hr)).2.2
  have hi : r.ears i ∈ List.ofFn r.ears := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hj : r.ears j ∈ List.ofFn r.ears := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hin : (r.ears i).dst ∈ (List.ofFn r.ears).flatMap rest :=
    List.mem_flatMap_of_mem hi List.mem_concat_self
  exact fun he => hsep (List.mem_map_of_mem hj) (he ▸ hin)

/-- The same bound, with per-request instead of flattened freshness hypotheses. -/
theorem part_glue_of_pairwise (r : EarRing V C) (q : Fin r.n → Segment V)
    (hr : r.vertices.Nodup)
    (hsrc : ∀ i, (q i).src = (r.ears i).dst)
    (hdst : ∀ i, (q i).dst = (r.ears (r.succ i)).src)
    (hm : ∀ i, (q i).mid.Nodup)
    (hsep : Pairwise fun i j => (q i).mid.Disjoint (q j).mid)
    (havoid : ∀ i, r.vertices.Disjoint (q i).mid) :
    Part (r.edges + ∑ i, (↑(q i).edges : Multiset (Sym2 V))) 2 := by
  apply r.part_glue q hr hsrc hdst
  · refine List.nodup_flatMap.mpr ⟨?_, List.pairwise_ofFn.mpr (fun _ _ hij => hsep hij.ne)⟩
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hm i
  · intro v hv hvm
    obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hvm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact havoid i hv h

/-- End-to-end version for paths returned by route oracles. Each request can use a different
allowed graph, and the conclusion counts the edge multisets of the walks themselves. -/
theorem part_glue_walks (r : EarRing V C) (hr : r.vertices.Nodup)
    {G : Fin r.n → SimpleGraph V}
    (p : (i : Fin r.n) → (G i).Walk (r.ears i).dst (r.ears (r.succ i)).src)
    (hp : ∀ i, (p i).IsPath)
    (hsep : Pairwise fun i j => (p i).support.tail.dropLast.Disjoint (p j).support.tail.dropLast)
    (havoid : ∀ i, r.vertices.Disjoint (p i).support.tail.dropLast) :
    Part (r.edges + ∑ i, (↑(p i).edges : Multiset (Sym2 V))) 2 := by
  let ne (i : Fin r.n) := r.dst_ne_src hr i (r.succ i)
  let q i := Segment.ofWalk (p i) (ne i)
  have hm (i) : (q i).mid.Nodup := (Segment.interior_ofWalk (p i) (ne i) (hp i)).1
  simpa only [q, Segment.edges_ofWalk] using
    r.part_glue_of_pairwise q hr (fun _ => rfl) (fun _ => rfl) hm hsep havoid

end EarRing
end EG
