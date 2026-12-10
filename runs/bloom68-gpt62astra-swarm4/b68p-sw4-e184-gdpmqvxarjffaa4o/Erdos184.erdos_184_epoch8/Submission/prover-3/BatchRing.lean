import Submission.EarDefs

/-!
# Turning one matching batch of short ears into a ring

`EG.BatchRing.rings` keeps the entire batch when the clusters agree, and the
largest even prefix otherwise. In the latter case only odd-indexed ears are
reversed. `leftovers` splits the omitted ear, if any, into single edges.
`pack` supplies a `Spec` for these two lists, and `pack_finset` takes a family
on a finite index set. The certificate's `sum_endpoint_load` counts both ends
of the actual cyclic jobs. Indices are occurrences; nothing is deduplicated.
-/

namespace EG.BatchRing

universe u v w
variable {V : Type u} {C : Type v}

/-- The two endpoint occurrences of an input ear. -/
def ends (a : Segment V) : List V := [a.src, a.dst]

private theorem word_reverse (a : Segment V) : a.reverse.word = a.word.reverse := by
  simp [Segment.reverse, Segment.word, List.reverse_cons]

private theorem word_reverse_perm (a : Segment V) : a.reverse.word.Perm a.word := by
  rw [word_reverse]; exact List.reverse_perm _

private theorem short_reverse (a : Segment V) : a.reverse.Short ↔ a.Short := by
  simp only [Segment.Short, word_reverse]
  simp [Segment.reverse]

private theorem links_snoc (l : List V) (x y : V) :
    links (l ++ [x, y]) = links (l ++ [x]) ++ [s(x, y)] := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    cases l with
    | nil => rfl
    | cons w l => exact congrArg (s(z, w) :: ·) ih

private theorem links_reverse : ∀ l : List V, links l.reverse = (links l).reverse
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => by
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      links_snoc, ← List.reverse_cons, links_reverse (y :: t)]
    change (links (y :: t)).reverse ++ [s(y, x)] = (s(x, y) :: links (y :: t)).reverse
    rw [List.reverse_cons, Sym2.eq_swap (a := y) (b := x)]

private theorem edges_reverse_perm (a : Segment V) : a.reverse.edges.Perm a.edges := by
  rw [Segment.edges, word_reverse, links_reverse]
  exact List.reverse_perm _

/-- Split an ear into two-vertex words, one for each consecutive edge. -/
def splitEdges (a : Segment V) : List (List V) :=
  a.word.zipWith (fun x y => [x, y]) a.word.tail

private theorem links_zipPairs : ∀ l : List V,
    (l.zipWith (fun x y => [x, y]) l.tail).flatMap links = links l
  | [] => rfl
  | [_] => rfl
  | x :: y :: t => congrArg (s(x, y) :: ·) (links_zipPairs (y :: t))

@[simp] theorem splitEdges_links (a : Segment V) : (splitEdges a).flatMap links = a.edges :=
  links_zipPairs a.word

private theorem singleton_zipPairs : ∀ (l : List V), l.Nodup →
    ∀ p ∈ l.zipWith (fun x y => [x, y]) l.tail, ∃ x y, p = [x, y] ∧ x ≠ y
  | [], _ => by simp
  | [_], _ => by simp
  | x :: y :: t, hn => by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | ht
    · exact ⟨x, y, rfl, fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self ..)⟩
    · exact singleton_zipPairs (y :: t) (List.nodup_cons.mp hn).2 p ht

/-- Legality is specifically the single-edge alternative, not just `EG.Legal`. -/
theorem splitEdges_singleton {a : Segment V} (ha : a.Short) :
    ∀ p ∈ splitEdges a, ∃ x y, p = [x, y] ∧ x ≠ y := singleton_zipPairs _ ha.1

@[simp] theorem length_splitEdges (a : Segment V) : (splitEdges a).length = a.mid.length + 1 := by
  simp [splitEdges, Segment.word]

section Pack
variable [DecidableEq C]

/-- Number of ears that go in the ring; the difference is either zero or one. -/
def used (c d : C) (n : ℕ) : ℕ := if c = d then n else n - n % 2

theorem used_le (c d : C) (n : ℕ) : used c d n ≤ n := by
  unfold used; split <;> omega

theorem used_even {c d : C} (h : c ≠ d) (n : ℕ) : used c d n % 2 = 0 := by
  simp only [used, if_neg h]; omega

theorem unused_eq (c d : C) (n : ℕ) : n - used c d n = if c = d then 0 else n % 2 := by
  unfold used; split <;> omega

/-- Ring on a nonempty retained prefix. Region `i` belongs to the route *after* ear `i`. -/
def makeRing (c d : C) (B : List (Segment V)) (h : 0 < B.length) : EarRing V C where
  n := B.length
  pos := h
  ears i := if c = d ∨ i.val % 2 = 0 then B.get i else (B.get i).reverse
  reg i := if c = d ∨ i.val % 2 = 0 then d else c

/-- Zero or one rings. No inhabitant of `V` is required in the empty case. -/
def rings (c d : C) (A : List (Segment V)) : List (EarRing V C) :=
  let B := A.take (used c d A.length)
  if h : 0 < B.length then [makeRing c d B h] else []

/-- Single-edge words obtained from the omitted suffix (empty, or the last ear). -/
def leftovers (c d : C) (A : List (Segment V)) : List (List V) :=
  (A.drop (used c d A.length)).flatMap splitEdges

@[simp] theorem length_take_used (c d : C) (A : List (Segment V)) :
    (A.take (used c d A.length)).length = used c d A.length := by
  simp [Nat.min_eq_left (used_le c d A.length)]

/-- Unpacks the exact order, orientations and region labels via `makeRing`. -/
theorem mem_rings_iff {c d : C} {A : List (Segment V)} {r : EarRing V C} :
    r ∈ rings c d A ↔ ∃ h, r = makeRing c d (A.take (used c d A.length)) h := by
  unfold rings; dsimp only; split
  next h =>
    rw [List.mem_singleton]
    exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  next h => exact ⟨fun hn => (List.not_mem_nil hn).elim, fun ⟨p, _⟩ => (h p).elim⟩

theorem length_rings (c d : C) (A : List (Segment V)) :
    (rings c d A).length = if used c d A.length = 0 then 0 else 1 := by
  unfold rings; dsimp only; split <;> rename_i h <;> rw [length_take_used] at h <;> simp [*] <;> omega

private theorem pack_perm (c d : C) (B : List (Segment V)) (h : 0 < B.length)
    {α : Type w} (f : Segment V → List α) (hf : ∀ a, (f a.reverse).Perm (f a)) :
    ((List.ofFn (makeRing c d B h).ears).flatMap f).Perm (B.flatMap f) := by
  calc
    ((List.ofFn (makeRing c d B h).ears).flatMap f).Perm ((List.ofFn B.get).flatMap f) := by
      simp only [List.ofFn_eq_map, List.flatMap_map]
      apply List.Perm.flatMap_left
      intro i _
      dsimp only [Function.comp_apply, makeRing]
      split <;> first | exact List.Perm.refl _ | exact hf _
    _ = _ := by rw [List.ofFn_get]

private theorem makeRing_good (K : C → Finset V) (c d : C) (B : List (Segment V))
    (h : 0 < B.length) (hpar : c = d ∨ B.length % 2 = 0)
    (hn : (B.flatMap Segment.word).Nodup) (hs : ∀ a ∈ B, a.Short)
    (hd : ∀ a ∈ B, a.src ∈ K c ∧ a.dst ∈ K d) : (makeRing c d B h).Good K := by
  refine ⟨(pack_perm c d B h Segment.word word_reverse_perm).nodup_iff.mpr hn, ?_⟩
  intro i
  let r := makeRing c d B h
  let j := r.succ i
  change (r.ears i).Short ∧ (r.ears i).dst ∈ K (r.reg i) ∧ (r.ears j).src ∈ K (r.reg i)
  have hi := hs _ (List.get_mem B i)
  obtain ⟨hsi, hdi⟩ := hd _ (List.get_mem B i)
  obtain ⟨hsj, hdj⟩ := hd _ (List.get_mem B j)
  by_cases hc : c = d
  · subst d; simp only [r, makeRing, true_or, if_true]; exact ⟨hi, hdi, hsj⟩
  have hj : j.val % 2 = (i.val + 1) % 2 :=
    Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero (hpar.resolve_left hc))
  by_cases hp : i.val % 2 = 0
  · have hq : j.val % 2 ≠ 0 := by omega
    simp only [r, makeRing, hc, false_or, hp, hq, if_true, if_false]
    exact ⟨hi, hdi, hdj⟩
  · have hq : j.val % 2 = 0 := by omega
    simp only [r, makeRing, hc, false_or, hp, hq, if_false, if_true]
    exact ⟨(short_reverse _).mpr hi, hsi, hsj⟩

/-- Goodness needs just occurrence-wise matching, shortness, and the common orientation.
The cluster sets need not form a partition. -/
theorem rings_good {K : C → Finset V} {c d : C} {A : List (Segment V)}
    (hs : ∀ a ∈ A, a.Short) (hm : A.Pairwise (fun a b => a.word.Disjoint b.word))
    (hd : ∀ a ∈ A, a.src ∈ K c ∧ a.dst ∈ K d) : ∀ r ∈ rings c d A, r.Good K := by
  intro r hr
  obtain ⟨h, rfl⟩ := mem_rings_iff.mp hr
  have ht := List.take_sublist (used c d A.length) A
  apply makeRing_good K _ _ _ h
  · by_cases e : c = d
    · exact Or.inl e
    · exact Or.inr (by rw [length_take_used, used_even e])
  · exact (List.nodup_flatMap.mpr ⟨fun a ha => (hs a ha).1, hm⟩).sublist (ht.flatMap _)
  · exact fun a ha => hs a (ht.subset ha)
  · exact fun a ha => hd a (ht.subset ha)

theorem leftovers_singleton {c d : C} {A : List (Segment V)} (hs : ∀ a ∈ A, a.Short) :
    ∀ p ∈ leftovers c d A, ∃ x y, p = [x, y] ∧ x ≠ y := by
  intro p hp
  obtain ⟨a, ha, hap⟩ := List.mem_flatMap.mp hp
  exact splitEdges_singleton (hs _ ((List.drop_sublist ..).subset ha)) _ hap

/-- Total number of ring requests, one after each retained ear. -/
theorem sum_n (c d : C) (A : List (Segment V)) :
    ((rings c d A).map EarRing.n).sum = used c d A.length := by
  unfold rings; dsimp only; split
  · simp [makeRing, Nat.min_eq_left (used_le c d A.length)]
  · rename_i h; rw [length_take_used] at h; simp [Nat.eq_zero_of_not_pos h]

private theorem rings_perm (c d : C) (A : List (Segment V)) {α : Type w}
    (f : Segment V → List α) (hf : ∀ a, (f a.reverse).Perm (f a)) :
    ((rings c d A).flatMap fun r => (List.ofFn r.ears).flatMap f).Perm
      ((A.take (used c d A.length)).flatMap f) := by
  unfold rings; dsimp only; split
  next h => simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    pack_perm c d _ h f hf
  next h => rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h)]; rfl

/-- The whole (static forbidden) vertex footprint is exactly that of the retained ears,
up to permutation, not merely inclusion of the underlying sets. -/
theorem vertices_perm (c d : C) (A : List (Segment V)) :
    ((rings c d A).flatMap EarRing.vertices).Perm ((A.take (used c d A.length)).flatMap Segment.word) :=
  rings_perm c d A Segment.word word_reverse_perm

theorem vertices_subperm (c d : C) (A : List (Segment V)) :
    ((rings c d A).flatMap EarRing.vertices).Subperm (A.flatMap Segment.word) :=
  (vertices_perm c d A).subperm.trans (((List.take_sublist ..).flatMap _).subperm)

private theorem sum_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    (l.map (fun a => (↑(f a) : Multiset β))).sum = ↑(l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, ih, Multiset.coe_add]

omit [DecidableEq C] in
private theorem sum_ring_edges (R : List (EarRing V C)) :
    (R.map EarRing.edges).sum = ↑(R.flatMap fun r => (List.ofFn r.ears).flatMap Segment.edges) :=
  sum_flatMap R _

/-- Every edge occurrence, including those of the split ear, is accounted for exactly once. -/
theorem edges_eq (c d : C) (A : List (Segment V)) :
    ((rings c d A).map EarRing.edges).sum + (↑((leftovers c d A).flatMap links) : Multiset (Sym2 V)) =
      ↑(A.flatMap Segment.edges) := by
  rw [sum_ring_edges, Multiset.coe_add, Multiset.coe_eq_coe]
  simp only [leftovers, List.flatMap_assoc, splitEdges_links]
  exact ((rings_perm c d A Segment.edges edges_reverse_perm).append_right _).trans
    (by rw [← List.flatMap_append, List.take_append_drop])

private theorem flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Only an odd, mixed batch can have leftovers, and even then their cost is at most two. -/
theorem leftovers_bound {c d : C} {A : List (Segment V)} (hs : ∀ a ∈ A, a.Short) :
    (leftovers c d A).length ≤ 2 * (A.length - used c d A.length) := by
  simpa only [leftovers, List.length_drop] using
    flatMap_length_le (A.drop (used c d A.length)) splitEdges 2 (fun a ha => by
      have h := (hs a ((List.drop_sublist ..).subset ha)).2
      rw [length_splitEdges]; omega)

theorem leftovers_nil {c d : C} {A : List (Segment V)} (h : c = d ∨ A.length % 2 = 0) :
    leftovers c d A = [] := by
  have hu : used c d A.length = A.length := by rcases h with h | h <;> simp [used, h]
  simp [leftovers, hu]

end Pack

section Jobs
variable [DecidableEq V]

/-- Actual request after ear `i`. `ban` excludes the entire ring footprint from route interiors. -/
def job (r : EarRing V C) (b : ℕ) (i : Fin r.n) : RouteJob V C :=
  ⟨(r.ears i).dst, (r.ears (r.succ i)).src, r.reg i, b, r.vertices.toFinset⟩

/-- Request list with an externally supplied batch label. -/
def jobs (R : List (EarRing V C)) (b : ℕ) : List (RouteJob V C) :=
  R.flatMap fun r => List.ofFn (job r b)

/-- Both endpoint occurrences of a route request. -/
def jobEnds (j : RouteJob V C) : List V := [j.src, j.dst]

@[simp] theorem length_jobs (R : List (EarRing V C)) (b : ℕ) :
    (jobs R b).length = (R.map EarRing.n).sum := by simp [jobs, List.length_flatMap]

omit [DecidableEq V] in
private theorem pair_perm_maps {ι : Type*} (l : List ι) (f g : ι → V) :
    (l.flatMap fun i => [f i, g i]).Perm (l.map f ++ l.map g) := by
  simpa only [← List.map_eq_flatMap] using (List.map_append_flatMap_perm l f (fun i => [g i])).symm

omit [DecidableEq V] in
private theorem succ_eq_rotate (r : EarRing V C) (i : Fin r.n) : r.succ i = finRotate r.n i := by
  have : NeZero r.n := ⟨Nat.ne_of_gt r.pos⟩
  rw [finRotate_apply]
  apply Fin.ext
  change (i.val + 1) % r.n = (i.val + 1 % r.n) % r.n
  rw [Nat.add_mod_mod]

/-- Cyclic successor permutes the sources. Thus the jobs use every oriented ear destination
and every oriented ear source exactly once, including on a ring of size one. -/
theorem ring_jobEnds_perm (r : EarRing V C) (b : ℕ) :
    ((List.ofFn (job r b)).flatMap jobEnds).Perm ((List.ofFn r.ears).flatMap ends) := by
  let l := List.finRange r.n
  let s (i : Fin r.n) := (r.ears i).src
  let t (i : Fin r.n) := (r.ears i).dst
  have rot : (l.map fun i => s (r.succ i)).Perm (l.map s) := by
    simp only [succ_eq_rotate]
    simpa only [List.ofFn_eq_map, Function.comp_def, l] using (finRotate r.n).ofFn_comp_perm s
  simp only [List.ofFn_eq_map, List.flatMap_map]
  change (l.flatMap fun i => [t i, s (r.succ i)]).Perm (l.flatMap fun i => [s i, t i])
  exact (pair_perm_maps ..).trans (((List.Perm.refl _).append rot).trans
    (List.perm_append_comm.trans (pair_perm_maps l s t).symm))

/-- Exact multiplicity statement on jobs, before comparing the prefix with the whole input. -/
theorem jobEnds_perm [DecidableEq C] (c d : C) (A : List (Segment V)) (b : ℕ) :
    ((jobs (rings c d A) b).flatMap jobEnds).Perm ((A.take (used c d A.length)).flatMap ends) := by
  rw [jobs, List.flatMap_assoc]
  exact (List.Perm.flatMap_left _ (fun r _ => ring_jobEnds_perm r b)).trans
    (rings_perm c d A ends (fun a => List.Perm.swap _ _ []))

/-- A sum over the genuine cyclic jobs, not a count of all vertices occurring in the ears. -/
theorem count_jobEnds_eq_sum (R : List (EarRing V C)) (b : ℕ) (x : V) :
    ((jobs R b).flatMap jobEnds).count x = (R.map fun r => ∑ i : Fin r.n,
      ((if (r.ears i).dst = x then 1 else 0) +
       (if (r.ears (r.succ i)).src = x then 1 else 0))).sum := by
  simp [jobs, List.flatMap_assoc, List.count_flatMap, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, jobEnds, job, List.count_cons, Nat.add_comm]
  rfl

end Jobs
/-- Full certificate for the output lists. `form` fixes each retained ear *at its original
index* (possibly reversed); `endpoint_perm` counts endpoints of the actual cyclic requests. -/
structure Spec [DecidableEq V] [DecidableEq C] (K : C → Finset V) (c d : C)
    (A : List (Segment V)) (R : List (EarRing V C)) (P : List (List V)) : Prop where
  ring_count : R.length = if used c d A.length = 0 then 0 else 1
  form : ∀ r ∈ R, ∃ h, r = makeRing c d (A.take (used c d A.length)) h
  good : ∀ r ∈ R, r.Good K
  singleton : ∀ p ∈ P, ∃ x y, p = [x, y] ∧ x ≠ y
  leftover_cost : P.length ≤ 2 * (A.length - used c d A.length)
  edges : (R.map EarRing.edges).sum + (↑(P.flatMap links) : Multiset (Sym2 V)) = ↑(A.flatMap Segment.edges)
  vertex_perm : (R.flatMap EarRing.vertices).Perm ((A.take (used c d A.length)).flatMap Segment.word)
  request_count : (R.map EarRing.n).sum = used c d A.length
  endpoint_perm : ∀ b, ((jobs R b).flatMap jobEnds).Perm ((A.take (used c d A.length)).flatMap ends)

section Certificate
variable [DecidableEq V] [DecidableEq C]
variable {K : C → Finset V} {c d : C} {A : List (Segment V)} {R : List (EarRing V C)} {P : List (List V)}

namespace Spec

theorem one_ring (h : Spec K c d A R P) : R.length ≤ 1 := by rw [h.ring_count]; split <;> decide

theorem n_eq {r : EarRing V C} (h : Spec K c d A R P) (hr : r ∈ R) : r.n = used c d A.length := by
  obtain ⟨hp, rfl⟩ := h.form _ hr
  exact length_take_used ..

theorem mixed_even {r : EarRing V C} (h : Spec K c d A R P) (hr : r ∈ R) (hcd : c ≠ d) :
    Even r.n := by rw [Nat.even_iff, h.n_eq hr, used_even hcd]

theorem legal (h : Spec K c d A R P) : ∀ p ∈ P, Legal p := fun p hp => Or.inl (h.singleton p hp)

theorem leftovers_le (h : Spec K c d A R P) : P.length ≤ 2 := by
  have hp := h.leftover_cost
  rw [unused_eq] at hp; split at hp <;> omega

theorem no_leftovers (h : Spec K c d A R P) (he : c = d ∨ A.length % 2 = 0) : P = [] := by
  have hu : used c d A.length = A.length := by rcases he with e | e <;> simp [used, e]
  simpa [hu] using h.leftover_cost

/-- Two parts per glued ring (covers the one-ear digon) and one per leftover edge. -/
theorem budget (h : Spec K c d A R P) : 2 * R.length + P.length ≤ 4 := by
  have := h.one_ring; have := h.leftovers_le; omega

theorem leftover_part (h : Spec K c d A R P) : Part (↑(P.flatMap links) : Multiset (Sym2 V)) 2 :=
  ⟨P, h.legal, rfl, h.leftovers_le⟩

/-- Pay the singletons and use any two-part closure for each output ring. This combines
actual `Part` witnesses, with extra edge *multisets*, so no disjointness premise is needed. -/
theorem close (h : Spec K c d A R P) (extra : EarRing V C → Multiset (Sym2 V))
    (hc : ∀ r ∈ R, Part (r.edges + extra r) 2) :
    Part ((↑(A.flatMap Segment.edges) : Multiset (Sym2 V)) + (R.map extra).sum) 4 := by
  rw [← h.edges]
  cases R with
  | nil =>
    refine ⟨P, h.legal, by simp, h.leftovers_le.trans (by decide)⟩
  | cons r t =>
    have ht := h.one_ring
    simp only [List.length_cons] at ht
    obtain rfl : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨Q, hQ, he, hn⟩ := hc r (by simp)
    refine ⟨Q ++ P, ?_, ?_, by rw [List.length_append]; have := h.leftovers_le; omega⟩
    · intro p hp
      exact (List.mem_append.mp hp).elim (hQ p) (h.legal p)
    · simp only [List.flatMap_append, ← Multiset.coe_add, he, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      ac_rfl

theorem req_le (h : Spec K c d A R P) (b : ℕ) : (jobs R b).length ≤ A.length := by
  rw [length_jobs, h.request_count]; apply used_le

theorem vertex_footprint (h : Spec K c d A R P) :
    (R.flatMap EarRing.vertices).Subperm (A.flatMap Segment.word) :=
  h.vertex_perm.subperm.trans (((List.take_sublist ..).flatMap _).subperm)

theorem endpoint_footprint (h : Spec K c d A R P) (b : ℕ) :
    ((jobs R b).flatMap jobEnds).Subperm (A.flatMap ends) :=
  (h.endpoint_perm b).subperm.trans (((List.take_sublist ..).flatMap _).subperm)

/-- Load at `x` counts every occurrence, whether a job uses `x` as source or destination. -/
theorem endpoint_load (h : Spec K c d A R P) (b : ℕ) (x : V) :
    ((jobs R b).flatMap jobEnds).count x ≤ (A.map Segment.src).count x + (A.map Segment.dst).count x :=
  ((h.endpoint_footprint b).count_le x).trans_eq
    (((pair_perm_maps A Segment.src Segment.dst).count_eq x).trans List.count_append)

/-- The same bound as a literal sum of two endpoint-use indicators over the ring jobs. -/
theorem sum_endpoint_load (h : Spec K c d A R P) (x : V) :
    (R.map fun r => ∑ i : Fin r.n, ((if (r.ears i).dst = x then 1 else 0) +
      (if (r.ears (r.succ i)).src = x then 1 else 0))).sum ≤
      (A.map Segment.src).count x + (A.map Segment.dst).count x := by
  rw [← count_jobEnds_eq_sum R 0 x]; exact h.endpoint_load 0 x

/-- Each job is internal to its assigned cluster; its static ban stays inside the input
footprint and costs at most three vertices per retained ear. -/
theorem job_spec (h : Spec K c d A R P) {b : ℕ} {j : RouteJob V C} (hj : j ∈ jobs R b) :
    j.batch = b ∧ j.src ∈ K j.region ∧ j.dst ∈ K j.region ∧
      j.ban ⊆ (A.flatMap Segment.word).toFinset ∧ j.ban.card ≤ 3 * used c d A.length := by
  obtain ⟨r, hr, hj⟩ := List.mem_flatMap.mp hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  have hg := h.good r hr
  refine ⟨rfl, (hg.2 i).2.1, (hg.2 i).2.2, ?_, ?_⟩
  · intro v hv
    exact List.mem_toFinset.mpr (h.vertex_footprint.subset
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_toFinset.mp hv⟩))
  · apply r.vertices.toFinset_card_le.trans
    rw [← h.n_eq hr, ← List.length_ofFn (f := r.ears)]
    apply flatMap_length_le
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    have hm := (hg.2 k).1.2
    simp [Segment.word]; omega

end Spec

/-- Main list API: pack a matching batch, without any inhabitance or nonemptiness assumption. -/
theorem pack (K : C → Finset V) (c d : C) (A : List (Segment V))
    (hs : ∀ a ∈ A, a.Short) (hm : A.Pairwise (fun a b => a.word.Disjoint b.word))
    (hd : ∀ a ∈ A, a.src ∈ K c ∧ a.dst ∈ K d) :
    Spec K c d A (rings c d A) (leftovers c d A) where
  ring_count := length_rings ..
  form := fun _ hr => mem_rings_iff.mp hr
  good := rings_good hs hm hd
  singleton := leftovers_singleton hs
  leftover_cost := leftovers_bound hs
  edges := edges_eq ..
  vertex_perm := vertices_perm ..
  request_count := sum_n ..
  endpoint_perm := jobEnds_perm c d A

/-- Existential form of `pack`. -/
theorem rearrange (K : C → Finset V) (c d : C) (A : List (Segment V))
    (hs : ∀ a ∈ A, a.Short) (hm : A.Pairwise (fun a b => a.word.Disjoint b.word))
    (hd : ∀ a ∈ A, a.src ∈ K c ∧ a.dst ∈ K d) :
    ∃ R P, Spec K c d A R P := ⟨_, _, pack K c d A hs hm hd⟩

/-- Direct adapter for disjoint supports on a finite set of *indices*. Taking the list of
indices before mapping the ears keeps all multiplicities. -/
theorem pack_finset {ι : Type w} (K : C → Finset V) (c d : C) (I : Finset ι) (f : ι → Segment V)
    (hs : ∀ i ∈ I, (f i).Short)
    (hm : (↑I : Set ι).Pairwise (fun i j => Disjoint (f i).word.toFinset (f j).word.toFinset))
    (hd : ∀ i ∈ I, (f i).src ∈ K c ∧ (f i).dst ∈ K d) :
    let A := I.toList.map f
    Spec K c d A (rings c d A) (leftovers c d A) := by
  dsimp only
  apply pack
  · simpa only [List.forall_mem_map, Finset.mem_toList] using hs
  · rw [List.pairwise_map]
    refine I.nodup_toList.imp_of_mem ?_
    intro i j hi hj hij x hx hy
    exact Finset.disjoint_left.mp (hm (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) hij)
      (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  · simpa only [List.forall_mem_map, Finset.mem_toList] using hd

end Certificate

/-- Finset form of the edge multiset on the right of `Spec.edges` for `pack_finset`. -/
theorem edges_toList {ι : Type w} (I : Finset ι) (f : ι → Segment V) :
    (↑((I.toList.map f).flatMap Segment.edges) : Multiset (Sym2 V)) =
      ∑ i ∈ I, (↑(f i).edges : Multiset (Sym2 V)) := by
  rw [List.flatMap_map, ← sum_flatMap, Finset.sum_map_toList]

/-- Converts an endpoint count on the input enumeration to a count of actual indices. -/
theorem count_map_toList {ι : Type w} [DecidableEq V] (I : Finset ι) (f : ι → V) (x : V) :
    (I.toList.map f).count x = (I.filter fun i => f i = x).card := by
  classical
  rw [List.count_eq_countP, List.countP_map]
  simpa only [Finset.toList_toFinset, Function.comp_def, beq_eq_decide] using
    (I.nodup_toList.card_eq_countP (P := fun i => f i = x)).symm

end EG.BatchRing
