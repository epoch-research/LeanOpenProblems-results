import Submission.EG184.Glue184

/-!
# Cyclic jobs on physical vertices

`cyclicWalk` follows the leg at `i : Fin k` from port `i` to port `i + 1`
(modulo `k`), starting at port zero. Its edge **list** as well as its edge set
are computed below. `PrivateLegs` checks simplicity using only the individual
paths, their interiors, and the port embedding. A length bound or undirected
edge disjointness rules out the doubled single edge at arity two.

For designated gaps use `F : Filling G T gaps`. `F.edgeDisjoint` combines
checks on the three kinds of edge pairs; `F.realize` gives the cycle and
its exact edge set, and `F.toJob` keeps the data for batching. Alternatively
build a `Job` from `PrivateLegs` and a total length bound. For `jobs : ι → Job G`,
`isPacking_pieces` and `cost_le_jobs_add_cost_deleteEdges` use only edge
disjointness *between* jobs. The finite index type `ι` may be empty or a finset
subtype; arities and gap sets need not be uniform. The walk results need no
finiteness assumption on the host.
-/

open SimpleGraph

namespace EG184Work.CycleJobs184

variable {V : Type*} {G : SimpleGraph V}

section Linear

/-- Concatenate `n` matching walks in their given order. No simplicity or
nonemptiness hypotheses; the empty concatenation is the nil walk. -/
def linearWalk : {n : ℕ} → (v : Fin (n + 1) → V) →
    ((i : Fin n) → G.Walk (v i.castSucc) (v i.succ)) → G.Walk (v 0) (v (Fin.last n))
  | 0, _, _ => .nil
  | n + 1, v, p => (p 0).append (linearWalk (n := n) (fun i ↦ v i.succ) (fun i ↦ p i.succ))

variable {n : ℕ} (v : Fin (n + 1) → V) (p : (i : Fin n) → G.Walk (v i.castSucc) (v i.succ))

private theorem trace_linearWalk {α : Type*} (f : {a b : V} → G.Walk a b → List α)
    (h0 : ∀ a : V, f (.nil : G.Walk a a) = [])
    (ha : ∀ {a b c : V} (s : G.Walk a b) (t : G.Walk b c), f (s.append t) = f s ++ f t) :
    f (linearWalk v p) = (List.ofFn fun i ↦ f (p i)).flatten := by
  induction n with
  | zero => simp [linearWalk, h0]
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    exact (ha (p 0) (linearWalk (fun i : Fin (n + 1) ↦ v i.succ) (fun i ↦ p i.succ))).trans
      (congrArg (f (p 0) ++ ·) (ih _ _))

theorem edges_linearWalk :
    (linearWalk v p).edges = (List.ofFn fun i ↦ (p i).edges).flatten :=
  trace_linearWalk v p Walk.edges (fun _ ↦ rfl) Walk.edges_append

theorem tail_support_linearWalk :
    (linearWalk v p).support.tail = (List.ofFn fun i ↦ (p i).support.tail).flatten :=
  trace_linearWalk v p (fun s ↦ s.support.tail) (fun _ ↦ rfl) Walk.tail_support_append

theorem length_linearWalk : (linearWalk v p).length = ∑ i, (p i).length := by
  induction n with
  | zero => simp [linearWalk]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (Walk.length_append (p 0) (linearWalk (fun i : Fin (n + 1) ↦ v i.succ)
      (fun i ↦ p i.succ))).trans (congrArg ((p 0).length + ·) (ih _ _))

end Linear

section Cyclic

variable {k : ℕ} [NeZero k]

/-- A leg for every transition, **including** the transition back to zero. -/
abbrev Legs (G : SimpleGraph V) (v : Fin k → V) :=
  (i : Fin k) → G.Walk (v i) (v (i + 1))

private def boundary (v : Fin k → V) (i : Fin (k + 1)) : V := v (Fin.ofNat k i.val)

private def unroll (v : Fin k → V) (p : Legs G v) (i : Fin k) :
    G.Walk (boundary v i.castSucc) (boundary v i.succ) :=
  (p i).copy (congrArg v (Fin.ofNat_val_eq_self i).symm) (congrArg v (Fin.add_ofNat i 1))

variable (v : Fin k → V) (p : Legs G v)

/-- Concatenate the prescribed legs once around the template. -/
def cyclicWalk : G.Walk (v 0) (v 0) :=
  (linearWalk (boundary v) (unroll v p)).copy (by simp [boundary]) (by simp [boundary])

theorem edges_cyclicWalk :
    (cyclicWalk v p).edges = (List.ofFn fun i ↦ (p i).edges).flatten := by
  have hu (i : Fin k) : (unroll v p i).edges = (p i).edges := Walk.edges_copy (p i) _ _
  simp only [cyclicWalk, Walk.edges_copy, edges_linearWalk, hu]

theorem tail_support_cyclicWalk :
    (cyclicWalk v p).support.tail = (List.ofFn fun i ↦ (p i).support.tail).flatten := by
  have hu (i : Fin k) : (unroll v p i).support = (p i).support := Walk.support_copy (p i) _ _
  simp only [cyclicWalk, Walk.support_copy, tail_support_linearWalk, hu]

theorem length_cyclicWalk : (cyclicWalk v p).length = ∑ i, (p i).length := by
  have hu (i : Fin k) : (unroll v p i).length = (p i).length := Walk.length_copy (p i) _ _
  simp only [cyclicWalk, Walk.length_copy, length_linearWalk, hu]

/-- No edges are discarded or added by closing the ring. -/
theorem edgeSet_cyclicWalk : (cyclicWalk v p).edgeSet = ⋃ i, (p i).edgeSet := by
  ext e
  simp [Walk.mem_edgeSet, edges_cyclicWalk]

omit [NeZero k] in
private theorem nodup_flatten_ofFn {α : Type*} (f : Fin k → List α)
    (hf : ∀ i, (f i).Nodup) (hd : Pairwise fun i j ↦ (f i).Disjoint (f j)) :
    (List.ofFn f).flatten.Nodup :=
  List.nodup_flatten.mpr ⟨List.forall_mem_ofFn_iff.mpr hf,
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hd hij.ne⟩

/-- Local edge checks suffice to ensure that the entire circular walk is a trail. -/
theorem isTrail_cyclicWalk (ht : ∀ i, (p i).IsTrail)
    (hd : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) : (cyclicWalk v p).IsTrail := by
  constructor
  rw [edges_cyclicWalk]
  exact nodup_flatten_ofFn _ (fun i ↦ (ht i).edges_nodup) fun _ _ hij ↦
    List.disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (hd hij) hi hj

end Cyclic

/-- The vertices of a segment other than its two ends. For `IsPath` walks
this is precisely the set of internal vertices. -/
def interior {a b : V} (p : G.Walk a b) : Set V := {x | x ∈ p.support ∧ x ≠ a ∧ x ≠ b}

@[simp] theorem interior_toWalk {a b : V} (h : G.Adj a b) : interior h.toWalk = ∅ := by
  ext x
  simp [interior, SimpleGraph.Adj.toWalk]
  tauto

private theorem end_or_interior {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support.tail) : x = b ∨ x ∈ interior p := by
  refine or_iff_not_imp_left.mpr fun hxb ↦ ⟨p.mem_support_iff.mpr (.inr hx), ?_, hxb⟩
  have hn := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hn
  exact fun hxa ↦ hn.1 (hxa ▸ hx)

variable {k : ℕ} [NeZero k]

/-- The only vertex-separation hypotheses: each open interior avoids all ports,
and open interiors are pairwise disjoint **within this job**. -/
structure PrivateLegs (v : Fin k ↪ V) (p : Legs G v) : Prop where
  simple : ∀ i, (p i).IsPath
  avoid : ∀ i, Disjoint (interior (p i)) (Set.range v)
  separate : Pairwise fun i j ↦ Disjoint (interior (p i)) (interior (p j))

variable {v : Fin k ↪ V} {p : Legs G v}

/-- Each support tail owns its finishing port, but not its starting port.
Modular successor is injective, so finishing ports are distinct as well. -/
theorem PrivateLegs.nodup_tail (h : PrivateLegs v p) : (cyclicWalk v p).support.tail.Nodup := by
  rw [tail_support_cyclicWalk]
  apply nodup_flatten_ofFn _ (fun i ↦ (h.simple i).support_nodup.tail)
  intro i j hij
  apply List.disjoint_left.mpr
  intro x hi hj
  rcases end_or_interior (h.simple i) hi with ei | hi <;>
    rcases end_or_interior (h.simple j) hj with ej | hj
  · exact hij (add_right_cancel (v.injective (ei.symm.trans ej)))
  · exact Set.disjoint_left.mp (h.avoid j) hj ⟨_, ei.symm⟩
  · exact Set.disjoint_left.mp (h.avoid i) hi ⟨_, ej.symm⟩
  · exact Set.disjoint_left.mp (h.separate hij) hi hj

/-- With distinct ports and `k ≥ 2`, no separate hypothesis that each leg is
nonempty is needed. -/
theorem leg_length_pos (hk : 2 ≤ k) (p : Legs G v) (i : Fin k) : 0 < (p i).length := by
  apply Walk.not_nil_iff_lt_length.mp
  apply Walk.not_nil_of_ne
  intro he
  have he' : i + 1 = i + 0 := by simpa using (v.injective he).symm
  have := Fin.one_eq_zero_iff.mp (add_left_cancel he')
  omega

theorem arity_le_length (hk : 2 ≤ k) (p : Legs G v) : k ≤ (cyclicWalk v p).length := by
  rw [length_cyclicWalk]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ leg_length_pos hk p i) :
    (∑ _i : Fin k, 1) ≤ ∑ i, (p i).length)

/-- A length certificate alone suffices. In particular no edge-disjointness
proofs are needed when there are at least three distinct ports. -/
theorem PrivateLegs.isCycle_of_length (h : PrivateLegs v p) (hl : 3 ≤ ∑ i, (p i).length) :
    (cyclicWalk v p).IsCycle := by
  have hl' : 3 ≤ (cyclicWalk v p).length := (length_cyclicWalk v p).symm ▸ hl
  have hn := Walk.not_nil_iff_lt_length.mpr (by omega : 0 < (cyclicWalk v p).length)
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  exact ⟨.mk' (by rw [Walk.support_tail_of_not_nil _ hn]; exact h.nodup_tail), hl'⟩

/-- At arity at least three, the length certificate is automatic. -/
theorem PrivateLegs.isCycle_of_three_ports (h : PrivateLegs v p) (hk : 3 ≤ k) :
    (cyclicWalk v p).IsCycle := by
  apply h.isCycle_of_length
  rw [← length_cyclicWalk]
  exact hk.trans (arity_le_length (by omega) p)

/-- Version for an edge inventory already certified duplicate-free. -/
theorem PrivateLegs.isCycle_of_nodup (h : PrivateLegs v p) (hk : 2 ≤ k)
    (hd : (List.ofFn fun i ↦ (p i).edges).flatten.Nodup) : (cyclicWalk v p).IsCycle := by
  have hl := arity_le_length hk p
  have hn := Walk.not_nil_iff_lt_length.mpr (by omega : 0 < (cyclicWalk v p).length)
  exact ⟨⟨⟨by rwa [edges_cyclicWalk]⟩, fun eq ↦ hn (eq ▸ .nil)⟩, h.nodup_tail⟩

/-- Undirected edge disjointness substitutes for a length check, including at
`k = 2`. A two-edge out-and-back walk cannot satisfy the premise. -/
theorem PrivateLegs.isCycle_of_edgeDisjoint (h : PrivateLegs v p) (hk : 2 ≤ k)
    (hd : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) : (cyclicWalk v p).IsCycle := by
  apply h.isCycle_of_nodup hk
  rw [← edges_cyclicWalk v p]
  exact (isTrail_cyclicWalk v p (fun i ↦ (h.simple i).isTrail) hd).edges_nodup

/- Bundling jobs of possibly different arities -/

/-- Distinct physical ports, in circular order. The arity can vary with the job. -/
structure Ports (V : Type*) where
  k : ℕ
  two_le : 2 ≤ k
  port : Fin k ↪ V

instance (T : Ports V) : NeZero T.k := ⟨by have := T.two_le; omega⟩

/-- The physical unordered pair for transition `i` (not assumed adjacent at a gap). -/
def Ports.pair (T : Ports V) (i : Fin T.k) : Sym2 V := s(T.port i, T.port (i + 1))

/-- All the local data for one cycle, not a pre-existing cycle witness. Use
`.inl` to certify the total length, or `.inr` to certify edge disjointness. -/
structure Job (G : SimpleGraph V) where
  ports : Ports V
  leg : Legs G ports.port
  privateLegs : PrivateLegs ports.port leg
  safe : (3 ≤ ∑ i, (leg i).length) ∨ Pairwise fun i j ↦ Disjoint (leg i).edgeSet (leg j).edgeSet

namespace Job

variable (J : Job G)

/-- Physical resources charged to this job, specified without referring to the output walk. -/
def used : Set (Sym2 V) := ⋃ i, (J.leg i).edgeSet

/-- The realized closed walk on the original host. -/
def walk : G.Walk (J.ports.port 0) (J.ports.port 0) := cyclicWalk J.ports.port J.leg

theorem isCycle : J.walk.IsCycle := J.safe.elim J.privateLegs.isCycle_of_length
  (J.privateLegs.isCycle_of_edgeDisjoint J.ports.two_le)

theorem edgeSet_walk : J.walk.edgeSet = J.used := edgeSet_cyclicWalk _ _

/-- This includes a two-port job certified by edge disjointness rather than length. -/
theorem three_le_sum_length : 3 ≤ ∑ i, (J.leg i).length := by
  simpa only [walk, length_cyclicWalk] using J.isCycle.three_le_length

/-- One piece on exactly the vertices and edges of the job's walk. -/
def piece : G.Subgraph := J.walk.toSubgraph

theorem edgeSet_piece : J.piece.edgeSet = J.used := J.walk.edgeSet_toSubgraph.trans J.edgeSet_walk

theorem isPiece [Fintype V] : IsPiece J.piece := isPiece_cycle _ J.isCycle

/-- To check two jobs against each other it suffices to compare contributing
edges. Their ports and interiors need not be vertex-disjoint across jobs. -/
theorem disjoint_used_iff (K : Job G) : Disjoint J.used K.used ↔
    ∀ i j, Disjoint (J.leg i).edgeSet (K.leg j).edgeSet := by
  simp_rw [used, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]

end Job

/- Filling a designated set of gaps -/

/-- On ordinary transitions one supplies just adjacency. Only the gaps have
routes or obligations about internal vertices. -/
structure Filling (G : SimpleGraph V) (T : Ports V) (gaps : Finset (Fin T.k)) where
  ordinary : (i : {i : Fin T.k // i ∉ gaps}) → G.Adj (T.port i.val) (T.port (i.val + 1))
  route : (i : gaps) → G.Walk (T.port i.val) (T.port (i.val + 1))
  simple : ∀ i, (route i).IsPath
  avoid : ∀ i, Disjoint (interior (route i)) (Set.range T.port)
  separate : Pairwise fun i j ↦ Disjoint (interior (route i)) (interior (route j))

namespace Filling

variable {T : Ports V} {gaps : Finset (Fin T.k)} (F : Filling G T gaps)

/-- On gaps use the actual paths; elsewhere use a single copy of the physical edge. -/
def leg : Legs G T.port := fun i ↦
  if hi : i ∈ gaps then F.route ⟨i, hi⟩ else (F.ordinary ⟨i, hi⟩).toWalk

@[simp] theorem leg_of_mem {i} (hi : i ∈ gaps) : F.leg i = F.route ⟨i, hi⟩ := dif_pos hi

@[simp] theorem leg_of_notMem {i} (hi : i ∉ gaps) : F.leg i = (F.ordinary ⟨i, hi⟩).toWalk :=
  dif_neg hi

theorem edgeSet_leg_of_notMem {i} (hi : i ∉ gaps) : (F.leg i).edgeSet = {T.pair i} := by
  simp [hi, Ports.pair, Adj.toWalk]

theorem privateLegs : PrivateLegs T.port F.leg := by
  constructor
  · intro i
    by_cases hi : i ∈ gaps
    · rw [F.leg_of_mem hi]; exact F.simple _
    · rw [F.leg_of_notMem hi]; exact Adj.isPath_toWalk _
  · intro i
    by_cases hi : i ∈ gaps
    · rw [F.leg_of_mem hi]; exact F.avoid _
    · simp [hi]
  · intro i j hij
    by_cases hi : i ∈ gaps <;> by_cases hj : j ∈ gaps
    · rw [F.leg_of_mem hi, F.leg_of_mem hj]
      exact F.separate (fun he ↦ hij (congrArg Subtype.val he))
    all_goals simp [*]

/-- Separate ownership checks for gap/gap, gap/ordinary, and ordinary/ordinary.
In particular oppositely oriented copies of the same host edge are *not* distinct. -/
theorem edgeDisjoint
    (hgg : Pairwise fun i j ↦ Disjoint (F.route i).edgeSet (F.route j).edgeSet)
    (hgo : ∀ (i : gaps) (j : {j : Fin T.k // j ∉ gaps}), T.pair j.val ∉ (F.route i).edgeSet)
    (hoo : Set.InjOn T.pair {i | i ∉ gaps}) :
    Pairwise fun i j ↦ Disjoint (F.leg i).edgeSet (F.leg j).edgeSet := by
  intro i j hij
  by_cases hi : i ∈ gaps <;> by_cases hj : j ∈ gaps
  · rw [F.leg_of_mem hi, F.leg_of_mem hj]
    exact hgg (fun he ↦ hij (congrArg Subtype.val he))
  · rw [F.leg_of_mem hi, F.edgeSet_leg_of_notMem hj, Set.disjoint_singleton_right]
    exact hgo ⟨i, hi⟩ ⟨j, hj⟩
  · rw [F.edgeSet_leg_of_notMem hi, F.leg_of_mem hj, Set.disjoint_singleton_left]
    exact hgo ⟨j, hj⟩ ⟨i, hi⟩
  · rw [F.edgeSet_leg_of_notMem hi, F.edgeSet_leg_of_notMem hj, Set.disjoint_singleton]
    exact fun he ↦ hij (hoo hi hj he)

/-- The specification of spent edges: union of gap traces and ordinary pairs. -/
def used : Set (Sym2 V) := (⋃ i : gaps, (F.route i).edgeSet) ∪
  Set.range (fun i : {i : Fin T.k // i ∉ gaps} ↦ T.pair i.val)

theorem iUnion_edgeSet_leg : (⋃ i, (F.leg i).edgeSet) = F.used := by
  ext e
  constructor
  · intro he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
    by_cases hg : i ∈ gaps
    · left
      exact Set.mem_iUnion.mpr ⟨⟨i, hg⟩, F.leg_of_mem hg ▸ hi⟩
    · right
      rw [F.edgeSet_leg_of_notMem hg, Set.mem_singleton_iff] at hi
      exact ⟨⟨i, hg⟩, hi.symm⟩
  · rintro (he | ⟨⟨i, hi⟩, rfl⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨i.val, by rwa [F.leg_of_mem i.prop]⟩
    · exact Set.mem_iUnion.mpr ⟨i, by rw [F.edgeSet_leg_of_notMem hi]; exact Set.mem_singleton _⟩

/-- Feed a filled template directly to the batching API. -/
def toJob (he : Pairwise fun i j ↦ Disjoint (F.leg i).edgeSet (F.leg j).edgeSet) : Job G :=
  ⟨T, F.leg, F.privateLegs, .inr he⟩

@[simp] theorem used_toJob (he) : (F.toJob he).used = F.used := F.iUnion_edgeSet_leg

/-- The actual host cycle with exactly the specified undirected edges. -/
theorem realize (he : Pairwise fun i j ↦ Disjoint (F.leg i).edgeSet (F.leg j).edgeSet) :
    (cyclicWalk T.port F.leg).IsCycle ∧ (cyclicWalk T.port F.leg).edgeSet = F.used :=
  ⟨(F.toJob he).isCycle, (edgeSet_cyclicWalk _ _).trans F.iUnion_edgeSet_leg⟩

end Filling

/- Batch cost on the original vertex labels -/

section Batch

variable {ι : Type*} [Fintype ι] (jobs : ι → Job G)

open scoped Classical

/-- The `Glue184` pieces from a family, including the empty family. -/
noncomputable def pieces : Finset G.Subgraph := Finset.univ.image fun j ↦ (jobs j).piece

theorem edgeUnion_pieces : (⋃ H ∈ pieces jobs, H.edgeSet) = ⋃ j, (jobs j).used := by
  change (⋃ H ∈ (↑(Finset.univ.image fun j ↦ (jobs j).piece) : Set G.Subgraph), H.edgeSet) = _
  rw [Finset.coe_image, Set.biUnion_image, Finset.coe_univ, Set.biUnion_univ]
  simp only [Job.edgeSet_piece]

theorem card_pieces_le : (pieces jobs).card ≤ Fintype.card ι :=
  Finset.card_image_le.trans_eq Finset.card_univ

variable [Fintype V]

theorem isPacking_pieces (hd : Pairwise fun i j ↦ Disjoint (jobs i).used (jobs j).used) :
    IsPacking (pieces jobs) := by
  constructor
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact (jobs i).isPiece
  · intro H hH K hK hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (jobs i).piece.edgeSet (jobs j).piece.edgeSet
    rw [Job.edgeSet_piece, Job.edgeSet_piece]
    exact hd (ne_of_apply_ne (fun i ↦ (jobs i).piece) hne)

/-- One unit per job, plus the cost of *any* exact remainder on ambient labels. -/
theorem cost_le_jobs_add_cost (hd : Pairwise fun i j ↦ Disjoint (jobs i).used (jobs j).used)
    {R : SimpleGraph V} (hRG : R ≤ G) (hR : R.edgeSet = G.edgeSet \ ⋃ j, (jobs j).used) :
    cost G ≤ Fintype.card ι + cost R :=
  (cost_le_card_add_cost_of_packing (isPacking_pieces jobs hd) hRG (by rwa [edgeUnion_pieces])).trans
    (Nat.add_le_add_right (card_pieces_le jobs) _)

/-- In particular, delete exactly the input edge inventory; no construction of
an auxiliary decomposition, renumbering of jobs, or vertex disjointness between jobs. -/
theorem cost_le_jobs_add_cost_deleteEdges
    (hd : Pairwise fun i j ↦ Disjoint (jobs i).used (jobs j).used) :
    cost G ≤ Fintype.card ι + cost (G.deleteEdges (⋃ j, (jobs j).used)) :=
  cost_le_jobs_add_cost jobs hd (deleteEdges_le _) (edgeSet_deleteEdges ..)

/-- Direct entry point for a dependent family of gap fillings. The deletion set
is the union of `Filling.used`, i.e. the specified gap paths and ordinary pairs. -/
theorem cost_le_fillings_add_cost_deleteEdges {T : ι → Ports V}
    {gaps : ∀ j, Finset (Fin (T j).k)} (F : ∀ j, Filling G (T j) (gaps j))
    (he : ∀ j, Pairwise fun a b ↦ Disjoint ((F j).leg a).edgeSet ((F j).leg b).edgeSet)
    (hd : Pairwise fun i j ↦ Disjoint (F i).used (F j).used) :
    cost G ≤ Fintype.card ι + cost (G.deleteEdges (⋃ j, (F j).used)) := by
  have h := cost_le_jobs_add_cost_deleteEdges (fun j ↦ (F j).toJob (he j))
    (by simpa only [Filling.used_toJob] using hd)
  simpa only [Filling.used_toJob] using h

end Batch

end EG184Work.CycleJobs184
