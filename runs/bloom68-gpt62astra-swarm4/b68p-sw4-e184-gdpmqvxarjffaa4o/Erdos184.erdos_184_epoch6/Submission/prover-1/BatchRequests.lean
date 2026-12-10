import Submission.BatchDefs

/-!
# Requests for cyclic demand batches

Indices are **occurrences**, not demand values: two positions in the flattened list never
coalesce, even when they hold equal demands. A request goes from the end of its demand to
the start of the cyclically next demand in the same batch. An empty batch contributes no
indices; a singleton batch uses the two distinct ports of that one demand.
-/

namespace EG184

open SimpleGraph

variable {V X : Type*} {G : SimpleGraph V}

/-- A batch number and a position in that batch. -/
abbrev ReqIx (D : List (List (Demand G))) := Σ i : Fin D.length, Fin (D.get i).length

namespace ReqIx

variable {D : List (List (Demand G))}

/-- The original demand at this occurrence. -/
def demand (q : ReqIx D) : Demand G := (D.get q.1).get q.2

/-- The slot of a request is its batch. -/
def slot (q : ReqIx D) : Fin D.length := q.1

/-- Rotate each batch on its own; in particular no request changes slots. -/
def «next» : Equiv.Perm (ReqIx D) := Equiv.sigmaCongrRight fun i => finRotate (D.get i).length

def src (q : ReqIx D) : V := (demand q).b

def dst (q : ReqIx D) : V := (demand (ReqIx.next q)).a

@[simp] theorem slot_mk (i : Fin D.length) (j : Fin (D.get i).length) :
    slot (D := D) ⟨i, j⟩ = i := rfl

@[simp] theorem demand_mk (i : Fin D.length) (j : Fin (D.get i).length) :
    demand (D := D) ⟨i, j⟩ = (D.get i).get j := rfl

theorem next_apply (q : ReqIx D) : ReqIx.next q = ⟨q.1, finRotate _ q.2⟩ := rfl

@[simp] theorem next_mk (i : Fin D.length) (j : Fin (D.get i).length) :
    ReqIx.next (D := D) ⟨i, j⟩ = ⟨i, finRotate _ j⟩ := rfl

@[simp] theorem slot_next (q : ReqIx D) : slot (ReqIx.next q) = slot q := rfl

@[simp] theorem src_mk (i : Fin D.length) (j : Fin (D.get i).length) :
    src (D := D) ⟨i, j⟩ = ((D.get i).get j).b := rfl

@[simp] theorem dst_mk (i : Fin D.length) (j : Fin (D.get i).length) :
    dst (D := D) ⟨i, j⟩ = ((D.get i).get (finRotate _ j)).a := rfl

theorem src_eq (q : ReqIx D) : src q = (demand q).b := rfl

theorem dst_eq (q : ReqIx D) : dst q = (demand (ReqIx.next q)).a := rfl

@[simp] theorem next_fst (q : ReqIx D) : (ReqIx.next q).1 = q.1 := rfl

@[simp] theorem next_snd (q : ReqIx D) : (ReqIx.next q).2 = finRotate _ q.2 := rfl

/-- Inclusion of a single batch's occurrence type into the global request type. -/
def inSlot (i : Fin D.length) : Fin (D.get i).length ↪ ReqIx D :=
  Function.Embedding.sigmaMk (β := fun k : Fin D.length => Fin (D.get k).length) i

@[simp] theorem inSlot_apply (i : Fin D.length) (j : Fin (D.get i).length) :
    inSlot (D := D) i j = ⟨i, j⟩ := rfl

@[simp] theorem slot_mem (q : ReqIx D) : D.get (slot q) ∈ D := List.get_mem ..

@[simp] theorem demand_mem_batch (q : ReqIx D) : demand q ∈ D.get (slot q) := List.get_mem ..

theorem demand_mem (q : ReqIx D) : demand q ∈ D.flatten :=
  List.mem_flatten.mpr ⟨_, slot_mem q, demand_mem_batch q⟩

theorem mem_flatten_iff {p : Demand G} : p ∈ D.flatten ↔ ∃ q : ReqIx D, demand q = p := by
  constructor
  · intro hp
    obtain ⟨b, hb, hp⟩ := List.mem_flatten.mp hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨⟨i, j⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    exact demand_mem q

private theorem sum_get {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- There is one request per occurrence in the flattened list, including repeated demands. -/
@[simp high] theorem card (D : List (List (Demand G))) : Fintype.card (ReqIx D) = D.flatten.length := by
  simp only [ReqIx, Fintype.card_sigma, Fintype.card_fin, List.length_flatten]
  exact sum_get D List.length

/-- A slot contains exactly one request per entry in that batch, including zero for an empty batch. -/
@[simp] theorem card_slot (i : Fin D.length)
    [DecidablePred (fun q : ReqIx D => slot q = i)] :
    (Finset.univ.filter (fun q : ReqIx D => slot q = i)).card = (D.get i).length := by
  have h : Finset.univ.filter (fun q : ReqIx D => slot q = i) =
      ({i} : Finset (Fin D.length)).sigma (fun j => (Finset.univ : Finset (Fin (D.get j).length))) := by
    apply Finset.ext
    intro q
    constructor
    · intro hq
      exact Finset.mem_sigma.mpr ⟨Finset.mem_singleton.mpr (Finset.mem_filter.mp hq).2,
        Finset.mem_univ _⟩
    · intro hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_singleton.mp (Finset.mem_sigma.mp hq).1⟩
  rw [h, Finset.card_sigma]
  simp

/-- Cardinality phrased using a representative request rather than the slot number. -/
theorem card_same_slot (q : ReqIx D)
    [DecidablePred (fun t : ReqIx D => slot t = slot q)] :
    (Finset.univ.filter (fun t : ReqIx D => slot t = slot q)).card = (D.get (slot q)).length :=
  card_slot (slot q)

theorem src_mem {B : Finset V} (hB : ∀ p ∈ D.flatten, p.verts ⊆ B) (q : ReqIx D) : src q ∈ B :=
  hB _ (demand_mem q) ((demand q).mem_verts.mpr (demand q).walk.end_mem_support)

theorem dst_mem {B : Finset V} (hB : ∀ p ∈ D.flatten, p.verts ⊆ B) (q : ReqIx D) : dst q ∈ B :=
  hB _ (demand_mem (ReqIx.next q))
    ((demand (ReqIx.next q)).mem_verts.mpr (demand (ReqIx.next q)).walk.start_mem_support)

end ReqIx

/-- Symmetric list-pairwise disjointness read at any two distinct occurrences. -/
private theorem disjoint_get {α β : Type*} {l : List α} {f : α → Finset β}
    (h : l.Pairwise (fun p t => Disjoint (f p) (f t))) :
    Pairwise (fun i j : Fin l.length => Disjoint (f (l.get i)) (f (l.get j))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h.rel_get_of_lt hlt
  · exact (h.rel_get_of_lt hgt).symm

/-- The within-batch demand-disjointness field for an indexed stitch. -/
theorem DisjointBatch.verts_pairwise {b : List (Demand G)} (h : DisjointBatch b) :
    Pairwise (fun i j : Fin b.length => Disjoint (b.get i).verts (b.get j).verts) :=
  disjoint_get (f := Demand.verts) h

/-- Read the cyclic label equation at a position, including the last-to-first transition. -/
theorem LabelCycle.get_finRotate {lab : V → X} {b : List (Demand G)} (h : LabelCycle lab b)
    (i : Fin b.length) : lab (b.get i).b = lab (b.get (finRotate _ i)).a := by
  cases b with
  | nil => exact i.elim0
  | cons p ps =>
    have ch : ((p :: ps) ++ [p]).IsChain (fun d e => lab d.b = lab e.a) := h
    change lab ((p :: ps).get i).b = lab ((p :: ps).get (finRotate (ps.length + 1) i)).a
    by_cases hi : i = Fin.last ps.length
    · subst i
      rw [finRotate_last]
      have hc := ch.rel_getLast_head_of_append (by simp) (by simp)
      change lab ((p :: ps).getLast _).b = lab p.a at hc
      simpa only [List.get_eq_getElem, Fin.val_last, List.getElem_cons_length rfl, Fin.val_zero,
        List.getElem_cons_zero] using hc
    · have hi' : i.val + 1 < (p :: ps).length := Nat.succ_lt_succ (Fin.val_lt_last hi)
      simpa only [List.get_eq_getElem, coe_finRotate_of_ne_last hi] using
        List.isChain_iff_getElem.mp ch.left_of_append i.val hi'

namespace ReqIx

variable {D : List (List (Demand G))}

/-- Distinct demands have disjoint vertices; in a singleton use the demand's two distinct ports. -/
theorem src_ne_dst (hdis : ∀ b ∈ D, DisjointBatch b) (q : ReqIx D) : src q ≠ dst q := by
  obtain ⟨i, j⟩ := q
  let t := finRotate (D.get i).length j
  change ((D.get i).get j).b ≠ ((D.get i).get t).a
  rcases eq_or_ne j t with h | h
  · rw [← h]
    exact ((D.get i).get j).ne.symm
  · have hd := (hdis _ (List.get_mem D i)).verts_pairwise h
    intro he
    exact Finset.disjoint_left.mp hd
      (((D.get i).get j).mem_verts.mpr ((D.get i).get j).walk.end_mem_support)
      (he ▸ ((D.get i).get t).mem_verts.mpr ((D.get i).get t).walk.start_mem_support)

theorem label_eq {lab : V → X} (hcyc : ∀ b ∈ D, LabelCycle lab b) (q : ReqIx D) :
    lab (src q) = lab (dst q) := (hcyc _ (slot_mem q)).get_finRotate q.2

/-- All four endpoint hypotheses of a port allocator in their application order. -/
theorem endpoints {B : Finset V} {lab : V → X} (hB : ∀ p ∈ D.flatten, p.verts ⊆ B)
    (hdis : ∀ b ∈ D, DisjointBatch b) (hcyc : ∀ b ∈ D, LabelCycle lab b) (q : ReqIx D) :
    src q ∈ B ∧ dst q ∈ B ∧ src q ≠ dst q ∧ lab (src q) = lab (dst q) :=
  ⟨src_mem hB q, dst_mem hB q, src_ne_dst hdis q, label_eq hcyc q⟩

/-- Counts of predicates on demands are preserved by occurrence indexing. -/
private theorem sum_indicator {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map (fun x => if P x then 1 else 0)).sum = l.countP (fun x => decide (P x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.countP_cons, ih, Nat.add_comm]

/-- General counting formula: the predicate is tested once for every position, not once
for every distinct demand value. -/
theorem card_filter_demand (D : List (List (Demand G))) (P : Demand G → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun q : ReqIx D => P (demand q))).card =
      D.flatten.countP (fun p => decide (P p)) := by
  rw [Finset.card_filter, Fintype.sum_sigma, List.countP_flatten]
  calc
    _ = ∑ i : Fin D.length, (D.get i).countP (fun p => decide (P p)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (sum_get (D.get i) (fun p => if P p then 1 else 0)).trans (sum_indicator _ P)
    _ = _ := sum_get D _

/-- Reindexing a filtered count by cyclic succession does not change it. -/
theorem card_filter_next (P : ReqIx D → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun q : ReqIx D => P (ReqIx.next q))).card =
      (Finset.univ.filter P).card := by
  simp only [Finset.card_filter]
  exact Equiv.sum_comp (ReqIx.next (D := D)) (fun q => if P q then 1 else 0)

/-- Counting the two *ends* of requests at `v` gives exactly the demand port load:
ends of demands are used by `src`, and starts are used by `dst` after a permutation. -/
theorem card_src_add_card_dst [DecidableEq V] (v : V) :
    (Finset.univ.filter (fun q : ReqIx D => src q = v)).card +
      (Finset.univ.filter (fun q : ReqIx D => dst q = v)).card = portLoad D.flatten v := by
  have hd : (Finset.univ.filter (fun q : ReqIx D => dst q = v)).card =
      (Finset.univ.filter (fun q : ReqIx D => (demand q).a = v)).card :=
    card_filter_next (D := D) (fun q => (demand q).a = v)
  have hs : Disjoint (Finset.univ.filter (fun q : ReqIx D => src q = v))
      (Finset.univ.filter (fun q : ReqIx D => (demand q).a = v)) :=
    Finset.disjoint_filter.mpr fun q _ hb ha => (demand q).ne (ha.trans hb.symm)
  rw [hd, ← Finset.card_union_of_disjoint hs, ← Finset.filter_or]
  refine (card_filter_demand D (fun p => p.b = v ∨ p.a = v)).trans ?_
  unfold portLoad
  apply List.countP_congr
  intro p _
  simp only [decide_eq_true_eq, or_comm]

/-- A single request touching `v` is counted only once, even without batch disjointness. -/
theorem load_le_portLoad [DecidableEq V] (v : V) :
    (Finset.univ.filter (fun q : ReqIx D => src q = v ∨ dst q = v)).card ≤ portLoad D.flatten v := by
  rw [← card_src_add_card_dst (D := D) v, Finset.filter_or]
  exact Finset.card_union_le _ _

/-- Port-load bound in the allocator's factor-two convention. -/
theorem load_le [DecidableEq V] (v : V) :
    (Finset.univ.filter (fun q : ReqIx D => src q = v ∨ dst q = v)).card ≤ 2 * portLoad D.flatten v :=
  (load_le_portLoad v).trans (Nat.le_mul_of_pos_left _ (by decide))

/-- In disjoint batches requests have different endpoints, so in fact there is no double-count. -/
theorem load_eq [DecidableEq V] (hdis : ∀ b ∈ D, DisjointBatch b) (v : V) :
    (Finset.univ.filter (fun q : ReqIx D => src q = v ∨ dst q = v)).card = portLoad D.flatten v := by
  rw [← card_src_add_card_dst (D := D) v, Finset.filter_or]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
    fun q _ hs hd => src_ne_dst hdis q (hs.trans hd.symm))

/-- Express the original edge coverage as an indexed union over requests. -/
theorem demandCover_eq_biUnion [DecidableEq (Sym2 V)] (D : List (List (Demand G))) :
    demandCover D.flatten = Finset.univ.biUnion (fun q : ReqIx D => (demand q).edges) := by
  apply Finset.ext
  intro e
  constructor
  · intro he
    obtain ⟨p, hp, he⟩ := mem_demandCover.mp he
    obtain ⟨q, rfl⟩ := mem_flatten_iff.mp hp
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, he⟩
  · intro he
    obtain ⟨q, _, he⟩ := Finset.mem_biUnion.mp he
    exact mem_demandCover.mpr ⟨_, demand_mem q, he⟩

/-- Disjointness of demand edges at any two *distinct occurrences*, within or across batches. -/
theorem pairwise_edges (hp : DemandPack D.flatten) :
    Pairwise (fun q r : ReqIx D => Disjoint (demand q).edges (demand r).edges) := by
  obtain ⟨hin, hout⟩ := List.pairwise_flatten.mp hp
  rintro ⟨i, x⟩ ⟨j, y⟩ hne
  rcases lt_trichotomy i j with h | h | h
  · exact hout.rel_get_of_lt h _ (List.get_mem _ x) _ (List.get_mem _ y)
  · subst j
    exact disjoint_get (f := Demand.edges) (hin _ (List.get_mem D i))
      (fun hxy => hne (congrArg (Sigma.mk i) hxy))
  · exact (hout.rel_get_of_lt h _ (List.get_mem _ y) _ (List.get_mem _ x)).symm

/-- Specialization of within-batch vertex-disjointness to a fiber of global requests. -/
theorem verts_pairwise_in_slot (hdis : ∀ b ∈ D, DisjointBatch b) (i : Fin D.length) :
    Pairwise (fun j k : Fin (D.get i).length =>
      Disjoint (demand (D := D) ⟨i, j⟩).verts (demand (D := D) ⟨i, k⟩).verts) :=
  (hdis _ (List.get_mem D i)).verts_pairwise

end ReqIx
end EG184
