import Submission.E184.Cost
import Submission.E184.BatchIndex
import Submission.RouterBatch

/-! # The base paths for a dense routing step

The internal path partition is an input. Pair the exterior incidences and use only
the nonempty batch labels. The output arrays use precisely `Σ b, Fin (nn b + 1)`;
there is no dummy item, even if one or both families are empty.
-/

namespace Erdos184.EG
open Erdos184.RouterBatch

namespace DenseBase

variable {V : Type*} [LinearOrder V] {R C : Finset V} {f : V → Finset V} {P : Finset (List V)}

abbrev Item (P : Finset (List V)) (R : Finset V) (f : V → Finset V) := ↥P ⊕ Slot R f

/-- The exterior base is its two tips separated by its row. -/
def exterior (p : Slot R f) : List V := [endpoint p 0, center p, endpoint p 1]

/-- Original list for each item, before reindexing into batches. -/
def path : Item P R f → List V
  | .inl p => p.val
  | .inr p => exterior p

lemma exterior_edges (p : Slot R f) : pathEdges (exterior p) = slotEdges p := by
  simp only [exterior, pathEdges_cons_cons, pathEdges_singleton]
  rw [show s(endpoint p 0, center p) = s(center p, endpoint p 0) from Sym2.eq_swap]
  simp [slotEdges, ends_eq]

lemma exterior_support (p : Slot R f) : (exterior p).toFinset = vertices p := by
  simp [exterior, vertices, ends_eq, Finset.insert_comm]

variable (hRC : Disjoint R C) (hf : ∀ r ∈ R, f r ⊆ C)
variable (hpath : ∀ p ∈ P, 2 ≤ p.length ∧ p.Nodup)
variable (hC : ∀ p ∈ P, ∀ v ∈ p, v ∈ C)

include hRC hf in
lemma exterior_disjoint {p q : Slot R f} (hd : VertexDisjoint p q) :
    List.Disjoint (exterior p) (exterior q) := by
  apply List.disjoint_toFinset_iff_disjoint.mp
  simpa only [exterior_support] using vertices_disjoint hRC hf hd

include hRC hf hpath in
lemma length_nodup (t : Item P R f) : 2 ≤ (path t).length ∧ (path t).Nodup := by
  cases t with
  | inl p => exact hpath p p.2
  | inr p =>
    have h (b : Fin 2) : center p ≠ endpoint p b := fun he =>
      Finset.disjoint_left.mp hRC (center_mem p) (he ▸ hf _ (center_mem p) (endpoint_mem p b))
    simp [path, exterior, (h 0).symm, h 1, (endpoint_lt p).ne]

include hf hC in
lemma vertices_mem (t : Item P R f) {v : V} (hv : v ∈ path t) : v ∈ C ∪ R := by
  rcases t with p | p
  · exact Finset.mem_union_left _ (hC _ p.2 v hv)
  · rcases (show v = endpoint p 0 ∨ v = center p ∨ v = endpoint p 1 by simpa [path, exterior] using hv) with h|h|h
    · exact h ▸ Finset.mem_union_left _ (hf _ (center_mem p) (endpoint_mem p 0))
    · exact h ▸ Finset.mem_union_right _ (center_mem p)
    · exact h ▸ Finset.mem_union_left _ (hf _ (center_mem p) (endpoint_mem p 1))

abbrev terminal (v : V) (l : List V) : Prop := l.head? = some v ∨ l.getLast? = some v

include hf hC in
lemma terminal_mem (t : Item P R f) {v : V} (hv : terminal v (path t)) : v ∈ C := by
  rcases t with p | p
  · exact hC _ p.2 v (hv.elim List.mem_of_head? List.mem_of_getLast?)
  · have he : endpoint p 0 = v ∨ endpoint p 1 = v := by simpa [terminal, path, exterior] using hv
    rcases he with rfl | rfl <;> exact hf _ (center_mem p) (endpoint_mem p _)

private lemma vertex_of_edge {l : List V} {e : Sym2 V} (he : e ∈ pathEdges l)
    {v : V} (hv : v ∈ e) : v ∈ l := by
  induction l with
  | nil => simp at he
  | cons x l ih =>
    cases l with
    | nil => simp at he
    | cons y t =>
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

include hRC hC in
private lemma mixed_disjoint (p : P) (q : Slot R f) : Disjoint (pathEdges p.val) (slotEdges q) := by
  apply Finset.disjoint_left.mpr
  intro e hi he
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
  exact Finset.disjoint_left.mp hRC (center_mem q) (hC _ p.2 _ (vertex_of_edge hi (Sym2.mem_mk_left ..)))

include hRC hf hC in
lemma edges_disjoint (hd : (P : Set (List V)).PairwiseDisjoint pathEdges)
    (u w : Item P R f) (hne : u ≠ w) : Disjoint (pathEdges (path u)) (pathEdges (path w)) := by
  rcases u with p|p <;> rcases w with q|q <;> simp only [path, exterior_edges]
  · exact hd p.2 q.2 (fun h => hne (congrArg Sum.inl (Subtype.ext h)))
  · exact mixed_disjoint hRC hC p q
  · exact (mixed_disjoint hRC hC q p).symm
  · exact slotEdges_disjoint hRC hf (fun h => hne (congrArg Sum.inr h))

/-- Convert the paired-incidence set to the edges of the original exterior items.
Notice the requested convention `s(c,r)` rather than `s(r,c)`. -/
lemma paired_edges_iff {e : Sym2 V} :
    e ∈ R.biUnion (fun r => (paired (f r)).image fun c => s(c,r)) ↔
    ∃ p : Slot R f, e ∈ slotEdges p := by
  constructor
  · intro he
    obtain ⟨r, hr, hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨p, hp, he⟩ := (mem_paired_iff_slot (f := f) hr).mp hc
    exact ⟨p, Finset.mem_image.mpr ⟨c, he, hp ▸ Sym2.eq_swap⟩⟩
  · rintro ⟨p, he⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨center p, center_mem p, Finset.mem_image.mpr
      ⟨c, (mem_paired_iff_slot (center_mem p)).mpr ⟨p, rfl, hc⟩, Sym2.eq_swap⟩⟩

lemma edges_cover {S_int : ESet V} (hcov : P.biUnion pathEdges = S_int) (e : Sym2 V) :
    (∃ t : Item P R f, e ∈ pathEdges (path t)) ↔
    e ∈ S_int ∪ R.biUnion (fun r => (paired (f r)).image fun c => s(c,r)) := by
  rw [← hcov, Finset.mem_union, paired_edges_iff]
  constructor
  · rintro ⟨p | p, hp⟩
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨_, p.2, hp⟩)
    · exact Or.inr ⟨p, exterior_edges p ▸ hp⟩
  · rintro (hi | ⟨p, hp⟩)
    · obtain ⟨p, hp, hi⟩ := Finset.mem_biUnion.mp hi
      exact ⟨.inl ⟨p,hp⟩, hi⟩
    · exact ⟨.inr p, (exterior_edges p).symm ▸ hp⟩

/-- A vertex is the endpoint of at most six internal items and at most one exterior
item per incident row. This is a bound on the union, not twice the sum of the bounds. -/
lemma endpoint_load {σ : ℕ} (hcol : ∀ v, (R.filter (fun r => v ∈ f r)).card ≤ σ)
    (hend : ∀ v, (P.filter (terminal v)).card ≤ 6) (v : V) :
    (Finset.univ.filter (fun t : Item P R f => terminal v (path t))).card ≤ 6 + σ := by
  rw [BatchIndex.card_filter_sum]
  apply Nat.add_le_add
  · refine le_trans ?_ (hend v)
    apply Finset.card_le_card_of_injOn Subtype.val
    · exact fun p hp => Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩
    · exact Subtype.val_injective.injOn
  · refine le_trans ?_ ((card_atEnd_le R f v).trans (hcol v))
    apply Finset.card_le_card
    intro p hp
    have he : endpoint p 0 = v ∨ endpoint p 1 = v := by
      simpa [terminal, path, exterior] using (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ends_eq, eq_comm] using he⟩

omit [LinearOrder V] in
/-- Split without an inhabitant of the ambient vertex type. -/
lemma exists_split {l : List V} (hl : 2 ≤ l.length) :
    ∃ (a z : V) (mid : List V), (a :: mid) ++ [z] = l := by
  match l with
  | [] | [_] => simp at hl
  | a::b::t => exact ⟨a, (b::t).getLast (List.cons_ne_nil b t), (b::t).dropLast,
      congrArg (List.cons a) (List.dropLast_append_getLast (List.cons_ne_nil b t))⟩

end DenseBase

variable {V : Type*} [LinearOrder V]

/-- The input arrays for splicing one cycle per batch. `items` and `item_path`
retain the exact enumeration of the supplied lists and the paired exterior slots. -/
structure DenseInputs (R C : Finset V) (f : V → Finset V) (P : Finset (List V))
    (S_int : ESet V) (σ h : ℕ) (β : Type*) [Fintype β] (nn : β → ℕ) where
  a : BatchIndex.Pos nn → V
  z : BatchIndex.Pos nn → V
  mid : BatchIndex.Pos nn → List V
  items : BatchIndex.Pos nn ≃ DenseBase.Item P R f
  item_path : ∀ i, (a i :: mid i) ++ [z i] = DenseBase.path (items i)
  ha : ∀ i, a i ∈ C
  hz : ∀ i, z i ∈ C
  hn : ∀ i, ((a i :: mid i) ++ [z i]).Nodup
  hmem : ∀ i, ∀ v ∈ (a i :: mid i) ++ [z i], v ∈ C ∪ R
  hvs : ∀ (b : β) (i j : Fin (nn b + 1)), i ≠ j →
    List.Disjoint ((a ⟨b,i⟩ :: mid ⟨b,i⟩) ++ [z ⟨b,i⟩]) ((a ⟨b,j⟩ :: mid ⟨b,j⟩) ++ [z ⟨b,j⟩])
  hes : ∀ i j, i ≠ j → Disjoint (pathEdges ((a i :: mid i) ++ [z i])) (pathEdges ((a j :: mid j) ++ [z j]))
  hcover : Finset.univ.biUnion (fun i => pathEdges ((a i :: mid i) ++ [z i])) =
    S_int ∪ R.biUnion (fun r => (paired (f r)).image fun c => s(c,r))
  hload : ∀ v, (Finset.univ.filter fun i => a i = v ∨ z i = v).card ≤ 6 + σ
  hcount : Fintype.card β ≤ P.card + 3 * σ + 1 + (∑ r ∈ R, (f r).card) / (2 * h)
  hbatch : ∀ b, nn b + 1 ≤ h

variable {R C : Finset V} {f : V → Finset V} {P : Finset (List V)} {S_int : ESet V} {σ h : ℕ}

namespace DenseInputs
variable {β : Type*} [Fintype β] {n : β → ℕ} (d : DenseInputs R C f P S_int σ h β n)

abbrev Batch (_ : DenseInputs R C f P S_int σ h β n) := β
abbrev nn (_ : DenseInputs R C f P S_int σ h β n) := n
abbrev next (_ : DenseInputs R C f P S_int σ h β n) := BatchIndex.next n

include d in
/-- In fact the exact number is known, including the effect of odd row sizes. -/
theorem slots_eq : Fintype.card (BatchIndex.Pos n) = P.card + ∑ r ∈ R, (f r).card / 2 := by
  calc
    _ = Fintype.card (↥P ⊕ Slot R f) := Fintype.card_congr d.items
    _ = _ := by rw [Fintype.card_sum, Fintype.card_coe, card_slots]

include d in
theorem hslots : Fintype.card (BatchIndex.Pos n) ≤ P.card + ∑ r ∈ R, (f r).card := by
  rw [d.slots_eq]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Nat.div_le_self ..) _

theorem ends_ne (i) : d.a i ≠ d.z i := fun he =>
  (List.nodup_append'.mp (d.hn i)).2.2 (List.mem_cons_self ..) (by simp [he])

/-- Multiplicity-aware endpoint load after turning within batches. -/
theorem request_load (v : V) : (Finset.univ.filter fun i => d.z i = v).card +
    (Finset.univ.filter fun i => d.a (d.next i) = v).card ≤ 6 + σ := by
  rw [BatchIndex.request_count n d.a d.z d.ends_ne]; exact d.hload v

theorem hrequest (v : V) : (Finset.univ.filter fun i => d.z i = v).card +
    (Finset.univ.filter fun i => d.a (d.next i) = v).card ≤ 12 + 2 * σ :=
  (d.request_load v).trans (by omega)

/-- The request router can also count each incident request just once. -/
theorem request_load_or (v : V) :
    (Finset.univ.filter fun i => d.z i = v ∨ d.a (d.next i) = v).card ≤ 6 + σ := by
  classical
  rw [Finset.filter_or]; exact (Finset.card_union_le _ _).trans (d.request_load v)

/-- Optional graph adapter: when internal edges and incidences are actual edges,
every base edge is an actual graph edge. No graph hypotheses are needed for batching. -/
theorem edges_actual (G : SimpleGraph V) (hi : (S_int : Set (Sym2 V)) ⊆ G.edgeSet)
    (he : ∀ r ∈ R, ∀ c ∈ f r, G.Adj r c) (i) :
    (pathEdges ((d.a i :: d.mid i) ++ [d.z i]) : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e hm
  have hu : e ∈ Finset.univ.biUnion (fun j => pathEdges ((d.a j :: d.mid j) ++ [d.z j])) :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩
  rw [d.hcover] at hu
  rcases Finset.mem_union.mp hu with hin | hout
  · exact hi hin
  · obtain ⟨r, hr, hx⟩ := Finset.mem_biUnion.mp hout
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact (he r hr c (paired_subset _ hc)).symm

end DenseInputs

/-- Prepare the complete local splice input. Internal lists are singleton batches;
other indices are the nonempty fibers of the exterior `pathBatch` assignment. -/
noncomputable def mkDenseInputs (hRC : Disjoint R C) (hf : ∀ r ∈ R, f r ⊆ C)
    (hrow : ∀ r ∈ R, (f r).card ≤ σ) (hcol : ∀ v, (R.filter (fun r => v ∈ f r)).card ≤ σ)
    (hh : 0 < h) (hpath : ∀ p ∈ P, 2 ≤ p.length ∧ p.Nodup)
    (hC : ∀ p ∈ P, ∀ v ∈ p, v ∈ C) (hd : (P : Set (List V)).PairwiseDisjoint pathEdges)
    (hcov : P.biUnion pathEdges = S_int) (hend : ∀ v, (P.filter (DenseBase.terminal v)).card ≤ 6) :
    DenseInputs R C f P S_int σ h (BatchIndex.Label P (pathBatch R f hrow hcol h))
      (BatchIndex.nn P (pathBatch R f hrow hcol h)) := by
  classical
  let tag := pathBatch R f hrow hcol h
  change DenseInputs R C f P S_int σ h (BatchIndex.Label P tag) (BatchIndex.nn P tag)
  let I := BatchIndex.Pos (BatchIndex.nn P tag)
  let E := BatchIndex.itemEquiv P tag
  have hs (i : I) := DenseBase.length_nodup hRC hf hpath (E i)
  choose a z mid hsplit using fun i : I => DenseBase.exists_split (hs i).1
  have hhead (i : I) : (DenseBase.path (E i)).head? = some (a i) := by rw [← hsplit]; simp
  have hlast (i : I) : (DenseBase.path (E i)).getLast? = some (z i) :=
    List.getLast?_eq_some_iff.mpr ⟨a i :: mid i, (hsplit i).symm⟩
  refine {
    a, z, mid, items := E, item_path := hsplit
    ha := fun i => DenseBase.terminal_mem hf hC _ (Or.inl (hhead i))
    hz := fun i => DenseBase.terminal_mem hf hC _ (Or.inr (hlast i))
    hn := fun i => hsplit i ▸ (hs i).2
    hmem := fun i _ hv => DenseBase.vertices_mem hf hC _ (hsplit i ▸ hv)
    hvs := ?_, hes := ?_, hcover := ?_, hload := ?_, hcount := ?_, hbatch := ?_ }
  · intro b i j hij
    rw [hsplit ⟨b,i⟩, hsplit ⟨b,j⟩]
    cases b with
    | inl p => exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
    | inr k =>
      let en := BatchIndex.enum P tag k
      simp only [E, BatchIndex.itemEquiv_inr, DenseBase.path]
      apply DenseBase.exterior_disjoint hRC hf
      apply pathBatch_disjoint R f hrow hcol (h := h)
      · exact fun he => hij (en.injective (Subtype.ext he))
      · exact (BatchIndex.tag_enum P tag k i).trans (BatchIndex.tag_enum P tag k j).symm
  · intro i j hij
    rw [hsplit i, hsplit j]
    exact DenseBase.edges_disjoint hRC hf hC hd _ _ (fun he => hij (E.injective he))
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hsplit]
    exact (E.surjective.exists (p := fun t => e ∈ pathEdges (DenseBase.path t))).symm.trans
      (DenseBase.edges_cover hcov e)
  · intro v
    calc
      _ = (Finset.univ.filter fun i => DenseBase.terminal v (DenseBase.path (E i))).card := by
        simp [DenseBase.terminal, hhead, hlast]
      _ = _ := BatchIndex.card_filter_equiv E (fun t => DenseBase.terminal v (DenseBase.path t))
      _ ≤ _ := DenseBase.endpoint_load hcol hend v
  · have ht := pathBatch_count R f hrow hcol h
    simpa only [BatchIndex.Label, Fintype.card_sum, Fintype.card_coe, Nat.add_assoc] using
      Nat.add_le_add_left ht P.card
  · rintro (p | k)
    · exact hh
    · rw [BatchIndex.size_inr]; exact pathBatch_size R f hrow hcol hh k

end Erdos184.EG
