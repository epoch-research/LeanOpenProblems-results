import Submission.Interfaces
import Submission.SchedulePacking

/-!
# Scheduling short paths for cluster routing

The input to `EG184.Schedule.Bins.schedule` consists of a finitely indexed
family `p : I → PathPiece F` and a `Bins p P A`. The latter gives an index in
`A` and two parts of `P` for that bin. Only the **unordered** endpoint condition
`Joins` is required. `Bins.ofEndpoints p P hW` bins by the unordered pair of
endpoint parts given only `hW : ∀ i, (p i).src ∈ W ∧ (p i).dst ∈ W`. Applying
`Bins.trim` restricts the sum in the estimates to occupied bins. Callers can
instead supply their own bins or refine the pairs further. Equal parts and
empty bins are allowed. For a finset of labels `s`, take `I := ↥s`. The degree
parameter `D a` bounds occurrences of a vertex *anywhere* in pieces of bin `a`.

`Bins.scheduleOfMatchings` is the version for bins that are already matchings.
`Bins.toRingPlan` accepts a specific `Packing`: its slots index the pieces used
(up to reversal), and its spares index exactly the omitted pieces.
-/

open Finset SimpleGraph

namespace EG184

variable {V I A : Type*} {F : SimpleGraph V} {W : Finset V}
variable {P : open Classical in Finpartition W}

/-- Reverse both the endpoints and the underlying walk. -/
def PathPiece.reverse (p : PathPiece F) : PathPiece F :=
  ⟨p.dst, p.src, p.walk.reverse, p.isPath.reverse⟩

/-- The slot uses exactly this input path, in either orientation. -/
def PathPiece.IsOrientationOf (q p : PathPiece F) : Prop := q = p ∨ q = p.reverse

namespace PathPiece.IsOrientationOf

variable {q p : PathPiece F} (h : q.IsOrientationOf p)
include h

theorem support_eq [DecidableEq V] : q.walk.support.toFinset = p.walk.support.toFinset := by
  rcases h with rfl | rfl <;> simp [PathPiece.reverse, Walk.support_reverse]

theorem edges_eq : q.edgeFinset = p.edgeFinset := by
  rcases h with rfl | rfl
  · rfl
  · ext; simp [PathPiece.reverse, Walk.edges_reverse]

theorem nontriv (hn : p.src ≠ p.dst) : q.src ≠ q.dst := by
  rcases h with rfl | rfl
  · exact hn
  · exact hn.symm

theorem ends_iff (v : V) : (q.src = v ∨ q.dst = v) ↔ (p.src = v ∨ p.dst = v) := by
  rcases h with rfl | rfl
  · rfl
  · exact or_comm

end PathPiece.IsOrientationOf

namespace Schedule

/-- The endpoints occupy `X,Y`, in either order; in particular `X = Y` is fine. -/
def Joins (p : PathPiece F) (X Y : Finset V) : Prop :=
  (p.src ∈ X ∧ p.dst ∈ Y) ∨ (p.src ∈ Y ∧ p.dst ∈ X)

open Classical in
/-- An assignment to bins, not a maximality or uniqueness assertion about bins.
For pre-oriented pieces `ends` can always use `Or.inl`. -/
structure Bins (p : I → PathPiece F) (P : Finpartition W) (A : Type*) where
  bin : I → A
  left : A → ↥P.parts
  right : A → ↥P.parts
  ends : ∀ i, Joins (p i) (left (bin i)) (right (bin i))

variable {p : I → PathPiece F}

open Classical in
/-- Default binning by the unordered pair of endpoint parts. On a diagonal
pair the two projections coincide; no distinct-cluster assumption is needed. -/
noncomputable def Bins.ofEndpoints (p : I → PathPiece F) (P : Finpartition W)
    (hW : ∀ i, (p i).src ∈ W ∧ (p i).dst ∈ W) : Bins p P (Sym2 ↥P.parts) := by
  let part (v : V) (hv : v ∈ W) : ↥P.parts := ⟨P.part v, P.part_mem.mpr hv⟩
  let key (i : I) := s(part (p i).src (hW i).1, part (p i).dst (hW i).2)
  refine ⟨key, fun a => a.out.1, fun a => a.out.2, fun i => ?_⟩
  have e : s((key i).out.1, (key i).out.2) = s(part (p i).src (hW i).1, part (p i).dst (hW i).2) :=
    (key i).out_eq
  rcases Sym2.eq_iff.mp e with h | h <;> rw [h.1, h.2]
  · exact Or.inl ⟨P.mem_part (hW i).1, P.mem_part (hW i).2⟩
  · exact Or.inr ⟨P.mem_part (hW i).1, P.mem_part (hW i).2⟩

/-- Pay the per-bin overhead only for occupied bins, even if the original
index type was large. The new index coerces to the original bin index. -/
def Bins.trim [Fintype I] [DecidableEq A] (B : Bins p P A) : Bins p P ↥(univ.image B.bin) where
  bin i := ⟨B.bin i, mem_image_of_mem _ (mem_univ _)⟩
  left a := B.left a.val
  right a := B.right a.val
  ends := B.ends

theorem Bins.trim_surjective [Fintype I] [DecidableEq A] (B : Bins p P A) :
    Function.Surjective B.trim.bin := by
  intro a
  obtain ⟨i, -, hi⟩ := mem_image.mp a.property
  exact ⟨i, Subtype.ext hi⟩

open Classical in
/-- Edges that were not in any input piece, before scheduling. -/
noncomputable def initialSingles [Fintype V] [Fintype I] (p : I → PathPiece F) : ℕ :=
  (F.edgeFinset \ univ.biUnion (fun i => (p i).edgeFinset)).card

open Classical in
/-- The load allowance counts only original ends, not visits to interior vertices. -/
noncomputable def endpointCount [Fintype I] (p : I → PathPiece F) (v : V) : ℕ :=
  (univ.filter fun i => (p i).src = v ∨ (p i).dst = v).card

open Classical in
/-- Labels not selected by a schedule's slot embedding. -/
noncomputable def unused {L : Type*} [Fintype I] (sel : L ↪ I) : Finset I :=
  univ.filter fun i => i ∉ Set.range sel

@[simp] theorem mem_unused {L : Type*} [Fintype I] {sel : L ↪ I} {i : I} :
    i ∈ unused sel ↔ i ∉ Set.range sel := by simp [unused]

namespace Packing

variable [Fintype I] [Fintype A] {row : I → A} {same : A → Prop} {R : ℕ}
variable (K : Packing row same R)

abbrev Slots := (b : Fin K.count) × Fin (K.size b)

/-- The input labels retained in blocks, without multiplicity. -/
def pick : K.Slots ↪ I := Function.Embedding.inl.trans K.number.toEmbedding

open Classical in
/-- The omitted items in one row are all accounted for by its spare slots. -/
theorem unused_le (a : A) : ((unused K.pick).filter fun i => row i = a).card ≤ K.spare a := by
  classical
  let f (j : Fin (K.spare a)) := K.number (.inr ⟨a, j⟩)
  have sub : (unused K.pick).filter (fun i => row i = a) ⊆ univ.image f := by
    intro i hi
    obtain ⟨skip, ha⟩ := mem_filter.mp hi
    obtain ⟨slot | ⟨b, j⟩, rfl⟩ := K.number.surjective i
    · exact (mem_unused.mp skip ⟨slot, rfl⟩).elim
    · obtain rfl : b = a := (K.group_spare b j).symm.trans ha
      exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

end Packing

/-- Which side of a pair is the starting side at slot `j`? -/
def side {α : Type*} (X Y : α) (j : ℕ) := if j % 2 = 0 then X else Y

private theorem side_wrap {α : Type*} {X Y : α} {n : ℕ} (j : Fin n) (he : X ≠ Y → n % 2 = 0) :
    side X Y ((j.val + 1) % n) = side X Y (j.val + 1) := by
  by_cases h : X = Y
  · simp [h, side]
  · by_cases hj : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hj]
    · have heq : j.val + 1 = n := by omega
      simp [heq, side, he h]

open Classical in
private noncomputable def face (q : PathPiece F) (X Y : Finset V) : PathPiece F :=
  if q.src ∈ X ∧ q.dst ∈ Y then q else q.reverse

private theorem face_spec {q : PathPiece F} {X Y : Finset V} (h : Joins q X Y) :
    (face q X Y).IsOrientationOf q ∧ (face q X Y).src ∈ X ∧ (face q X Y).dst ∈ Y := by
  by_cases hf : q.src ∈ X ∧ q.dst ∈ Y
  · rw [face, if_pos hf]
    exact ⟨Or.inl rfl, hf⟩
  · rw [face, if_neg hf]
    exact ⟨Or.inr rfl, (h.resolve_left hf).2, (h.resolve_left hf).1⟩

namespace Bins

variable (B : Bins p P A)

/-- In a cross-part block the length is even and the oriented pieces traverse
the bin in alternating directions. On the diagonal only end membership matters. -/
def Alternates (a : A) (Q : RingBlock F) : Prop :=
  (B.left a ≠ B.right a → Q.size % 2 = 0) ∧ ∀ j,
    (Q.path j).src ∈ (side (B.left a) (B.right a) j.val).val ∧
    (Q.path j).dst ∈ (side (B.left a) (B.right a) (j.val + 1)).val

open Classical in
/-- In a matching bin the *whole* supports of different paths are disjoint. -/
def Matched : Prop := ∀ ⦃i j⦄, i ≠ j → B.bin i = B.bin j →
  Disjoint (p i).walk.support.toFinset (p j).walk.support.toFinset

variable [Fintype I] [Fintype A]

open Classical in
/-- Per-bin incidence for coloring, including internal vertices of paths. -/
noncomputable def occurrences (a : A) (v : V) : ℕ :=
  (univ.filter fun i => B.bin i = a ∧ v ∈ (p i).walk.support).card

variable {R : ℕ} (K : Packing B.bin (fun a => B.left a = B.right a) R)

open Classical in
private abbrev partAt (b : Fin K.count) (j : ℕ) : ↥P.parts :=
  side (B.left (K.group b)) (B.right (K.group b)) j

private noncomputable def pathAt (b : Fin K.count) (j : Fin (K.size b)) : PathPiece F :=
  face (p (K.pick ⟨b, j⟩)) (B.partAt K b j.val) (B.partAt K b (j.val + 1))

private theorem pathAt_spec (b : Fin K.count) (j : Fin (K.size b)) :
    (B.pathAt K b j).IsOrientationOf (p (K.pick ⟨b, j⟩)) ∧
      (B.pathAt K b j).src ∈ (B.partAt K b j.val).val ∧
      (B.pathAt K b j).dst ∈ (B.partAt K b (j.val + 1)).val := by
  have h := B.ends (K.pick ⟨b, j⟩)
  have hrow : B.bin (K.pick ⟨b, j⟩) = K.group b := K.group_slot b j
  rw [hrow] at h
  apply face_spec
  by_cases hj : j.val % 2 = 0
  · simpa only [partAt, side, if_pos hj, if_neg (show (j.val + 1) % 2 ≠ 0 by omega)] using h
  · simpa only [partAt, side, if_neg hj, if_pos (show (j.val + 1) % 2 = 0 by omega), Joins]
      using h.symm

variable (hn : ∀ i, (p i).src ≠ (p i).dst) (hm : B.Matched)

private noncomputable def makeBlock (b : Fin K.count) : RingBlock F where
  size := K.size b
  pos := K.pos b
  path := B.pathAt K b
  nontriv := fun j => (B.pathAt_spec K b j).1.nontriv (hn _)
  separate := by
    classical
    intro i j hij
    rw [(B.pathAt_spec K b i).1.support_eq, (B.pathAt_spec K b j).1.support_eq]
    exact hm (fun he => hij (eq_of_heq (Sigma.mk.inj (K.pick.injective he)).2))
      ((K.group_slot b i).trans (K.group_slot b j).symm)

private theorem disjoint_footprints {u v : PathPiece F} (h : Disjoint u.edgeFinset v.edgeFinset) :
    Disjoint (Routing.footprint u.walk) (Routing.footprint v.walk) := by
  apply disjoint_edgeSet.mp
  simp only [Routing.footprint_edgeSet]
  exact Set.disjoint_left.mpr fun _ hu hv => Finset.disjoint_left.mp h hu hv

/-- Realize the specified packing. In a cross-part block the target part in
position `j` is the starting part at position `j+1`, including the wrap to 0. -/
noncomputable def toRingPlan (hd : Pairwise fun i j => Disjoint (p i).edgeFinset (p j).edgeFinset) :
    RingPlan F W P where
  count := K.count
  block := B.makeBlock K hn hm
  cluster b j := B.partAt K b (j.val + 1)
  member b j := (B.partAt K b (j.val + 1)).property
  ends b j := by
    refine ⟨(B.pathAt_spec K b j).2.2, ?_⟩
    let Q := B.makeBlock K hn hm b
    have eq : B.partAt K b (Q.next j).val = B.partAt K b (j.val + 1) :=
      side_wrap j (K.even b)
    rw [← eq]
    exact (B.pathAt_spec K b (Q.next j)).2.1
  disj := by
    intro b c hbc
    refine iSup_disjoint_iff.mpr fun j => disjoint_iSup_iff.mpr fun k => disjoint_footprints ?_
    change Disjoint (B.pathAt K b j).edgeFinset (B.pathAt K c k).edgeFinset
    rw [(B.pathAt_spec K b j).1.edges_eq, (B.pathAt_spec K c k).1.edges_eq]
    exact hd (fun he => hbc (congrArg Sigma.fst (K.pick.injective he)))

open Classical in
/-- The omitted input labels of a particular bin. -/
noncomputable def omitted {L : Type*} (sel : L ↪ I) (a : A) : Finset I :=
  (unused sel).filter fun i => B.bin i = a

omit [Fintype A] in
@[simp] theorem mem_omitted {L : Type*} {sel : L ↪ I} {a : A} {i : I} :
    i ∈ B.omitted sel a ↔ i ∈ unused sel ∧ B.bin i = a := by classical exact mem_filter

open Classical in
/-- Budget of spares in one bin. A same-part bin has no spares, regardless of
its number of colors. -/
noncomputable def spareBudget (colors : A → ℕ) (a : A) : ℕ :=
  if B.left a = B.right a then 0 else colors a

end Bins

/-- Certificate returned with the plan. `uses` exhibits an injection of its
slots into the original family, bounds omissions *separately in each bin*,
and identifies the bin and the alternating orientation of each block.
`singles_le`, `cost_le`, `vertices_le`, `labels_le` and `load_le` below are
consequences, with no further scheduling hypotheses. -/
structure Scheduled [Fintype I] [Fintype A] (B : Bins p P A) (T : RingPlan F W P)
    (R : ℕ) (colors : A → ℕ) : Prop where
  uses : ∃ sel : T.Labels ↪ I,
    (∀ ij, ((T.block ij.1).path ij.2).IsOrientationOf (p (sel ij))) ∧
    (∀ a, (B.omitted sel a).card ≤ B.spareBudget colors a) ∧
    ∀ b, ∃ a, (∀ j, B.bin (sel ⟨b, j⟩) = a) ∧ B.Alternates a (T.block b)
  short : ∀ i, (p i).walk.length ≤ 2
  count_le : T.count ≤ (∑ a, colors a) + Fintype.card I / (2 * R)
  size_le : ∀ b, (T.block b).size ≤ 2 * R

private theorem support_card_le [DecidableEq V] (q : PathPiece F) (h : q.walk.length ≤ 2) :
    q.walk.support.toFinset.card ≤ 3 := q.walk.support.toFinset_card_le.trans (by
  rw [Walk.length_support]; omega)

namespace Scheduled

variable [Fintype I] [Fintype A] {B : Bins p P A} {T : RingPlan F W P} {R : ℕ} {colors : A → ℕ}
variable (h : Scheduled B T R colors)
include h

theorem labels_le : Fintype.card T.Labels ≤ Fintype.card I := by
  obtain ⟨sel, -⟩ := h.uses
  exact Fintype.card_le_of_embedding sel

theorem vertices_le (b : Fin T.count) : (T.block b).vertices.card ≤ 6 * R := by
  classical
  obtain ⟨sel, hp, -⟩ := h.uses
  have small (j : Fin (T.block b).size) : ((T.block b).path j).walk.support.toFinset.card ≤ 3 := by
    rw [(hp ⟨b, j⟩).support_eq]
    exact support_card_le _ (h.short _)
  calc
    _ ≤ (univ : Finset (Fin (T.block b).size)).card * 3 :=
      card_biUnion_le_card_mul _ _ _ fun j _ => small j
    _ ≤ 6 * R := by simp only [card_univ, Fintype.card_fin]; have := h.size_le b; omega

/-- Move an entry hit to its successor slot. Source and destination hits on the
*same piece* are disjoint, so this costs no factor of two. -/
theorem load_le (v : V) : T.load v ≤ endpointCount p v := by
  classical
  obtain ⟨sel, hp, -⟩ := h.uses
  let src (ij : T.Labels) := ((T.block ij.1).path ij.2).src
  let hits (f : T.Labels → V) := univ.filter fun ij => f ij = v
  let next : T.Labels ↪ T.Labels := (Function.Embedding.refl _).sigmaMap fun b =>
    ⟨(T.block b).next, fun j k he => by
      have hm : j.val + 1 ≡ k.val + 1 [MOD (T.block b).size] := congrArg Fin.val he
      exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hm).eq_of_lt_of_lt j.isLt k.isLt)⟩
  have move : (hits T.entries).card ≤ (hits src).card := card_le_card_of_injOn next
    (fun _ hij => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hij).2⟩) next.injective.injOn
  have hd : Disjoint (hits T.exits) (hits src) := Finset.disjoint_left.mpr fun {ij} he hs =>
    (T.block ij.1).nontriv ij.2 ((mem_filter.mp hs).2.trans (mem_filter.mp he).2.symm)
  calc
    T.load v = (hits T.exits ∪ hits T.entries).card := by
      unfold RingPlan.load; congr 1; ext; simp [hits]
    _ ≤ (hits T.exits).card + (hits T.entries).card := card_union_le ..
    _ ≤ (hits T.exits).card + (hits src).card := Nat.add_le_add_left move _
    _ = (hits T.exits ∪ hits src).card := (card_union_of_disjoint hd).symm
    _ ≤ endpointCount p v := by
      apply card_le_card_of_injOn sel _ sel.injective.injOn
      intro ij hij
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      apply ((hp ij).ends_iff v).mp
      exact (mem_union.mp hij).elim (fun he => Or.inr (mem_filter.mp he).2)
        (fun hs => Or.inl (mem_filter.mp hs).2)

end Scheduled

open Classical in
private theorem covered_of_slot [Fintype V] (T : RingPlan F W P) (ij : T.Labels) {e : Sym2 V}
    (he : e ∈ ((T.block ij.1).path ij.2).edgeFinset) : e ∈ T.covered.edgeFinset := by
  apply SimpleGraph.mem_edgeFinset.mpr
  simp only [RingPlan.covered, RingBlock.graph, edgeSet_iSup, Set.mem_iUnion,
    Routing.footprint_edgeSet, Walk.mem_edgeSet]
  exact ⟨ij.1, ij.2, he⟩

namespace Scheduled

variable [Fintype V] [Fintype I] [Fintype A] {B : Bins p P A} {T : RingPlan F W P}
variable {R : ℕ} {colors : A → ℕ} (h : Scheduled B T R colors)
include h

/-- All loss of coverage comes from spares; each has at most two edges. -/
theorem singles_le : T.singles ≤ initialSingles p + 2 * ∑ a, B.spareBudget colors a := by
  classical
  obtain ⟨sel, hp, hm, -⟩ := h.uses
  let allEdges := univ.biUnion fun i => (p i).edgeFinset
  let spareEdges := (unused sel).biUnion fun i => (p i).edgeFinset
  have sub : F.edgeFinset \ T.covered.edgeFinset ⊆ (F.edgeFinset \ allEdges) ∪ spareEdges := by
    intro e he
    obtain ⟨hF, hnc⟩ := mem_sdiff.mp he
    by_cases hall : e ∈ allEdges
    · obtain ⟨i, -, hi⟩ := mem_biUnion.mp hall
      by_cases hr : i ∈ Set.range sel
      · obtain ⟨ij, rfl⟩ := hr
        exact (hnc (covered_of_slot T ij ((hp ij).edges_eq.symm ▸ hi))).elim
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_unused.mpr hr, hi⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hF, hall⟩)
  have count : (unused sel).card ≤ ∑ a, B.spareBudget colors a :=
    (card_eq_sum_card_fiberwise (f := B.bin) (fun _ _ => mem_univ _)).le.trans
      (sum_le_sum fun a _ => hm a)
  have spare : spareEdges.card ≤ (unused sel).card * 2 := by
    apply card_biUnion_le_card_mul
    intro i _
    rw [PathPiece.edgeFinset_eq_toFinset]
    exact (p i).walk.edges.toFinset_card_le.trans (by rw [Walk.length_edges]; exact h.short _)
  calc
    T.singles = (F.edgeFinset \ T.covered.edgeFinset).card := by simp only [RingPlan.singles, edgeFinset_sdiff]
    _ ≤ _ := (card_le_card sub).trans (card_union_le ..)
    _ ≤ initialSingles p + 2 * ∑ a, B.spareBudget colors a := by dsimp [initialSingles, allEdges]; omega

/-- Sharp aggregate estimate distinguishing same-part and cross-part bins. -/
theorem cost_le : T.count + T.singles ≤ initialSingles p + (∑ a, colors a) +
    2 * (∑ a, B.spareBudget colors a) + Fintype.card I / (2 * R) := by
  have := h.singles_le; have := h.count_le; omega

/-- Coarser estimate independent of which bins join different parts. -/
theorem cost_le_uniform : T.count + T.singles ≤ initialSingles p + 3 * (∑ a, colors a) +
    Fintype.card I / (2 * R) := by
  have hc : ∑ a, B.spareBudget colors a ≤ ∑ a, colors a :=
    sum_le_sum fun a _ => by dsimp [Bins.spareBudget]; split <;> omega
  have := h.cost_le; omega

end Scheduled

namespace Bins

variable [Fintype I] [Fintype A] (B : Bins p P A)

/-- If bins are already vertex-disjoint matchings, no coloring is required.
One spare is allowed in a cross-part bin and none in a same-part bin. -/
theorem scheduleOfMatchings (R : ℕ) (hR : 0 < R) (hn : ∀ i, (p i).src ≠ (p i).dst)
    (hs : ∀ i, (p i).walk.length ≤ 2)
    (hd : Pairwise fun i j => Disjoint (p i).edgeFinset (p j).edgeFinset) (hm : B.Matched) :
    ∃ T : RingPlan F W P, Scheduled B T R (fun _ => 1) := by
  obtain ⟨K⟩ := pack B.bin (fun a => B.left a = B.right a) R hR
  let T := B.toRingPlan K hn hm hd
  refine ⟨T, ⟨⟨K.pick, fun ij => (B.pathAt_spec K ij.1 ij.2).1,
    fun a => (K.unused_le a).trans ?_, fun b => ⟨K.group b, K.group_slot b, K.even b,
      fun j => (B.pathAt_spec K b j).2⟩⟩, hs, ?_, K.small⟩⟩
  · rename_i a
    by_cases he : B.left a = B.right a <;> simpa [spareBudget, he] using K.spare_le a
  · change K.count ≤ _
    simpa only [sum_const, card_univ, smul_eq_mul, mul_one] using K.count_le

/-- Color each bin and return a ring plan with certified bounds. In
`obtain ⟨T, h⟩ := B.schedule D R hR hn hs hd hD`, use `h.count_le`,
`h.singles_le`, `h.cost_le`, `h.labels_le`, `h.size_le`, `h.vertices_le` and
`h.load_le`. Writing `C = ∑ a, (3*D a + 1)`, and `X` for that sum restricted
to distinct-part bins, the cost is at most
`initialSingles p + C + 2*X + Fintype.card I / (2*R)`.
-/
theorem schedule (D : A → ℕ) (R : ℕ) (hR : 0 < R) (hn : ∀ i, (p i).src ≠ (p i).dst)
    (hs : ∀ i, (p i).walk.length ≤ 2)
    (hd : Pairwise fun i j => Disjoint (p i).edgeFinset (p j).edgeFinset)
    (hD : ∀ a v, B.occurrences a v ≤ D a) :
    ∃ T : RingPlan F W P, Scheduled B T R (fun a => 3 * D a + 1) := by
  classical
  let binSet (a : A) := univ.filter fun i => B.bin i = a
  let S (i : I) := (p i).walk.support.toFinset
  have colored (a : A) : ∃ col : I → Fin (3 * D a + 1),
      (binSet a : Set I).Pairwise fun i j => col i = col j → Disjoint (S i) (S j) := by
    apply greedyColor
    · exact fun i _ => support_card_le _ (hs i)
    · intro v; simpa [binSet, S, occurrences, filter_filter] using hD a v
  choose col hcol using colored
  let C := (a : A) × Fin (3 * D a + 1)
  let row (i : I) : C := ⟨B.bin i, col (B.bin i) i⟩
  let M : Bins p P C := ⟨row, fun c => B.left c.1, fun c => B.right c.1, B.ends⟩
  have hm : M.Matched := by
    intro i j hij he
    have ha : B.bin i = B.bin j := congrArg Sigma.fst he
    have hc : (col (B.bin i) i).val = (col (B.bin j) j).val := congrArg (fun c : C => c.2.val) he
    rw [← ha] at hc
    exact hcol (B.bin i) (mem_filter.mpr ⟨mem_univ _, rfl⟩) (mem_filter.mpr ⟨mem_univ _, ha.symm⟩)
      hij (Fin.ext hc)
  obtain ⟨T, h⟩ := M.scheduleOfMatchings R hR hn hs hd hm
  refine ⟨T, ⟨?_, hs, ?_, h.size_le⟩⟩
  · obtain ⟨sel, hp, hm, blocks⟩ := h.uses
    refine ⟨sel, hp, fun a => ?_, fun b => ?_⟩
    · let t := B.omitted sel a
      have sub (k : Fin (3 * D a + 1)) : t.filter (fun i => col a i = k) ⊆
          M.omitted sel ⟨a, k⟩ := by
        intro i hi
        obtain ⟨ht, hc⟩ := mem_filter.mp hi
        obtain ⟨hu, ha⟩ := (B.mem_omitted).mp ht
        subst a
        exact M.mem_omitted.mpr ⟨hu, congrArg (Sigma.mk (B.bin i)) hc⟩
      have bound : t.card ≤ ∑ k : Fin (3 * D a + 1), M.spareBudget (fun _ => 1) ⟨a, k⟩ :=
        (card_eq_sum_card_fiberwise (f := col a) (fun _ _ => mem_univ _)).le.trans
          (sum_le_sum fun k _ => (card_le_card (sub k)).trans (hm ⟨a, k⟩))
      by_cases he : B.left a = B.right a <;> simpa [t, M, spareBudget, he] using bound
    · obtain ⟨c, hc, halt⟩ := blocks b
      exact ⟨c.1, fun j => congrArg Sigma.fst (hc j), halt⟩
  · simpa [C, Fintype.card_sigma] using h.count_le

end Bins

end Schedule
end EG184
