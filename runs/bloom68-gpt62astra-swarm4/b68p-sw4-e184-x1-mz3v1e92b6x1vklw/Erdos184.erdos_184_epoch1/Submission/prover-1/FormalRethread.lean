import Submission.FormalSplit
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Initial threading of an even-degree simple graph

At each vertex, pair consecutive neighbors in increasing order of rank. Orient
these pairs coherently around their circuits. Then match the incoming edge in
each block to the outgoing edge in the *next* block at that vertex. Only the
last block at a vertex can give a non-increasing turn.
-/

namespace FormalRethread

open Equiv Function SimpleGraph

noncomputable section

variable {V : Type*}

/-- An injective natural-number rank, also for an empty finite type. -/
def finiteRank (X : Type*) [Finite X] : X ↪ ℕ := by
  letI := Fintype.ofFinite X
  exact (Fintype.equivFin X).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩

/-- The local block indices at all vertices, with their vertex attached. -/
abbrev Block (k : V → ℕ) := Σ v, Fin (k v)

/-- All dart slots, in consecutive pairs in the sorted neighbor lists. The
order law separates *every* slot of an earlier block from *every* slot of a
later one, regardless of the orientations the circuits will choose. -/
structure SortedBlocks (G : SimpleGraph V) (rank : V → ℕ) where
  count : V → ℕ
  dart : (Block count × Bool) ≃ G.Dart
  center (b : Block count) (t : Bool) : (dart (b, t)).fst = b.1
  ordered (v : V) (i j : Fin (count v)) (h : i < j) (t u : Bool) :
    rank (dart (⟨v,i⟩, t)).snd < rank (dart (⟨v,j⟩, u)).snd

private def neighborDarts (G : SimpleGraph V) : (Σ v, G.neighborSet v) ≃ G.Dart where
  toFun p := G.dartOfNeighborSet p.1 p.2
  invFun d := ⟨d.fst, d.snd, d.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def slotIndex (n : ℕ) : Fin n × Bool ≃ Fin (n * 2) :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

private theorem slotIndex_lt {n : ℕ} {i j : Fin n} (h : i < j) (t u : Bool) :
    slotIndex n (i, t) < slotIndex n (j, u) := by
  change (finTwoEquiv.symm t).val + 2 * i.val < (finTwoEquiv.symm u).val + 2 * j.val
  have := (finTwoEquiv.symm t).isLt
  change i.val < j.val at h
  omega

/-- Pair the sorted neighbors `0,1; 2,3; ...` at each vertex. -/
def sortedBlocks (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (even : ∀ v, Even (G.degree v)) (rank : V → ℕ) (hr : Injective rank) :
    SortedBlocks G rank := by
  classical
  let k (v : V) := (even v).choose
  have hk (v : V) : Fintype.card (G.neighborSet v) = k v * 2 := by
    rw [G.card_neighborSet_eq_degree, Nat.mul_two]
    exact (even v).choose_spec
  letI locOrder (v : V) : LinearOrder (G.neighborSet v) :=
    LinearOrder.lift' (fun x : G.neighborSet v => rank x.val) (hr.comp Subtype.val_injective)
  let num (v : V) := Fintype.orderIsoFinOfCardEq (G.neighborSet v) (hk v)
  let slots (v : V) := (slotIndex (k v)).trans (num v).toEquiv
  refine ⟨k, ((Equiv.sigmaProdDistrib (fun v => Fin (k v)) Bool).trans
    (Equiv.sigmaCongrRight slots)).trans (neighborDarts G), fun _ _ => rfl, ?_⟩
  intro v i j hij t u
  exact (num v).strictMono (slotIndex_lt hij t u)

/-- Cyclically advance the block index without changing its vertex. -/
def rotate (k : V → ℕ) : Perm (Block k) :=
  Equiv.sigmaCongrRight fun v => finRotate (k v)

private theorem lt_rotate_of_not_last {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
    i < finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply (lt_finRotate_iff_ne_last i).2
    intro hi
    simp [hi] at h

section Alternation

variable {D : Type*} [Finite D]

/-- Two fixed-point-free involutions on a finite type admit a common
alternating sign. For `f = m*r`, the `f`-orbit of `r x` cannot be the
`f`-orbit of `x`: a path `(f^n) x = r x` can be shortened by two at its
ends, and lengths zero and one would be fixed points of `r` and `m`,
respectively. Comparing the ranks of the two orbits chooses their direction. -/
theorem alternating_sign (r m : Perm D) (hr : Involutive r) (hm : Involutive m)
    (nr : ∀ x, r x ≠ x) (nm : ∀ x, m x ≠ x) :
    ∃ P : D → Prop, (∀ x, P (r x) ↔ ¬ P x) ∧ (∀ x, P (m x) ↔ ¬ P x) := by
  let f := m * r
  have f_def (x : D) : f x = m (r x) := rfl
  have frf (x : D) : f (r (f x)) = r x := by rw [f_def, hr, f_def, hm]
  have no_path (n : ℕ) : ∀ x : D, (f ^ n) x ≠ r x := by
    induction n using Nat.twoStepInduction with
    | zero => intro x; simpa using (nr x).symm
    | one => intro x; simpa only [pow_one, f_def] using nm (r x)
    | more n ih _ =>
      intro x hx
      apply ih (f x)
      apply f.injective
      rw [frf]
      rwa [pow_succ', pow_succ, Perm.mul_apply, Perm.mul_apply] at hx
  let q (x : D) : FormalSplit.Orbits f := Quotient.mk _ x
  let a := finiteRank (FormalSplit.Orbits f)
  have qf (x : D) : q (f x) = q x :=
    Quotient.sound (s := Perm.SameCycle.setoid f) Perm.SameCycle.rfl.apply_left
  have sep (x : D) : a (q x) ≠ a (q (r x)) := by
    intro he
    have hc := Quotient.exact (s := Perm.SameCycle.setoid f) (a.injective he)
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hc
    exact no_path n x hn
  let P (x : D) := a (q x) < a (q (r x))
  have flip (x : D) : P (r x) ↔ ¬P x := by
    dsimp only [P]; rw [hr]; have := sep x; omega
  refine ⟨P, flip, fun x => ?_⟩
  have h₁ : q (m x) = q (r x) := by simpa only [f_def, hr x] using qf (r x)
  have h₂ : q (r (m x)) = q x := by simpa only [f_def, hr (m x), hm x] using (qf (r (m x))).symm
  dsimp only [P]; rw [h₁, h₂]; have := sep x; omega

end Alternation

variable {G : SimpleGraph V} {rank : V → ℕ}

namespace SortedBlocks

variable (A : SortedBlocks G rank)

/-- The involution pairing the two darts in each local block. -/
def mate : Perm G.Dart :=
  A.dart.symm.trans (((Equiv.refl _).prodCongr Equiv.boolNot).trans A.dart)

@[simp] theorem mate_slot (b : Block A.count) (t : Bool) :
    A.mate (A.dart (b,t)) = A.dart (b,!t) := by simp [mate]

/-- A coherent orientation of the paired circuits. A positive dart points
out of its block center. One dart per edge and one per block is positive. -/
structure Signs where
  pos : G.Dart → Prop
  rev (d : G.Dart) : pos d.symm ↔ ¬ pos d
  pair (b : Block A.count) (t : Bool) : pos (A.dart (b,!t)) ↔ ¬ pos (A.dart (b,t))

/-- Choose signs by orienting the dart circuits followed by `mate ∘ symm`. -/
theorem exists_signs [Finite V] : Nonempty A.Signs := by
  let : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  have hm : Involutive A.mate := by
    intro d; obtain ⟨⟨b,t⟩, rfl⟩ := A.dart.surjective d; simp
  have nm : ∀ d, A.mate d ≠ d := by
    intro d; obtain ⟨⟨b,t⟩, rfl⟩ := A.dart.surjective d; cases t <;> simp
  obtain ⟨P, hr, hp⟩ := alternating_sign (Dart.symm_involutive.toPerm _) A.mate
    Dart.symm_involutive hm Dart.symm_ne nm
  exact ⟨⟨P, hr, fun b t => by simpa only [mate_slot] using hp (A.dart (b,t))⟩⟩

end SortedBlocks

/-- Undirected edge underlying a dart, in the actual edge-set subtype. -/
def edgeOfDart (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

private theorem edgeOfDart_surjective : Surjective (edgeOfDart (G := G)) := by
  rintro ⟨e, he⟩
  obtain ⟨v, w⟩ := e
  exact ⟨⟨(v,w), he⟩, rfl⟩

@[simp] theorem edgeOfDart_symm (d : G.Dart) : edgeOfDart d.symm = edgeOfDart d :=
  Subtype.ext d.edge_symm

namespace SortedBlocks.Signs

variable {A : SortedBlocks G rank} (c : A.Signs)

/-- Reverse all circuit directions. Its selected dart at each block is the
other member of the pair, i.e. the reverse of the actual incoming edge. -/
def neg : A.Signs where
  pos d := ¬ c.pos d
  rev d := not_congr (c.rev d)
  pair b t := not_congr (c.pair b t)

/-- Slot of the outgoing dart in a block. -/
def bit (b : Block A.count) : Bool := by
  classical exact if c.pos (A.dart (b,false)) then false else true

private theorem pos_iff_bit (b : Block A.count) (t : Bool) :
    c.pos (A.dart (b,t)) ↔ t = c.bit b := by
  have hpair : c.pos (A.dart (b,true)) ↔ ¬ c.pos (A.dart (b,false)) := c.pair b false
  cases t <;> by_cases h : c.pos (A.dart (b,false)) <;> simp [bit, hpair, h]

/-- The outward-pointing representative of a block. -/
def selected (b : Block A.count) : G.Dart := A.dart (b, c.bit b)

theorem selected_pos (b : Block A.count) : c.pos (c.selected b) :=
  (c.pos_iff_bit b _).2 rfl

theorem selected_center (b : Block A.count) : (c.selected b).fst = b.1 := A.center b _

private theorem selected_injective : Injective c.selected :=
  fun _ _ h => congrArg Prod.fst (A.dart.injective h)

private theorem exists_selected {d : G.Dart} (h : c.pos d) : ∃ b, c.selected b = d := by
  obtain ⟨⟨b,t⟩, rfl⟩ := A.dart.surjective d
  exact ⟨b, by rw [(c.pos_iff_bit b t).1 h]; rfl⟩

private theorem eq_of_pos {d d' : G.Dart} (hd : c.pos d) (hd' : c.pos d')
    (h : d.edge = d'.edge) : d = d' := by
  rcases (dart_edge_eq_iff _ _).1 h with h | rfl
  · exact h
  · exact ((c.rev d').1 hd hd').elim

/-- Matching every block to its unique outgoing edge is a bijection onto the
undirected edge set; `c.neg.edgeEquiv` similarly matches the incoming edges. -/
def edgeEquiv : Block A.count ≃ G.edgeSet := by
  apply Equiv.ofBijective (fun b => edgeOfDart (c.selected b))
  constructor
  · intro b b' h
    exact c.selected_injective (c.eq_of_pos (c.selected_pos b) (c.selected_pos b')
      (congrArg Subtype.val h))
  · intro e
    obtain ⟨d, rfl⟩ := edgeOfDart_surjective e
    by_cases hd : c.pos d
    · obtain ⟨b, rfl⟩ := c.exists_selected hd
      exact ⟨b, rfl⟩
    · obtain ⟨b, hb⟩ := c.exists_selected ((c.rev d).2 hd)
      exact ⟨b, by simp [hb]⟩

theorem edgeEquiv_val (b : Block A.count) : (c.edgeEquiv b).val = (c.selected b).edge := rfl

/-- The oriented dart for each undirected edge. -/
def oriented (e : G.edgeSet) : G.Dart := c.selected (c.edgeEquiv.symm e)

theorem oriented_edge (e : G.edgeSet) : (c.oriented e).edge = e.val := by
  rw [oriented, ← edgeEquiv_val, apply_symm_apply]

theorem oriented_outgoing (b : Block A.count) : c.oriented (c.edgeEquiv b) = c.selected b := by
  rw [oriented, symm_apply_apply]

theorem oriented_incoming (b : Block A.count) :
    c.oriented (c.neg.edgeEquiv b) = (c.neg.selected b).symm := by
  apply c.eq_of_pos (d := c.oriented (c.neg.edgeEquiv b)) (c.selected_pos _)
    ((c.rev _).2 (c.neg.selected_pos b))
  rw [oriented_edge, Dart.edge_symm, edgeEquiv_val]

/-- Match an incoming edge at block `i` to the outgoing edge at the next
block, cyclically and locally at the same vertex. -/
def successor : Perm G.edgeSet :=
  c.neg.edgeEquiv.symm.trans ((rotate A.count).trans c.edgeEquiv)

theorem successor_incoming (b : Block A.count) :
    c.successor (c.neg.edgeEquiv b) = c.edgeEquiv (rotate A.count b) := by simp [successor]

theorem incoming_center (b : Block A.count) : (c.oriented (c.neg.edgeEquiv b)).snd = b.1 := by
  rw [oriented_incoming]; exact c.neg.selected_center b

theorem follows (e : G.edgeSet) : (c.oriented (c.successor e)).fst = (c.oriented e).snd := by
  obtain ⟨b, rfl⟩ := c.neg.edgeEquiv.surjective e
  rw [successor_incoming, oriented_outgoing, incoming_center]
  exact c.selected_center _

/-- All turns from non-last blocks strictly increase in rank. -/
theorem rises (v : V) (i : Fin (A.count v)) (hi : i.val + 1 < A.count v) :
    rank (c.oriented (c.neg.edgeEquiv ⟨v,i⟩)).fst <
    rank (c.oriented (c.successor (c.neg.edgeEquiv ⟨v,i⟩))).snd := by
  rw [oriented_incoming, successor_incoming, oriented_outgoing]
  exact A.ordered v i _ (lt_rotate_of_not_last i hi) _ _

private theorem last_of_descent (b : Block A.count)
    (h : rank (c.oriented (c.successor (c.neg.edgeEquiv b))).snd ≤
         rank (c.oriented (c.neg.edgeEquiv b)).fst) : b.2.val + 1 = A.count b.1 := by
  obtain ⟨v,i⟩ := b
  exact Nat.le_antisymm i.isLt (Nat.le_of_not_gt fun hlt => (c.rises v i hlt).not_ge h)

private theorem block_eq_of_last {k : V → ℕ} {b b' : Block k} (hv : b.1 = b'.1)
    (hb : b.2.val + 1 = k b.1) (hb' : b'.2.val + 1 = k b'.1) : b = b' := by
  obtain ⟨v, ⟨i, hi⟩⟩ := b
  obtain ⟨w, ⟨j, hj⟩⟩ := b'
  dsimp only at hv hb hb'
  subst w
  obtain rfl : i = j := by omega
  rfl

/-- The middle-vertex charge is injective on *all* non-increasing turns,
without restricting either the vertices or the edges to a bipartition. -/
theorem descents_injOn : Set.InjOn (fun e => (c.oriented e).snd)
    {e | rank (c.oriented (c.successor e)).snd ≤ rank (c.oriented e).fst} := by
  intro e he e' he' hv
  obtain ⟨b, rfl⟩ := c.neg.edgeEquiv.surjective e
  obtain ⟨b', rfl⟩ := c.neg.edgeEquiv.surjective e'
  exact congrArg c.neg.edgeEquiv (block_eq_of_last
    ((c.incoming_center b).symm.trans (hv.trans (c.incoming_center b')))
    (c.last_of_descent b he) (c.last_of_descent b' he'))

end SortedBlocks.Signs

/-- Initial threading on the actual undirected edges, before a bipartition
has been specified. `unique_descent` counts failures of *strict* increase. -/
structure Initial (G : SimpleGraph V) (rank : V → ℕ) where
  orient : G.edgeSet → G.Dart
  edge_eq (e : G.edgeSet) : (orient e).edge = e.val
  σ : Perm G.edgeSet
  follows (e : G.edgeSet) : (orient (σ e)).fst = (orient e).snd
  unique_descent : Set.InjOn (fun e => (orient e).snd)
    {e | rank (orient (σ e)).snd ≤ rank (orient e).fst}

/-- General even-degree theorem: the order can be prescribed and neither
connectivity, nonemptiness, nor a bipartition is needed. -/
theorem exists_threading [Finite V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (even : ∀ v, Even (G.degree v)) (rank : V → ℕ) (hr : Injective rank) :
    Nonempty (Initial G rank) := by
  let A := sortedBlocks G even rank hr
  obtain ⟨c⟩ := A.exists_signs
  exact ⟨⟨c.oriented, c.oriented_edge, c.successor, c.follows, c.descents_injOn⟩⟩

namespace Initial

variable (I : Initial G rank) (side : V → Bool)
  (cross : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y)

/-- Interpret a general initial threading as `FormalSplit.Edges` when given
a crossing vertex coloring. The edge type is unchanged. -/
def edges : FormalSplit.Edges G.edgeSet V where
  src e := (I.orient e).fst
  dst e := (I.orient e).snd
  side := side
  crosses e := cross (I.orient e).adj

/-- Layer descents inject into middle vertices in the *opposite* layer. -/
theorem layer_bound [Finite V] [Fintype G.edgeSet] (s : Bool) :
    ((I.edges side cross).descents rank s I.σ).card ≤ Nat.card {v // side v = !s} := by
  let H := I.edges side cross
  let f (e : H.descents rank s I.σ) : {v // side v = !s} :=
    ⟨H.dst e, Bool.eq_not_of_ne (by
      have hs := ((H.mem_descents rank).1 e.property).1
      intro hd
      exact H.crosses e (hs.trans hd.symm))⟩
  have hf : Injective f := by
    intro i j hij
    exact Subtype.ext (I.unique_descent ((H.mem_descents rank).1 i.property).2
      ((H.mem_descents rank).1 j.property).2 (congrArg Subtype.val hij))
  exact (Nat.card_eq_finsetCard _).symm.trans_le (Nat.card_le_card_of_injective f hf)

/-- In particular the budget for either Boolean side is at most the number of vertices. -/
theorem budget [Finite V] [Fintype G.edgeSet] (s : Bool) :
    ((I.edges side cross).descents rank s I.σ).card ≤ Nat.card V :=
  (I.layer_bound side cross s).trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- The two budgets together also fit in the vertex count: the charge is
injective on their union, not just on each individual layer. -/
theorem sum_budgets [Finite V] [Fintype G.edgeSet] :
    ((I.edges side cross).descents rank false I.σ).card +
    ((I.edges side cross).descents rank true I.σ).card ≤ Nat.card V := by
  classical
  let H := I.edges side cross
  let S := H.descents rank false I.σ
  let T := H.descents rank true I.σ
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro e hs ht
    have hs' := ((H.mem_descents rank).1 hs).1
    have ht' := ((H.mem_descents rank).1 ht).1
    exact Bool.false_ne_true (hs'.symm.trans ht')
  have bad (e : ↥(S ∪ T)) : rank (I.orient (I.σ e)).snd ≤ rank (I.orient e).fst := by
    rcases Finset.mem_union.1 e.property with h | h <;> exact ((H.mem_descents rank).1 h).2
  have hinj : Injective (fun e : ↥(S ∪ T) => (I.orient e).snd) := fun i j h =>
    Subtype.ext (I.unique_descent (bad i) (bad j) h)
  change S.card + T.card ≤ Nat.card V
  rw [← Finset.card_union_of_disjoint hd, ← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective _ hinj

end Initial

/-- The `FormalSplit` initial-threading interface with prescribed injective rank. -/
theorem exists_initial_of_rank [Finite V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [Fintype G.edgeSet] (side : V → Bool) (cross : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y)
    (even : ∀ v, Even (G.degree v)) (rank : V → ℕ) (hr : Injective rank) :
    ∃ (H : FormalSplit.Edges G.edgeSet V) (σ : Perm G.edgeSet),
      H.side = side ∧ (∀ e, s(H.src e, H.dst e) = e.val) ∧ H.Follows σ ∧
      ∀ s, (H.descents rank s σ).card ≤ Nat.card V := by
  obtain ⟨I⟩ := exists_threading G even rank hr
  exact ⟨I.edges side cross, I.σ, rfl, I.edge_eq, I.follows, I.budget side cross⟩

/-- Choose the rank, the orientation and the initial successor simultaneously
for any finite bipartite simple graph of even degrees. -/
theorem exists_initial [Finite V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [Fintype G.edgeSet] (side : V → Bool) (cross : ∀ ⦃x y⦄, G.Adj x y → side x ≠ side y)
    (even : ∀ v, Even (G.degree v)) :
    ∃ (H : FormalSplit.Edges G.edgeSet V) (rank : V → ℕ) (σ : Perm G.edgeSet),
      H.side = side ∧ (∀ e, s(H.src e, H.dst e) = e.val) ∧ Injective rank ∧ H.Follows σ ∧
      ∀ s, (H.descents rank s σ).card ≤ Nat.card V := by
  let r := finiteRank V
  obtain ⟨H, σ, hs, he, hf, hb⟩ := exists_initial_of_rank G side cross even r r.injective
  exact ⟨H, r, σ, hs, he, r.injective, hf, hb⟩

end
end FormalRethread
