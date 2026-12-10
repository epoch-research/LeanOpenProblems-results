import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Rev

/-!
# Orienting the initial transitions in the Erdős 184 winding construction

Two fixed-point-free involutions are jointly two-colorable. The permutation obtained by
applying both involutions in succession walks two steps around each alternating circuit.
Its two orbits on that circuit are distinct, even if the involutions agree on the circuit.
Choosing one of the two orbits amounts to orienting the circuit.

* `exists_flip_color` is the abstract result for two involutions.
* `exists_eulerian_orientation` is the graph theorem; `sortedOrientation` is a chosen
  witness, and `neighborPairs_rank` specifies the exact sorted indices of each pair.
* `Orientation.edgeEquiv` identifies forward darts with `G.edgeSet`.
* `Orientation.successor` turns any incoming-to-outgoing rematching into an edge
  permutation. `Orientation.sum_successor` sums its transition costs star by star.

Only Mathlib is imported. With `[Finite V]` rather than `[Fintype V]`, use
`letI := Fintype.ofFinite V` and classical decidability of adjacency.
-/

namespace Erdos184.WindOrient

open Equiv SimpleGraph
open scoped BigOperators

section Circuits

variable {D : Type*} (a b : D → D) (ha : Function.Involutive a) (hb : Function.Involutive b)

/-- The two-step successor in the union of the two matchings. -/
def alternatingStep : Perm D := (hb.toPerm b) * (ha.toPerm a)

@[simp] theorem alternatingStep_apply (x : D) : alternatingStep a b ha hb x = b (a x) := rfl

/-- A half-edge and its partner under the first matching lie in *different* two-step
orbits. For a putative path of length `n + 2`, strip off one step at each end; length
zero would give a fixed point of `a`, and length one a fixed point of `b`. -/
theorem not_sameCycle_partner [Finite D] (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) (x : D) :
    ¬ (alternatingStep a b ha hb).SameCycle x (a x) := by
  let σ := alternatingStep a b ha hb
  have impossible (n : ℕ) : ∀ d : D, (σ ^ n) d ≠ a d := by
    induction n using Nat.twoStepInduction with
    | zero => intro d; simpa only [pow_zero, Perm.one_apply] using (fa d).symm
    | one => intro d; simpa only [pow_one, σ, alternatingStep_apply] using fb (a d)
    | more n ih _ =>
      intro d h
      apply ih (σ d)
      apply σ.injective
      calc
        σ ((σ ^ n) (σ d)) = (σ ^ (n + 2)) d := by rw [pow_succ' σ (n + 1), pow_succ σ n]; rfl
        _ = a d := h
        _ = σ (a (σ d)) := by change a d = b (a (a (b (a d)))); rw [ha _, hb _]
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact impossible n x hn

include ha hb in
/-- A simultaneous two-coloring. This includes empty types and components on which
`a = b` (two parallel matching edges). No connectivity or distinctness is assumed. -/
theorem exists_flip_color [Finite D] (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) :
    ∃ color : D → Bool, (∀ x, color (a x) = !(color x)) ∧ (∀ x, color (b x) = !(color x)) := by
  let σ := alternatingStep a b ha hb
  let Q := Quotient (Perm.SameCycle.setoid σ)
  obtain ⟨n, ⟨rank⟩⟩ := Finite.exists_equiv_fin Q
  let key (x : D) : Fin n := rank (Quotient.mk _ x)
  have step_key (x : D) : key (σ x) = key x :=
    congrArg rank (Quotient.sound (Perm.SameCycle.rfl.apply_left : σ.SameCycle (σ x) x))
  have different (x : D) : key x ≠ key (a x) := fun h ↦
    not_sameCycle_partner a b ha hb fa fb x (Quotient.exact (rank.injective h))
  have opposite (x : D) : decide (key (a x) < key x) = !decide (key x < key (a x)) := by
    rcases lt_or_gt_of_ne (different x) with h | h <;> simp [h, h.not_gt]
  refine ⟨fun x ↦ decide (key x < key (a x)), ?_, ?_⟩
  · intro x
    simpa only [ha x] using opposite x
  · intro x
    have h₁ : key (b x) = key (a x) := by
      simpa only [σ, alternatingStep_apply, ha x] using step_key (a x)
    have h₂ : key x = key (a (b x)) := by
      simpa only [σ, alternatingStep_apply, ha (b x), hb x] using step_key (a (b x))
    simpa only [h₁, ← h₂] using opposite x

end Circuits

/-! ## Darts, edges, and local pairings -/

variable {V : Type*} (G : SimpleGraph V)

/-- `forward d = true` means that the edge is oriented from `d.fst` to `d.snd`. -/
structure Orientation where
  forward : G.Dart → Bool
  flip_reverse (d : G.Dart) : forward d.symm = !(forward d)

namespace Orientation

variable {G} (O : Orientation G)

/-- The selected darts, usable directly as the directed edge labels. -/
abbrev DirectedEdge := {d : G.Dart // O.forward d = true}

/-- Forgetting the direction is a bijection onto the **actual** edges of `G`. -/
noncomputable def edgeEquiv : O.DirectedEdge ≃ G.edgeSet :=
  Equiv.ofBijective (fun e ↦ ⟨e.val.edge, e.val.edge_mem⟩) <| by
    constructor
    · intro d e h
      have he : d.val.edge = e.val.edge := congrArg Subtype.val h
      apply Subtype.ext
      rcases (dart_edge_eq_iff _ _).mp he with heq | heq
      · exact heq
      · have hd := d.property
        simp [heq, O.flip_reverse, e.property] at hd
    · rintro ⟨e, he⟩
      obtain ⟨v, w⟩ := e
      let d : G.Dart := ⟨(v, w), he⟩
      cases hd : O.forward d with
      | true => exact ⟨⟨d, hd⟩, rfl⟩
      | false => exact ⟨⟨d.symm, by rw [O.flip_reverse, hd]; rfl⟩, Subtype.ext d.edge_symm⟩

@[simp] theorem edgeEquiv_val (e : O.DirectedEdge) : (O.edgeEquiv e).val = e.val.edge := rfl

theorem edge_injective : Function.Injective (fun e : O.DirectedEdge ↦ e.val.edge) :=
  fun _ _ h ↦ O.edgeEquiv.injective (Subtype.ext h)

/-- The oriented representative of an unoriented edge. -/
noncomputable def orientEdge (e : G.edgeSet) : G.Dart := (O.edgeEquiv.symm e).val

@[simp] theorem orientEdge_edge (e : G.edgeSet) : (O.orientEdge e).edge = e.val :=
  congrArg Subtype.val (O.edgeEquiv.apply_symm_apply e)

@[simp] theorem orientEdge_forward (e : G.edgeSet) : O.forward (O.orientEdge e) = true :=
  (O.edgeEquiv.symm e).property

theorem orientEdge_of_forward {d : G.Dart} (hd : O.forward d = true) :
    O.orientEdge ⟨d.edge, d.edge_mem⟩ = d :=
  congrArg Subtype.val (O.edgeEquiv.symm_apply_apply (⟨d, hd⟩ : O.DirectedEdge))

/-- Recover the selected direction using *either* dart of the undirected edge. -/
theorem orientEdge_of_dart (d : G.Dart) :
    O.orientEdge ⟨d.edge, d.edge_mem⟩ = if O.forward d then d else d.symm := by
  cases hd : O.forward d with
  | true => exact O.orientEdge_of_forward hd
  | false =>
    have hr : O.forward d.symm = true := by rw [O.flip_reverse, hd]; rfl
    have he : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = ⟨d.symm.edge, d.symm.edge_mem⟩ :=
      Subtype.ext d.edge_symm.symm
    rw [he]; exact O.orientEdge_of_forward hr

end Orientation

variable [Fintype V] [DecidableRel G.Adj]

/-- Neighbors at `v`, as the subtype of the neighbor finset. -/
abbrev Star (v : V) := ↥(G.neighborFinset v)

def dartAt (v : V) (w : Star G v) : G.Dart := ⟨(v, w), (G.mem_neighborFinset _ _).mp w.property⟩

def tip (d : G.Dart) : Star G d.fst := ⟨d.snd, (G.mem_neighborFinset _ _).mpr d.adj⟩

/-- The edge incident to `v` with other endpoint `w`. -/
def starEdge (v : V) (w : Star G v) : G.edgeSet := ⟨(dartAt G v w).edge, (dartAt G v w).edge_mem⟩

@[simp] theorem dartAt_tip (d : G.Dart) : dartAt G d.fst (tip G d) = d := rfl

/-- A transition system: a fixed-point-free involution of the neighbors at every vertex. -/
structure Pairing where
  mate (v : V) : Perm (Star G v)
  twice (v : V) : Function.Involutive (mate v)
  different (v : V) (w : Star G v) : mate v w ≠ w

namespace Pairing

variable {G} (M : Pairing G)

/-- Change partners at the base vertex of `d`. -/
def turn (d : G.Dart) : G.Dart := dartAt G d.fst (M.mate d.fst (tip G d))

@[simp] theorem turn_fst (d : G.Dart) : (M.turn d).fst = d.fst := rfl

@[simp] theorem turn_dartAt (v : V) (w : Star G v) :
    M.turn (dartAt G v w) = dartAt G v (M.mate v w) := rfl

theorem turn_involutive : Function.Involutive M.turn := by
  intro d
  change dartAt G d.fst (M.mate d.fst (M.mate d.fst (tip G d))) = d
  rw [M.twice _ _, dartAt_tip]

theorem turn_ne (d : G.Dart) : M.turn d ≠ d := fun h ↦
  M.different d.fst (tip G d) (Subtype.ext (congrArg (fun e : G.Dart ↦ e.snd) h))

end Pairing

/-- Identify actual incident edges with their other ends in the neighbor finset. -/
def incidentStar [DecidableEq V] (v : V) : G.incidenceSet v ≃ Star G v :=
  (G.incidenceSetEquivNeighborSet v).trans (Equiv.subtypeEquivRight fun w ↦
    (G.mem_neighborSet v w).trans (G.mem_neighborFinset v w).symm)

namespace Pairing

variable {G} (M : Pairing G) [DecidableEq V]

/-- The same pairing, acting on actual unoriented incident edges. -/
def incidentMate (v : V) : Perm (G.incidenceSet v) :=
  (incidentStar G v).trans ((M.mate v).trans (incidentStar G v).symm)

@[simp] theorem incidentStar_mate (v : V) (e : G.incidenceSet v) :
    incidentStar G v (M.incidentMate v e) = M.mate v (incidentStar G v e) := by
  simp [incidentMate]

theorem incidentMate_involutive (v : V) : Function.Involutive (M.incidentMate v) := fun e ↦
  (incidentStar G v).injective (by rw [M.incidentStar_mate, M.incidentStar_mate, M.twice v _])

theorem incidentMate_ne (v : V) (e : G.incidenceSet v) : M.incidentMate v e ≠ e := fun h ↦
  M.different v _ (by simpa only [M.incidentStar_mate] using congrArg (incidentStar G v) h)

end Pairing

/-! ## Respecting the pairing and balancing degrees -/

namespace Orientation

variable {G} (O : Orientation G)

/-- At the base `v`, a neighbor is incoming if the dart *out of* `v` was not chosen. -/
abbrev Incoming (v : V) (w : Star G v) : Prop := O.forward (dartAt G v w) = false

abbrev Outgoing (v : V) (w : Star G v) : Prop := ¬ O.Incoming v w

abbrev InAt (v : V) := {w : Star G v // O.Incoming v w}
abbrev OutAt (v : V) := {w : Star G v // O.Outgoing v w}

theorem incoming_iff_reverse (v : V) (w : Star G v) :
    O.Incoming v w ↔ O.forward (dartAt G v w).symm = true := by
  rw [O.flip_reverse, Bool.not_eq_true']

theorem outgoing_iff_forward (v : V) (w : Star G v) :
    O.Outgoing v w ↔ O.forward (dartAt G v w) = true := by
  simp only [Outgoing, Incoming, Bool.not_eq_false]

theorem incoming_iff_head (v : V) (w : Star G v) :
    O.Incoming v w ↔ (O.orientEdge (starEdge G v w)).snd = v := by
  let d := dartAt G v w
  change O.forward d = false ↔ (O.orientEdge ⟨d.edge, d.edge_mem⟩).snd = d.fst
  rw [O.orientEdge_of_dart]
  cases O.forward d <;> simp [Dart.symm]

theorem outgoing_iff_tail (v : V) (w : Star G v) :
    O.Outgoing v w ↔ (O.orientEdge (starEdge G v w)).fst = v := by
  let d := dartAt G v w
  rw [O.outgoing_iff_forward]
  change O.forward d = true ↔ (O.orientEdge ⟨d.edge, d.edge_mem⟩).fst = d.fst
  rw [O.orientEdge_of_dart]
  cases O.forward d <;> simp [Dart.symm]

def inDegree (v : V) : ℕ := Fintype.card (O.InAt v)
def outDegree (v : V) : ℕ := Fintype.card (O.OutAt v)

theorem inDegree_add_outDegree (v : V) : O.inDegree v + O.outDegree v = G.degree v := by
  unfold inDegree outDegree OutAt Outgoing
  rw [Fintype.card_subtype_compl]
  have h := Fintype.card_subtype_le (O.Incoming v)
  have hc : Fintype.card (Star G v) = G.degree v := Fintype.card_coe _
  change Fintype.card {w : Star G v // O.Incoming v w} +
    (Fintype.card (Star G v) - Fintype.card {w : Star G v // O.Incoming v w}) = _
  omega

/-- Eulerian means balanced at *every* vertex; connectivity is not required. -/
def IsEulerian : Prop := ∀ v, O.inDegree v = O.outDegree v

/-- The orientation flips across each prescribed local pair. -/
def Respects (M : Pairing G) : Prop := ∀ v w,
  O.forward (dartAt G v (M.mate v w)) = !(O.forward (dartAt G v w))

variable {O} {M : Pairing G}

theorem Respects.mate_out_iff_in (h : O.Respects M) (v : V) (w : Star G v) :
    O.Outgoing v (M.mate v w) ↔ O.Incoming v w := by
  rw [O.outgoing_iff_forward, h v w, Bool.not_eq_true']

/-- The local matching itself bijects incoming with outgoing edges. -/
def Respects.inOutEquiv (h : O.Respects M) (v : V) : O.InAt v ≃ O.OutAt v :=
  (M.mate v).subtypeEquiv fun w ↦ (h.mate_out_iff_in v w).symm

theorem Respects.eulerian (h : O.Respects M) : O.IsEulerian :=
  fun v ↦ Fintype.card_congr (h.inOutEquiv v)

theorem Respects.half_degrees (h : O.Respects M) (v : V) :
    O.inDegree v = G.degree v / 2 ∧ O.outDegree v = G.degree v / 2 := by
  have := O.inDegree_add_outDegree v
  have := h.eulerian v
  omega

end Orientation

/-- Simultaneously orient all edges consistently with an arbitrary transition system. -/
theorem exists_orientation_respecting (M : Pairing G) : ∃ O : Orientation G, O.Respects M := by
  obtain ⟨c, hr, ht⟩ := exists_flip_color Dart.symm M.turn Dart.symm_involutive M.turn_involutive
    Dart.symm_ne M.turn_ne
  exact ⟨⟨c, hr⟩, fun v w ↦ ht (dartAt G v w)⟩

/-! ## From local transitions to an edge permutation -/

namespace Orientation

variable {G} (O : Orientation G)

/-- Decompose the edge labels by their tails and outgoing neighbors. -/
def atTails : O.DirectedEdge ≃ Σ v, O.OutAt v where
  toFun e := ⟨e.val.fst, tip G e.val, (O.outgoing_iff_forward _ _).mpr e.property⟩
  invFun p := ⟨dartAt G p.1 p.2.val, (O.outgoing_iff_forward _ _).mp p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decompose the same edge labels by their heads and incoming neighbors. -/
def atHeads : O.DirectedEdge ≃ Σ v, O.InAt v where
  toFun e := ⟨e.val.snd, tip G e.val.symm, (O.incoming_iff_reverse _ _).mpr e.property⟩
  invFun p := ⟨(dartAt G p.1 p.2.val).symm, (O.incoming_iff_reverse _ _).mp p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Any rematching of incoming to outgoing neighbors at each vertex gives a circuit
permutation on directed edge labels. In particular `h.inOutEquiv` uses the initial pairs. -/
def successor (M : ∀ v, O.InAt v ≃ O.OutAt v) : Perm O.DirectedEdge :=
  O.atHeads.trans ((Equiv.sigmaCongrRight M).trans O.atTails.symm)

@[simp] theorem successor_fst (M : ∀ v, O.InAt v ≃ O.OutAt v) (e : O.DirectedEdge) :
    (O.successor M e).val.fst = e.val.snd := rfl

theorem successor_snd (M : ∀ v, O.InAt v ≃ O.OutAt v) (e : O.DirectedEdge) :
    (O.successor M e).val.snd = (M e.val.snd (O.atHeads e).2).val.val := rfl

/-- Compute any total cost of successive transitions by summing the local costs at vertices. -/
theorem sum_successor {A : Type*} [AddCommMonoid A] (M : ∀ v, O.InAt v ≃ O.OutAt v)
    (cost : V → V → V → A) :
    (∑ e : O.DirectedEdge, cost e.val.fst e.val.snd (O.successor M e).val.snd) =
      ∑ v, ∑ w : O.InAt v, cost w.val.val v (M v w).val.val := by
  let f (p : Σ v, O.InAt v) := cost p.2.val.val p.1 (M p.1 p.2).val.val
  exact (O.atHeads.sum_comp f).trans (Fintype.sum_sigma f)

/-- For the initial pairing, one successor step is reversal followed by a local turn. -/
theorem successor_initial {M : Pairing G} (h : O.Respects M) (e : O.DirectedEdge) :
    (O.successor h.inOutEquiv e).val = M.turn e.val.symm := rfl

end Orientation

/-! ## Rows of pairs, in particular the consecutive sorted neighbors -/

/-- Turn row enumerations into a transition system by swapping the `Fin 2` coordinate.
One can supply a different enumeration at every vertex (e.g. sort by an external key). -/
def pairingOfRows {m : V → ℕ} (q : ∀ v, Fin (m v) × Fin 2 ≃ Star G v) : Pairing G where
  mate v := (q v).symm.trans ((Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans (q v))
  twice v w := by
    obtain ⟨⟨i, b⟩, rfl⟩ := (q v).surjective w
    simp
  different v w := by
    obtain ⟨⟨i, b⟩, rfl⟩ := (q v).surjective w
    intro h
    have he : (i, b.rev) = (i, b) := (q v).injective (by simpa using h)
    have hb := congrArg (fun p : Fin (m v) × Fin 2 ↦ p.2.val) he
    change 2 - (b.val + 1) = b.val at hb
    omega

@[simp] theorem pairingOfRows_apply {m : V → ℕ} (q : ∀ v, Fin (m v) × Fin 2 ≃ Star G v)
    (v : V) (i : Fin (m v)) (b : Fin 2) :
    (pairingOfRows G q).mate v (q v (i, b)) = q v (i, b.rev) := by simp [pairingOfRows]

/-- Row predicate in precisely the form `p (q (i,0)) ↔ ¬p (q (i,1))` used for rematching. -/
theorem split_rows {m : V → ℕ} {q : ∀ v, Fin (m v) × Fin 2 ≃ Star G v} {O : Orientation G}
    (h : O.Respects (pairingOfRows G q)) (v : V) (i : Fin (m v)) :
    O.Incoming v (q v (i, 0)) ↔ ¬ O.Incoming v (q v (i, 1)) := by
  simpa only [pairingOfRows_apply, show (0 : Fin 2).rev = 1 by decide, Orientation.Outgoing] using
    (h.mate_out_iff_in v (q v (i, 0))).symm

variable [LinearOrder V] (heven : ∀ v, Even (G.degree v))

/-- Row `i`, side `b`, is the neighbor of rank `2*i+b` in increasing vertex order.
The half-degree may be zero. -/
def neighborPairs (v : V) : Fin (G.degree v / 2) × Fin 2 ≃ Star G v :=
  (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ 2))).trans
    ((G.neighborFinset v).orderIsoOfFin (Nat.two_mul_div_two_of_even (heven v)).symm).toEquiv

theorem neighborPairs_rank (v : V) (i : Fin (G.degree v / 2)) (b : Fin 2) :
    (((G.neighborFinset v).orderIsoOfFin rfl).symm (neighborPairs G heven v (i, b))).val =
      2 * i.val + b.val := by
  let e := (G.neighborFinset v).orderIsoOfFin (Nat.two_mul_div_two_of_even (heven v)).symm
  have h (w : Star G v) :
      (((G.neighborFinset v).orderIsoOfFin rfl).symm w).val = (e.symm w).val :=
    ((G.neighborFinset v).orderIsoOfFin_symm_apply rfl w).trans
      ((G.neighborFinset v).orderIsoOfFin_symm_apply (Nat.two_mul_div_two_of_even (heven v)).symm w).symm
  rw [h]
  simp only [e, neighborPairs, Equiv.trans_apply, RelIso.coe_fn_toEquiv, OrderIso.symm_apply_apply]
  exact Nat.add_comm _ _

/-- The requested fixed-point-free pairing of consecutive neighbors. -/
abbrev sortedPairing : Pairing G := pairingOfRows G (neighborPairs G heven)

/-- Choose either direction on each initial alternating circuit. -/
noncomputable def sortedOrientation : Orientation G :=
  (exists_orientation_respecting G (sortedPairing G heven)).choose

theorem sortedOrientation_respects : (sortedOrientation G heven).Respects (sortedPairing G heven) :=
  (exists_orientation_respecting G (sortedPairing G heven)).choose_spec

theorem sortedOrientation_splits (v : V) (i : Fin (G.degree v / 2)) :
    (sortedOrientation G heven).Incoming v (neighborPairs G heven v (i, 0)) ↔
      ¬ (sortedOrientation G heven).Incoming v (neighborPairs G heven v (i, 1)) :=
  split_rows G (sortedOrientation_respects G heven) v i

theorem sortedOrientation_degrees (v : V) :
    (sortedOrientation G heven).inDegree v = G.degree v / 2 ∧
      (sortedOrientation G heven).outDegree v = G.degree v / 2 :=
  (sortedOrientation_respects G heven).half_degrees v

theorem sortedOrientation_eulerian : (sortedOrientation G heven).IsEulerian :=
  (sortedOrientation_respects G heven).eulerian

/-- Every finite, linearly ordered simple graph of even degrees has an Eulerian orientation
with one incoming and one outgoing edge in each consecutive sorted pair at every vertex. -/
theorem exists_eulerian_orientation : ∃ O : Orientation G, O.IsEulerian ∧
    ∀ (v : V) (i : Fin (G.degree v / 2)),
      O.Incoming v (neighborPairs G heven v (i, 0)) ↔ O.Outgoing v (neighborPairs G heven v (i, 1)) :=
  ⟨sortedOrientation G heven, sortedOrientation_eulerian G heven, sortedOrientation_splits G heven⟩

end Erdos184.WindOrient
