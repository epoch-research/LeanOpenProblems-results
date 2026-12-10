import Submission.DescentSplit

/-!
# Low-descent transitions on even graphs

At each vertex, pair the sorted neighbors consecutively. Dart reversal and swapping
members of a pair are fixed-point-free involutions; their alternating circuits admit
consistent orientations. At each vertex keep the forward pairs and send each backward
pair's arrival to the departure of the next backward pair in increasing cyclic order.
Only the wraparound can be a descending passage.

`Descent184.Transition.initOfEven` and `onePerVertex_initOfEven` supply the raw
successor input to `DescentSplit`. `Descent184.decompose_even_bipartite` exports
an edge partition into at most as many cycle subgraphs as vertices.
-/

namespace Descent184.Init
open SimpleGraph

/-- Two fixed-point-free involutions on a finite type have a common two-coloring:
choose one of the two opposite traversals of every alternating circuit. -/
theorem orient_involutions {A : Type*} [Finite A] (a b : A → A)
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (na : ∀ x, a x ≠ x) (nb : ∀ x, b x ≠ x) :
    ∃ P : A → Prop, (∀ x, P (a x) ↔ ¬ P x) ∧ (∀ x, P (b x) ↔ ¬ P x) := by
  classical
  let p : Equiv.Perm A := (ha.toPerm a).trans (hb.toPerm b)
  have pal (x : A) : p (a (p x)) = a x := by change b (a (a (b (a x)))) = _; rw [ha, hb]
  -- A traversal cannot contain its reverse. Peel one step off each end;
  -- a meeting in the middle would be a fixed point of either `a` or `b`.
  have disj (n : ℕ) (x : A) : (p ^ n) x ≠ a x := by
    induction n using Nat.twoStepInduction generalizing x with
    | zero => simpa using (na x).symm
    | one => rw [pow_one]; exact nb (a x)
    | more n ih _ =>
      intro h
      apply ih (p x)
      apply p.injective
      rwa [pal, ← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ]
  let q := Quotient.mk (Equiv.Perm.SameCycle.setoid p)
  have neq (x : A) : q x ≠ q (a x) := by
    intro h
    have hc : p.SameCycle x (a x) := Quotient.exact h
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    exact disj n x hn
  have step (x : A) : q (p x) = q x := Quotient.sound (Equiv.Perm.SameCycle.rfl.apply_left)
  let : LinearOrder (Quotient (Equiv.Perm.SameCycle.setoid p)) := linearOrderOfSTO WellOrderingRel
  refine ⟨fun x => q x < q (a x), ?_, ?_⟩
  · intro x
    change q (a x) < q (a (a x)) ↔ ¬ q x < q (a x)
    rw [ha, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (neq x).symm⟩
  · intro x
    change q (b x) < q (a (b x)) ↔ ¬ q x < q (a x)
    have e₁ := step (a x)
    change q (b (a (a x))) = _ at e₁
    rw [ha] at e₁
    have e₂ := (step (a (b x))).symm
    change _ = q (b (a (a (b x)))) at e₂
    rw [ha, hb] at e₂
    rw [e₁, e₂, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (neq x).symm⟩

variable {V : Type*} {G : SimpleGraph V}

/-- A coordinate chart for sorted consecutive pairs. Pair `i` uses neighbor
ranks `2*i` and `2*i+1`. Zero pairs at an isolated vertex are allowed. -/
structure SortedPairs (G : SimpleGraph V) [LinearOrder V] where
  count : V → ℕ
  neighbors : ∀ v, Fin (count v * 2) ≃o G.neighborSet v

namespace SortedPairs
variable [LinearOrder V]

/-- Construct the charts from even degrees. -/
def ofEven [G.LocallyFinite] (he : ∀ v, Even (G.degree v)) :
    SortedPairs G where
  count v := G.degree v / 2
  neighbors v := Fintype.orderIsoFinOfCardEq _ (by
    rw [G.card_neighborSet_eq_degree]; obtain ⟨k, hk⟩ := he v; omega)

variable (P : SortedPairs G)

/-- A pair named by its center and its local index. -/
abbrev Slot := Σ v, Fin (P.count v)

private def neighborDarts (G : SimpleGraph V) : (Σ v, G.neighborSet v) ≃ G.Dart where
  toFun p := G.dartOfNeighborSet p.1 p.2
  invFun d := ⟨d.fst, d.snd, d.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinates on *all* darts: `false` labels the smaller member of a pair,
`true` the larger member. The first endpoint is the center of the pair. -/
def darts : P.Slot × Bool ≃ G.Dart :=
  (Equiv.sigmaProdDistrib (fun v => Fin (P.count v)) Bool).trans <|
    (Equiv.sigmaCongrRight fun v =>
      ((Equiv.prodCongr (Equiv.refl (Fin (P.count v))) finTwoEquiv.symm).trans
        finProdFinEquiv).trans (P.neighbors v).toEquiv).trans (neighborDarts G)

@[simp] theorem darts_fst (s : P.Slot) (b : Bool) : (P.darts (s, b)).fst = s.1 := rfl

theorem low_lt_high (s : P.Slot) : (P.darts (s, false)).snd < (P.darts (s, true)).snd := by
  apply (P.neighbors s.1).strictMono
  change 0 + 2 * s.2.val < 1 + 2 * s.2.val
  omega

theorem lt_of_slot_lt {v : V} {i j : Fin (P.count v)} (h : i < j) (b c : Bool) :
    (P.darts (⟨v, i⟩, b)).snd < (P.darts (⟨v, j⟩, c)).snd := by
  apply (P.neighbors v).strictMono
  change (finTwoEquiv.symm b).val + 2 * i.val < (finTwoEquiv.symm c).val + 2 * j.val
  have := (finTwoEquiv.symm b).isLt
  change i.val < j.val at h
  omega

/-- An orientation of the graph together with the outgoing side of each local pair.
At each pair exactly one dart is selected, and the opposite dart across an edge
is selected exactly when the original dart is not. -/
theorem orient [Fintype V] : ∃ (Q : G.Dart → Prop) (side : P.Slot → Bool),
    (∀ d, Q d.symm ↔ ¬ Q d) ∧ (∀ s b, Q (P.darts (s, b)) ↔ b = side s) := by
  classical
  let flip : G.Dart → G.Dart := fun d => P.darts ((P.darts.symm d).1, !(P.darts.symm d).2)
  have hf (s : P.Slot) (b : Bool) : flip (P.darts (s, b)) = P.darts (s, !b) := by simp [flip]
  obtain ⟨Q, hr, hm⟩ := orient_involutions Dart.symm flip Dart.symm_involutive (by
    rintro d; obtain ⟨⟨s, b⟩, rfl⟩ := P.darts.surjective d; simp [hf]) Dart.symm_ne (by
    rintro d; obtain ⟨⟨s, b⟩, rfl⟩ := P.darts.surjective d; cases b <;> simp [hf])
  refine ⟨Q, fun s => decide (Q (P.darts (s, true))), hr, ?_⟩
  intro s b
  have hs : Q (P.darts (s, false)) ↔ ¬ Q (P.darts (s, true)) := by
    simpa only [hf, Bool.not_true] using hm (P.darts (s, true))
  cases b <;> simp [hs]

end SortedPairs

/-- Rotate the marked elements of a finite linear order in increasing order,
fixing all unmarked elements. Also defined on an empty set of marks. -/
def rotateMarked {I : Type*} [LinearOrder I] [Fintype I]
    (p : I → Prop) [DecidablePred p] : Equiv.Perm I :=
  Equiv.Perm.ofSubtype ((Fintype.orderIsoFinOfCardEq (Subtype p) rfl).toEquiv.permCongr
    (finRotate (Fintype.card (Subtype p))))

variable {I : Type*} [LinearOrder I] [Fintype I] (p : I → Prop) [DecidablePred p]

theorem rotateMarked_of_not {x : I} (hx : ¬ p x) : rotateMarked p x = x :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

private theorem unique_wrap {n : ℕ} {i j : Fin n} (hi : finRotate n i ≤ i)
    (hj : finRotate n j ≤ j) : i = j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hi' : i = Fin.last n := by simpa only [← not_lt, lt_finRotate_iff_ne_last, not_not] using hi
    have hj' : j = Fin.last n := by simpa only [← not_lt, lt_finRotate_iff_ne_last, not_not] using hj
    exact hi'.trans hj'.symm

/-- At most one marked index fails to strictly increase under the rotation.
The weak comparison includes the important case of a single marked index. -/
theorem rotateMarked_unique_wrap {x y : I} (hx : p x) (hy : p y)
    (h₁ : rotateMarked p x ≤ x) (h₂ : rotateMarked p y ≤ y) : x = y := by
  let e := Fintype.orderIsoFinOfCardEq (Subtype p) rfl
  have le' {z : I} (hz : p z) (h : rotateMarked p z ≤ z) :
      finRotate _ (e.symm ⟨z, hz⟩) ≤ e.symm ⟨z, hz⟩ := by
    have h' : e (finRotate _ (e.symm ⟨z, hz⟩)) ≤ (⟨z, hz⟩ : Subtype p) := by
      rw [rotateMarked, Equiv.Perm.ofSubtype_apply_of_mem _ hz] at h
      exact h
    simpa only [OrderIso.symm_apply_apply] using e.symm.monotone h'
  exact congrArg Subtype.val (e.symm.injective (unique_wrap (le' hx h₁) (le' hy h₂)))

/-- The selected darts are equivalent to the actual undirected edges. -/
private noncomputable def selectedEdges (Q : G.Dart → Prop) (hr : ∀ d, Q d.symm ↔ ¬ Q d) :
    Subtype Q ≃ G.edgeSet := Equiv.ofBijective (fun d => ⟨d.val.edge, d.val.edge_mem⟩) (by
  classical
  constructor
  · intro a b h
    obtain he | hs := (dart_edge_eq_iff a.val b.val).mp (congrArg Subtype.val h)
    · exact Subtype.ext he
    · exact ((hr b.val).mp (hs ▸ a.prop) b.prop).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
      let d : G.Dart := ⟨(x, y), he⟩
      by_cases h : Q d
      · exact ⟨⟨d, h⟩, rfl⟩
      · exact ⟨⟨d.symm, (hr d).mpr h⟩, Subtype.ext d.edge_symm⟩)

/-- Naming the selected elements of the pairs by their pair index. -/
private def selectedSlots {A J : Type*} (E : J × Bool ≃ A) (Q : A → Prop)
    (side : J → Bool) (hq : ∀ s b, Q (E (s, b)) ↔ b = side s) : J ≃ Subtype Q where
  toFun s := ⟨E (s, side s), (hq _ _).mpr rfl⟩
  invFun d := (E.symm d.val).1
  left_inv s := by simp
  right_inv := by
    rintro ⟨d, hd⟩
    obtain ⟨⟨s, b⟩, rfl⟩ := E.surjective d
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, ← (hq s b).mp hd]

namespace SortedPairs
variable [LinearOrder V] (P : SortedPairs G)

/-- Build a raw transition from an oriented pairing and *any* permutation `ρ v`
of the local pairs at each vertex. An arrival at pair `i` is routed to the departure
at `ρ v i`. `arr` names every incoming edge uniquely; the two formulas specify the
entire transition, including the wraparound passages on the resulting orbits. -/
theorem match_transition (Q : G.Dart → Prop) (side : P.Slot → Bool)
    (hr : ∀ d, Q d.symm ↔ ¬ Q d) (hq : ∀ s b, Q (P.darts (s, b)) ↔ b = side s)
    (ρ : ∀ v, Equiv.Perm (Fin (P.count v))) :
    ∃ (S : Transition G) (arr : P.Slot ≃ G.edgeSet),
      (∀ s, S.dir (arr s) = (P.darts (s, !(side s))).symm) ∧
      (∀ v i, S.dir (S.succ (arr ⟨v, i⟩)) =
        P.darts (⟨v, ρ v i⟩, side ⟨v, ρ v i⟩)) := by
  let D := selectedEdges Q hr
  let dep := selectedSlots P.darts Q side hq
  let rev := P.darts.trans (Dart.symm_involutive.toPerm Dart.symm)
  have ha (s : P.Slot) (b : Bool) : Q (rev (s, b)) ↔ b = !(side s) := by
    change Q (P.darts (s, b)).symm ↔ _
    rw [hr, hq]
    cases b <;> cases side s <;> decide
  let inc := selectedSlots rev Q (fun s => !(side s)) ha
  let arr := inc.trans D
  let out := dep.trans D
  let shift := Equiv.sigmaCongrRight ρ
  let succ := arr.symm.trans (shift.trans out)
  let dir (e : G.edgeSet) := (D.symm e).val
  have hin (s : P.Slot) : dir (arr s) = (P.darts (s, !(side s))).symm := by
    change (D.symm (D (inc s))).val = _
    rw [Equiv.symm_apply_apply]; rfl
  have hout (s : P.Slot) : dir (out s) = P.darts (s, side s) := by
    change (D.symm (D (dep s))).val = _
    rw [Equiv.symm_apply_apply]; rfl
  have hs (s : P.Slot) : succ (arr s) = out (shift s) := by
    simp only [succ, Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ⟨⟨dir, fun e => congrArg Subtype.val (D.apply_symm_apply e), succ, ?_⟩, arr, hin, ?_⟩
  · intro e
    obtain ⟨s, rfl⟩ := arr.surjective e
    rw [hin, hs, hout]; rfl
  · intro v i
    change dir (succ (arr ⟨v, i⟩)) = _
    rw [hs, hout]; rfl

/-- Keep the forward pairs; send a backward pair to the next backward pair
at the same vertex in cyclic increasing order. -/
def nextBackward (side : P.Slot → Bool) (v : V) : Equiv.Perm (Fin (P.count v)) :=
  rotateMarked (fun i => side ⟨v, i⟩ = false)

/-- Certificate for *any* transition realizing `nextBackward`. Use this with
`match_transition` to retain the matching equations along with `OnePerVertex`.
Only the last reversed pair at a given center can be descending. -/
theorem onePerVertex_of_match (side : P.Slot → Bool) {S : Transition G} (arr : P.Slot ≃ G.edgeSet)
    (hin : ∀ s, S.dir (arr s) = (P.darts (s, !(side s))).symm)
    (hout : ∀ v i, let j := P.nextBackward side v i
      S.dir (S.succ (arr ⟨v, i⟩)) = P.darts (⟨v, j⟩, side ⟨v, j⟩)) : S.OnePerVertex := by
  let bad (v : V) (i : Fin (P.count v)) := side ⟨v, i⟩ = false
  let ρ := P.nextBackward side
  have desc {v : V} (i : Fin (P.count v))
      (h : (P.darts (⟨v, ρ v i⟩, side ⟨v, ρ v i⟩)).snd <
        (P.darts (⟨v, i⟩, !(side ⟨v, i⟩))).snd) : bad v i ∧ ρ v i ≤ i := by
    constructor
    · by_contra hn
      have hs : side ⟨v, i⟩ = true := by simpa [bad] using hn
      have hf : ρ v i = i := rotateMarked_of_not _ hn
      rw [hf, hs] at h
      exact (not_lt_of_gt (P.low_lt_high ⟨v, i⟩)) h
    · exact le_of_not_gt fun hi => (not_lt_of_gt (P.lt_of_slot_lt hi _ _)) h
  intro e he f hf hc
  obtain ⟨⟨v, i⟩, rfl⟩ := arr.surjective e
  obtain ⟨⟨w, j⟩, rfl⟩ := arr.surjective f
  change (S.dir (arr ⟨v, i⟩)).snd = (S.dir (arr ⟨w, j⟩)).snd at hc
  simp only [hin] at hc
  change v = w at hc
  subst w
  simp only [Set.mem_ofPred_eq, hout, hin] at he hf
  obtain ⟨bi, hi⟩ := desc i he
  obtain ⟨bj, hj⟩ := desc j hf
  rw [rotateMarked_unique_wrap (bad v) bi bj hi hj]

/-- Every orientation compatible with the sorted pairing admits a low-descent
rerouting without changing any edge direction. -/
theorem reroute (Q : G.Dart → Prop) (side : P.Slot → Bool)
    (hr : ∀ d, Q d.symm ↔ ¬ Q d) (hq : ∀ s b, Q (P.darts (s, b)) ↔ b = side s) :
    ∃ S : Transition G, S.OnePerVertex ∧ ∀ e, Q (S.dir e) := by
  obtain ⟨S, arr, hin, hout⟩ := P.match_transition Q side hr hq (P.nextBackward side)
  refine ⟨S, P.onePerVertex_of_match side arr hin hout, ?_⟩
  intro e
  obtain ⟨s, rfl⟩ := arr.surjective e
  rw [hin, hr, hq]; cases side s <;> decide

end SortedPairs

/-- Regularity is independent of the enumeration used to compute degrees. This
also allows using a subgraph's cycle certificate in a predicate defined for an
abstract graph on a finite vertex type. -/
theorem regular_congr {A : Type*} (J : SimpleGraph A) {f g : J.LocallyFinite} {k : ℕ}
    (h : @IsRegularOfDegree _ J f k) : @IsRegularOfDegree _ J g k := by
  rwa [Subsingleton.elim g f]

end Descent184.Init

namespace Descent184.Transition
open SimpleGraph Init
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)

/-- Every even finite simple graph admits low-descent transitions, for the given
vertex order, with no connectedness or positive-degree assumptions. -/
theorem exists_one_per_vertex_of_even [G.LocallyFinite] (he : ∀ v, Even (G.degree v)) :
    ∃ S : Transition G, S.OnePerVertex := by
  let P := SortedPairs.ofEven he
  obtain ⟨Q, side, hr, hq⟩ := P.orient
  obtain ⟨S, hS, _⟩ := P.reroute Q side hr hq
  exact ⟨S, hS⟩

variable [G.LocallyFinite]

/-- A chosen initializer, for use as a starting transition in further arguments. -/
noncomputable def initOfEven (he : ∀ v, Even (G.degree v)) : Transition G :=
  (exists_one_per_vertex_of_even G he).choose

theorem onePerVertex_initOfEven (he : ∀ v, Even (G.degree v)) : (initOfEven G he).OnePerVertex :=
  (exists_one_per_vertex_of_even G he).choose_spec

open scoped Classical in
/-- The initializer and split certificate for a bipartite even graph. The count
bound includes the number of initial orbits on the left. -/
theorem initOfEven_decompose_bipartite [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (he : ∀ v, Even (G.degree v)) (hb : G.IsBipartite) :
    let S := initOfEven G he
    ∃ s C, System.Splits s S.asSystem C ∧ System.Simple C ∧ G.IsDecomposition (System.subgraphs C) ∧
      (∀ H ∈ System.subgraphs C, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      (System.subgraphs C).card + S.succ.cycleFactorsFinset.card ≤ Fintype.card V := by
  obtain ⟨s, C, h, hs, hp, hr, hk⟩ :=
    (initOfEven G he).decompose_subgraphs_of_one_per_vertex (onePerVertex_initOfEven G he)
  refine ⟨s, C, h, hs, hp, fun H hH => ⟨(hr H hH).1, regular_congr H.coe (hr H hH).2⟩, ?_⟩
  simpa only [System.badCount_eq_zero_of_two_colorable hb, Nat.add_zero] using hk

end Descent184.Transition

namespace Descent184
open SimpleGraph

open scoped Classical in
/-- Every finite even bipartite simple graph is the edge-disjoint union of at
most `|V|` simple cycles. Connectedness and 2-regularity refer to each subgraph
on its *own* vertices. No vertex order, orientation or initial tours are inputs. -/
theorem decompose_even_bipartite {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (he : ∀ v, Even (G.degree v)) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition D ∧ D.card ≤ Fintype.card V := by
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨_, C, _, _, hp, hr, hk⟩ := Transition.initOfEven_decompose_bipartite G he hb
  exact ⟨System.subgraphs C, hr, hp, (Nat.le_add_right _ _).trans hk⟩

end Descent184
