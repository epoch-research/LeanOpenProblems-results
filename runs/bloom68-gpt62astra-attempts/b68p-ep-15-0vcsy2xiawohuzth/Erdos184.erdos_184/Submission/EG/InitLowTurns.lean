import Submission.EG.Base

/-! # An initial orientation and transition permutation with few turns

Pair consecutive neighbors at each vertex. Edge reversal and pair exchange are two
fixed-point-free involutions on darts. Their alternating orbits let us orient the edges so
that each pair has an incoming and an outgoing dart. We can then connect each incoming dart
to the outgoing dart of the *next* pair in sorted order.
-/

namespace Research184
open SimpleGraph Equiv
open scoped Classical

namespace InitLowTurns

/-- Two perfect matchings on a finite set have a common two-coloring: each involution
exchanges the colors. The two orbits of `r * s` that contain `x` and `r x` are distinct. -/
theorem alternating_colors {A : Type*} [Finite A] (r s : Perm A)
    (rr : ∀ x, r (r x) = x) (ss : ∀ x, s (s x) = x)
    (hr : ∀ x, r x ≠ x) (hs : ∀ x, s x ≠ x) :
    ∃ P : A → Prop, (∀ x, P (r x) ↔ ¬P x) ∧ (∀ x, P (s x) ↔ ¬P x) := by
  classical
  let t := r * s
  -- A putative (n+2)-step witness for `x` gives an n-step witness for `t x`.
  have noPow (n : ℕ) (x : A) : (t ^ n) x ≠ r x := by
    induction n using Nat.twoStepInduction generalizing x with
    | zero => simpa using (hr x).symm
    | one => simpa [t] using fun h : r (s x) = r x => hs x (r.injective h)
    | more n ih _ =>
      intro h
      apply ih (t x)
      apply t.injective
      calc t ((t ^ n) (t x)) = (t ^ (n + 2)) x := by
             rw [pow_succ' t (n + 1), pow_succ t n]
             rfl
           _ = r x := h
           _ = t (r (t x)) := by simp [t, rr, ss]
  let Q := Quotient (Perm.SameCycle.setoid t)
  let c : A → Q := Quotient.mk _
  have sep (x : A) : c x ≠ c (r x) := by
    intro h
    have rel : t.SameCycle x (r x) := Quotient.exact h
    obtain ⟨n, hn⟩ := rel.exists_nat_pow_eq
    exact noPow n x hn
  have step (x : A) : c (t x) = c x := Quotient.sound (Perm.SameCycle.rfl.apply_left)
  have other (x : A) : c (s x) = c (r x) := by simpa [t, ss] using (step (s x)).symm
  let : LinearOrder Q := linearOrderOfSTO WellOrderingRel
  have dual (x : A) : c (r x) < c x ↔ ¬ c x < c (r x) := by
    rw [not_lt, lt_iff_le_and_ne, and_iff_left (sep x).symm]
  refine ⟨fun x => c x < c (r x), ?_, ?_⟩
  · intro x
    simpa only [rr] using dual x
  · intro x
    change c (s x) < c (t x) ↔ _
    rw [other, step]
    exact dual x

/-- The selected darts, one from each pair of opposite darts, enumerate the edges. -/
private noncomputable def edgeEquiv {V : Type*} {G : SimpleGraph V}
    (P : G.Dart → Prop) (hr : ∀ d : G.Dart, P d.symm ↔ ¬P d) :
    {d // P d} ≃ G.edgeSet :=
  Equiv.ofBijective (fun d => ⟨d.val.edge, d.val.edge_mem⟩) (by
    constructor
    · intro d f h
      rcases (dart_edge_eq_iff d.val f.val).mp (congrArg Subtype.val h) with h' | h'
      · exact Subtype.ext h'
      · exact ((hr f.val).mp (h' ▸ d.property) f.property).elim
    · rintro ⟨e, he⟩
      obtain ⟨v, w⟩ := e
      let d : G.Dart := ⟨(v, w), he⟩
      by_cases hp : P d
      · exact ⟨⟨d, hp⟩, rfl⟩
      · exact ⟨⟨d.symm, (hr d).mpr hp⟩, Subtype.ext (Dart.edge_symm d)⟩)

/-- If exactly the bit `side i` is selected in each pair, the pairs index the selected objects. -/
private def sideEquiv {I A : Type*} (slot : I × Bool ≃ A) (P : A → Prop) (side : I → Bool)
    (hp : ∀ i b, P (slot (i, b)) ↔ b = side i) : I ≃ {x // P x} where
  toFun i := ⟨slot (i, side i), (hp _ _).mpr rfl⟩
  invFun x := (slot.symm x.val).1
  left_inv i := by simp
  right_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨⟨i, b⟩, rfl⟩ := slot.surjective x
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply]
    rw [(hp i b).mp hx]

/-- Orient edges with an incoming and an outgoing dart in every prescribed pair of darts.
The equivalences index the outgoing and incoming edges by their respective pairs. -/
theorem orient_pairs {V I : Type*} [Fintype V] {G : SimpleGraph V} (slot : I × Bool ≃ G.Dart) :
    ∃ (o : Orientation G) (side : I → Bool) (outEdge inEdge : I ≃ G.edgeSet),
      (∀ i, o.src (outEdge i) = (slot (i, side i)).fst ∧
            o.dst (outEdge i) = (slot (i, side i)).snd) ∧
      (∀ i, o.dst (inEdge i) = (slot (i, !side i)).fst ∧
            o.src (inEdge i) = (slot (i, !side i)).snd) := by
  classical
  let rev : Perm G.Dart := Dart.symm_involutive.toPerm Dart.symm
  let flip : Perm (I × Bool) := (Equiv.refl I).prodCongr Equiv.boolNot
  let mate := (slot.symm.trans flip).trans slot
  have mate_slot (i : I) (b : Bool) : mate (slot (i, b)) = slot (i, !b) := by simp [mate, flip]
  have hm (d : G.Dart) : mate (mate d) = d := by
    obtain ⟨⟨i, b⟩, rfl⟩ := slot.surjective d
    simp only [mate_slot, Bool.not_not]
  have hn (d : G.Dart) : mate d ≠ d := by
    obtain ⟨⟨i, b⟩, rfl⟩ := slot.surjective d
    intro he
    rw [mate_slot] at he
    have he' : (!b) = b := congrArg Prod.snd (slot.injective he)
    cases b <;> contradiction
  obtain ⟨P, hr, hm'⟩ := alternating_colors rev mate Dart.symm_symm hm Dart.symm_ne hn
  change ∀ d, P d.symm ↔ ¬P d at hr
  have alt (i : I) (b : Bool) : P (slot (i, !b)) ↔ ¬P (slot (i, b)) := by
    rw [← mate_slot, hm']
  let side (i : I) : Bool := if P (slot (i, true)) then true else false
  have hp (i : I) (b : Bool) : P (slot (i, b)) ↔ b = side i := by
    have hf : P (slot (i, false)) ↔ ¬P (slot (i, true)) := alt i true
    cases b <;> by_cases h : P (slot (i, true)) <;> simp [side, hf, h]
  let back := slot.trans rev
  have hb (i : I) (b : Bool) : P (back (i, b)) ↔ b = !side i := by
    change P (slot (i, b)).symm ↔ _
    rw [hr, hp]
    cases b <;> cases side i <;> decide
  let E := edgeEquiv P hr
  let o : Orientation G := {
    src := fun e => (E.symm e).val.fst
    dst := fun e => (E.symm e).val.snd
    edge_eq := fun e => congrArg Subtype.val (E.apply_symm_apply e) }
  let outRep := sideEquiv slot P side hp
  let inRep := sideEquiv back P (fun i => !side i) hb
  refine ⟨o, side, outRep.trans E, inRep.trans E, ?_, ?_⟩
  · intro i
    simp only [o, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  · intro i
    simp only [o, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩

/-- Packing a pair number and a bit as consecutive slots `2*i, 2*i+1`. -/
private def slotNumber (m : ℕ) : Fin m × Bool ≃ Fin (m * 2) :=
  ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

private noncomputable def incidentEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Σ v, ↥(G.neighborFinset v)) ≃ G.Dart where
  toFun p := ⟨(p.1, p.2.val), (G.mem_neighborFinset _ _).mp p.2.property⟩
  invFun d := ⟨d.fst, d.snd, (G.mem_neighborFinset _ _).mpr d.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In the local pairing, *both* neighbors of a lower-indexed pair are smaller than
both neighbors of a higher-indexed pair. -/
theorem ordered_slots {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (k : V → ℕ) (hk : ∀ v, G.degree v = k v * 2) :
    ∃ slot : (Σ v, Fin (k v)) × Bool ≃ G.Dart,
      (∀ p b, (slot (p, b)).fst = p.1) ∧
      ∀ v (i j : Fin (k v)) (b c : Bool), i < j →
        (slot (⟨v, i⟩, b)).snd < (slot (⟨v, j⟩, c)).snd := by
  let ord (v : V) := (G.neighborFinset v).orderIsoOfFin (hk v)
  let localSlots (v : V) := (slotNumber (k v)).trans (ord v).toEquiv
  let slot := ((Equiv.sigmaProdDistrib (fun v => Fin (k v)) Bool).trans
    (Equiv.sigmaCongrRight localSlots)).trans (incidentEquiv G)
  refine ⟨slot, fun _ _ => rfl, ?_⟩
  intro v i j b c hij
  apply (ord v).strictMono
  change (finTwoEquiv.symm b).val + 2 * i.val < (finTwoEquiv.symm c).val + 2 * j.val
  have hb := (finTwoEquiv.symm b).isLt
  omega

/-- Only one index per fiber can wrap around under rotation (also for fibers of size 0 or 1). -/
private theorem wrap_unique {n : ℕ} (i j : Fin n)
    (hi : ¬i < finRotate n i) (hj : ¬j < finRotate n j) : i = j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [lt_finRotate_iff_ne_last, not_not] at hi hj
    exact hi.trans hj.symm

end InitLowTurns

/-- An even-degree graph admits compatible transitions with at most one nonascending
second-neighbor comparison per vertex. -/
theorem low_turns {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (h : ∀ v, Even (G.degree v)) :
    ∃ (o : Orientation G) (π : Equiv.Perm G.edgeSet),
      Compat o.src o.dst π ∧ turns o.src o.dst π ≤ Fintype.card V := by
  classical
  choose k hk using h
  obtain ⟨slot, base, ordered⟩ := InitLowTurns.ordered_slots G k
    (fun v => by simpa [Nat.mul_two] using hk v)
  obtain ⟨o, side, outEdge, inEdge, hout, hin⟩ := InitLowTurns.orient_pairs slot
  let rot : Perm (Σ v, Fin (k v)) := Equiv.sigmaCongrRight fun v => finRotate (k v)
  let π := (inEdge.symm.trans rot).trans outEdge
  have step (q) : π (inEdge q) = outEdge (rot q) := by simp [π]
  have compat : Compat o.src o.dst π := by
    intro e
    obtain ⟨q, rfl⟩ := inEdge.surjective e
    calc o.src (π (inEdge q)) = (rot q).1 := by rw [step, (hout _).1, base]
         _ = q.1 := rfl
         _ = o.dst (inEdge q) := by rw [(hin _).1, base]
  have wrap (v : V) (i : Fin (k v))
      (ht : o.dst (π (inEdge ⟨v, i⟩)) ≤ o.src (inEdge ⟨v, i⟩)) : ¬i < finRotate (k v) i := by
    rw [step, (hout _).2, (hin _).2] at ht
    exact fun hi => ht.not_gt (ordered v i (finRotate _ i) _ _ hi)
  refine ⟨o, π, compat, ?_⟩
  rw [turns, ← Finset.card_univ]
  -- Map each counted turn to the vertex of its incoming pair.
  apply Finset.card_le_card_of_injOn (fun e => (inEdge.symm e).1) (fun _ _ => Finset.mem_univ _)
  intro e he f hf hef
  obtain ⟨⟨v, i⟩, rfl⟩ := inEdge.surjective e
  obtain ⟨⟨w, j⟩, rfl⟩ := inEdge.surjective f
  simp only [Equiv.symm_apply_apply] at hef
  subst w
  have hij := InitLowTurns.wrap_unique i j (wrap v i (Finset.mem_filter.mp he).2)
    (wrap v j (Finset.mem_filter.mp hf).2)
  rw [hij]

end Research184
