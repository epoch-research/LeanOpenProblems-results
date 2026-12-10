import FormalConjecturesUtil

/-!
# Orienting even graphs with few decreasing transitions

We group the sorted neighbors of each vertex into consecutive pairs. Reversing a dart
and switching the two darts in a local pair are fixed-point-free involutions. Their
alternating circuits admit a consistent orientation. We then match each incoming dart
to the outgoing dart of the *next* pair around the same vertex.
-/

namespace Erdos184

open scoped Classical
open SimpleGraph Equiv

/-- The union of two fixed-point-free matchings can be two-colored: the orbits of
`s ∘ r` occur in distinct opposite pairs, and we choose one of each such pair. -/
private theorem alternating_sign {α : Type*} [Finite α] (r s : α → α)
    (hr : Function.Involutive r) (hs : Function.Involutive s)
    (hr' : ∀ x, r x ≠ x) (hs' : ∀ x, s x ≠ x) :
    ∃ C : α → Prop, (∀ x, C (r x) ↔ ¬ C x) ∧ (∀ x, C (s x) ↔ ¬ C x) := by
  classical
  let T : Perm α := (hr.toPerm r).trans (hs.toPerm s)
  have step (x : α) : T x = s (r x) := rfl
  have back (x : α) : T (r (T x)) = r x := by rw [step (r _), hr, step, hs]
  have noReverse (n : ℕ) (x : α) : (T ^ n) x ≠ r x := by
    induction n using Nat.twoStepInduction generalizing x with
    | zero => simpa using (hr' x).symm
    | one => simpa only [pow_one, step] using hs' (r x)
    | more n ih _ =>
      intro h
      apply ih (T x)
      apply T.injective
      rw [back, ← h, pow_succ', Perm.mul_apply, pow_succ, Perm.mul_apply]
  let Q := Quotient (Perm.SameCycle.setoid T)
  let q : α → Q := Quotient.mk _
  have qne (x : α) : q x ≠ q (r x) := by
    intro h
    have h' : T.SameCycle x (r x) := Quotient.exact h
    obtain ⟨n, hn⟩ := h'.exists_nat_pow_eq
    exact noReverse n x hn
  have qstep (x : α) : q (T x) = q x :=
    Quotient.sound ((Perm.SameCycle.refl T x).apply_left)
  have qback (x : α) : q (r (T x)) = q (r x) := by
    rw [← qstep (r (T x)), back]
  let : LinearOrder Q := linearOrderOfSTO WellOrderingRel
  let C (x : α) := q x < q (r x)
  have hCr (x : α) : C (r x) ↔ ¬ C x := by
    change q (r x) < q (r (r x)) ↔ ¬ q x < q (r x)
    rw [hr, not_lt, lt_iff_le_and_ne]
    simp [(qne x).symm]
  have hCT (x : α) : C (T x) ↔ C x := by simp only [C, qstep, qback]
  refine ⟨C, hCr, fun x => ?_⟩
  simpa only [step, hr x] using (hCT (r x)).trans (hCr x)

/-- The bit is the *low* digit of the index, so that the resulting pairs are consecutive. -/
private def blockIndex (n : ℕ) : Fin n × Bool ≃ Fin (n * 2) :=
  ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

private theorem blockIndex_lt {n : ℕ} {i j : Fin n} (h : i < j) (b c : Bool) :
    blockIndex n (i, b) < blockIndex n (j, c) := by
  change (finTwoEquiv.symm b).val + 2 * i.val < (finTwoEquiv.symm c).val + 2 * j.val
  have hb := (finTwoEquiv.symm b).isLt
  change i.val < j.val at h
  omega

private theorem neighbor_blocks {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : ∀ v, Even (G.degree v)) :
    ∃ (m : V → ℕ) (neighbors : ∀ v, Fin (m v) × Bool ≃ G.neighborSet v),
      ∀ v (i j : Fin (m v)), i < j → ∀ b c,
        (neighbors v (i, b)).val < (neighbors v (j, c)).val := by
  classical
  choose m hm using hG
  have hcard (v : V) : Fintype.card (G.neighborSet v) = m v * 2 := by
    rw [G.card_neighborSet_eq_degree, hm v, Nat.mul_two]
  let sorted (v : V) := Fintype.orderIsoFinOfCardEq (G.neighborSet v) (hcard v)
  refine ⟨m, fun v => (blockIndex (m v)).trans (sorted v).toEquiv, ?_⟩
  intro v i j hij b c
  exact (sorted v).strictMono (blockIndex_lt hij b c)

/-- Half-edges labeled by a vertex, a block at that vertex, and a bit within the block. -/
private def labelDarts {V : Type*} (G : SimpleGraph V) (m : V → ℕ)
    (neighbors : ∀ v, Fin (m v) × Bool ≃ G.neighborSet v) :
    ((Σ v, Fin (m v)) × Bool) ≃ G.Dart where
  toFun := fun ⟨⟨v, i⟩, b⟩ => G.dartOfNeighborSet v (neighbors v (i, b))
  invFun d :=
    let t := (neighbors d.fst).symm ⟨d.snd, d.adj⟩
    (⟨d.fst, t.1⟩, t.2)
  left_inv := by
    rintro ⟨⟨v, i⟩, b⟩
    change ((⟨v, ((neighbors v).symm (neighbors v (i, b))).1⟩ : Σ v, Fin (m v)),
      ((neighbors v).symm (neighbors v (i, b))).2) = _
    simp
  right_inv := by
    rintro ⟨⟨v, w⟩, h⟩
    apply Dart.ext
    change (v, ((neighbors v) ((neighbors v).symm ⟨w, h⟩)).val) = (v, w)
    simp

/-- Exactly one dart is selected in every local pair and in every pair of reverse darts. -/
private theorem choose_darts {V K : Type*} [Fintype V] (G : SimpleGraph V)
    (f : K × Bool ≃ G.Dart) :
    ∃ (C : G.Dart → Prop) (tag : K → Bool),
      (∀ d, C d.symm ↔ ¬ C d) ∧ ∀ k b, C (f (k, b)) ↔ b = tag k := by
  classical
  let flip (x : K × Bool) := (x.1, !x.2)
  have flip_flip (x : K × Bool) : flip (flip x) = x := by simp [flip]
  have flip_ne (x : K × Bool) : flip x ≠ x := by
    intro h
    have := congrArg Prod.snd h
    cases x with | mk k b => cases b <;> contradiction
  let switch (d : G.Dart) := f (flip (f.symm d))
  have switch_switch : Function.Involutive switch := by
    intro d
    simp [switch, flip_flip]
  have switch_ne (d : G.Dart) : switch d ≠ d := by
    rintro h
    apply flip_ne (f.symm d)
    simpa [switch] using congrArg f.symm h
  obtain ⟨C, hr, hs⟩ := alternating_sign Dart.symm switch Dart.symm_involutive
    switch_switch Dart.symm_ne switch_ne
  have hpair (k : K) : C (f (k, false)) ↔ ¬ C (f (k, true)) := by
    simpa [switch, flip] using hs (f (k, true))
  refine ⟨C, fun k => decide (C (f (k, true))), hr, ?_⟩
  intro k b
  cases b <;> simp [hpair]

/-- Restrict a two-slot parametrization to its one selected slot per block. -/
private def selectedEquiv {K α : Type*} (f : K × Bool ≃ α) (C : α → Prop)
    (tag : K → Bool) (h : ∀ k b, C (f (k, b)) ↔ b = tag k) : K ≃ {a // C a} where
  toFun k := ⟨f (k, tag k), (h _ _).2 rfl⟩
  invFun a := (f.symm a.val).1
  left_inv k := by simp
  right_inv := by
    rintro ⟨a, ha⟩
    obtain ⟨⟨k, b⟩, rfl⟩ := f.surjective a
    obtain rfl := (h k b).1 ha
    apply Subtype.ext
    simp

private theorem lt_rotate_of_not_last {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
    i < finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, hk⟩ := i
    have hkn : k < n := Nat.lt_of_succ_lt_succ h
    rw [finRotate_of_lt hkn]
    exact Nat.lt_succ_self _

/-- When we have indexed the incoming and outgoing edges by local blocks, rotate
the block index cyclically. There can be a descent only on the last block at a vertex. -/
private theorem rotate_blocks {V : Type*} [Fintype V] [LinearOrder V]
    (E : Finset (V × V)) (m : V → ℕ)
    (arrive depart : (Σ v, Fin (m v)) ≃ ↥E)
    (ha : ∀ v i, (arrive ⟨v, i⟩).val.2 = v)
    (hd : ∀ v i, (depart ⟨v, i⟩).val.1 = v)
    (hord : ∀ v (i j : Fin (m v)), i < j →
      (arrive ⟨v, i⟩).val.1 < (depart ⟨v, j⟩).val.2) :
    ∃ p : Equiv.Perm ↥E, (∀ e : E, (p e).val.1 = e.val.2) ∧
      (Finset.univ.filter (fun e : E => (p e).val.2 < e.val.1)).card ≤ Fintype.card V := by
  let shift := Equiv.sigmaCongrRight (fun v => finRotate (m v))
  let p := arrive.symm.trans (shift.trans depart)
  have turn (v : V) (i : Fin (m v)) : p (arrive ⟨v, i⟩) = depart ⟨v, finRotate (m v) i⟩ := by
    simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨p, ?_, ?_⟩
  · intro e
    obtain ⟨⟨v, i⟩, rfl⟩ := arrive.surjective e
    rw [turn, hd, ha]
  · let bad := Finset.univ.filter (fun e : E => (p e).val.2 < e.val.1)
    have last (v : V) (i : Fin (m v)) (h : arrive ⟨v, i⟩ ∈ bad) : i.val + 1 = m v := by
      have hdec := (Finset.mem_filter.mp h).2
      rw [turn] at hdec
      by_contra hn
      have hi := i.isLt
      exact (hord v i _ (lt_rotate_of_not_last i (by omega))).not_gt hdec
    change bad.card ≤ Fintype.card V
    rw [← Finset.card_univ (α := V)]
    apply Finset.card_le_card_of_injOn (fun e : E => e.val.2) (fun _ _ => Finset.mem_univ _)
    intro e he e' he' heq
    obtain ⟨⟨v, i⟩, rfl⟩ := arrive.surjective e
    obtain ⟨⟨w, j⟩, rfl⟩ := arrive.surjective e'
    change (arrive ⟨v, i⟩).val.2 = (arrive ⟨w, j⟩).val.2 at heq
    rw [ha, ha] at heq
    subst w
    have hi := last v i he
    have hj := last v j he'
    have hij : i = j := Fin.ext (by omega)
    rw [hij]

/-- Orient every edge of an even-degree finite graph and permute the oriented edges
by transitions at their common endpoint, with at most one descent per vertex in total. -/
theorem even_oriented_transitions {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (hG : ∀ v, Even (G.degree v)) :
    ∃ E : Finset (V × V),
      (∀ e ∈ E, G.Adj e.1 e.2) ∧
      (∀ u v, (u, v) ∈ E → (v, u) ∉ E) ∧
      (∀ u v, G.Adj u v → (u, v) ∈ E ∨ (v, u) ∈ E) ∧
      ∃ p : Equiv.Perm ↥E, (∀ e : E, (p e).val.1 = e.val.2) ∧
        (Finset.univ.filter (fun e : E => (p e).val.2 < e.val.1)).card ≤ Fintype.card V := by
  classical
  obtain ⟨m, neighbors, hsort⟩ := neighbor_blocks G hG
  let K := Σ v, Fin (m v)
  let f : K × Bool ≃ G.Dart := labelDarts G m neighbors
  obtain ⟨C, tag, hr, htag⟩ := choose_darts G f
  let E := Finset.univ.filter (fun z : V × V => ∃ h : G.Adj z.1 z.2, C ⟨z, h⟩)
  have memE (z : V × V) : z ∈ E ↔ ∃ h : G.Adj z.1 z.2, C ⟨z, h⟩ := by simp [E]
  refine ⟨E, fun e he => ((memE e).1 he).choose, ?_, ?_, ?_⟩
  · intro u v huv hvu
    obtain ⟨h, hc⟩ := (memE _).1 huv
    exact (hr ⟨(u, v), h⟩).1 ((memE _).1 hvu).choose_spec hc
  · intro u v h
    let d : G.Dart := ⟨(u, v), h⟩
    by_cases hc : C d
    · exact Or.inl ((memE _).2 ⟨h, hc⟩)
    · exact Or.inr ((memE _).2 ⟨h.symm, (hr d).2 hc⟩)
  · let pack : {d : G.Dart // C d} ≃ ↥E := {
      toFun := fun d => ⟨d.val.toProd, (memE _).2 ⟨d.val.adj, d.property⟩⟩
      invFun := fun e => ⟨⟨e.val, ((memE _).1 e.property).choose⟩, ((memE _).1 e.property).choose_spec⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let rev : Equiv.Perm G.Dart := Dart.symm_involutive.toPerm Dart.symm
    have htag' (k : K) (b : Bool) : C ((f.trans rev) (k, b)) ↔ b = !(tag k) :=
      (hr _).trans ((not_congr (htag k b)).trans Bool.eq_not.symm)
    let depart := (selectedEquiv f C tag htag).trans pack
    let arrive := (selectedEquiv (f.trans rev) C (fun k => !(tag k)) htag').trans pack
    apply rotate_blocks E m arrive depart (fun _ _ => rfl) (fun _ _ => rfl)
    intro v i j hij
    exact hsort v i j hij _ _

end Erdos184
