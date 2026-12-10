import Submission.GraphAux.OrbitSplit
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A low-descent starting tour

At each vertex of an even graph, group consecutive neighbors in pairs. Reversal of an edge and
switching the side of a pair are fixed-point-free involutions of the darts. Choose one of the two
orientations of each alternating circuit. Then both outgoing and incoming incidences are indexed
by the pairs. Route the arrival at pair `i` to the departure at pair `i + 1`, cyclically. Only an
arrival at the last pair of a vertex can be a skip-one descent.
-/

namespace Erdos184.StartTour

open Equiv SimpleGraph OrbitSplit
open scoped Classical

/-- Two fixed-point-free involutions admit a common two-coloring: each involution interchanges
colors. The cycles of `m ∘ r` come in distinct pairs, interchanged by `r`. -/
private theorem alternating_coloring {D : Type*} [Finite D] (r m : D → D)
    (hr : Function.Involutive r) (hm : Function.Involutive m)
    (hrf : ∀ x, r x ≠ x) (hmf : ∀ x, m x ≠ x) :
    ∃ P : D → Prop, (∀ x, P (r x) ↔ ¬ P x) ∧ (∀ x, P (m x) ↔ ¬ P x) := by
  classical
  let τ := (hr.toPerm r).trans (hm.toPerm m)
  have undo (x : D) : τ (r (τ x)) = r x := by
    change m (r (r (m (r x)))) = r x
    rw [hr, hm]
  -- If τ^(n+2) x = r x, then τ^n (τ x) = r (τ x). The two base cases would
  -- be fixed points of r and m, respectively.
  have apart (n : ℕ) : ∀ x, (τ ^ n) x ≠ r x := by
    induction n using Nat.twoStepInduction with
    | zero => exact fun x => by simpa only [pow_zero, Perm.one_apply] using (hrf x).symm
    | one =>
      intro x
      rw [pow_one]
      exact hmf (r x)
    | more n ih _ =>
      intro x h
      apply ih (τ x)
      apply τ.injective
      rw [undo]
      simpa only [pow_succ' τ (n + 1), pow_succ τ n, Perm.mul_apply] using h
  have disjoint (x : D) : orbit τ x ≠ orbit τ (r x) := by
    intro h
    obtain ⟨n, hn⟩ := (orbit_eq_iff.mp h).exists_nat_pow_eq
    exact apart n x hn
  have reverse_step (x : D) : orbit τ (r (τ x)) = orbit τ (r x) := by
    rw [← orbit_apply τ (r (τ x)), undo]
  obtain ⟨N, ⟨rank⟩⟩ := Finite.exists_equiv_fin (Orbit τ)
  let P (x : D) := rank (orbit τ x) < rank (orbit τ (r x))
  have flip (x : D) : P (r x) ↔ ¬ P x := by
    simp only [P, hr x, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (fun e => disjoint x (rank.injective e).symm)⟩
  have step (x : D) : P (τ x) ↔ P x := by simp only [P, orbit_apply, reverse_step]
  refine ⟨P, flip, fun x => ?_⟩
  have e : τ (r x) = m x := congrArg m (hr x)
  rw [← e, step, flip]

/-- The first coordinate names a local pair, the second its side. `out` designates one side of
each pair as outgoing. Reversal sends the outgoing side of `i` to the incoming side of `arr i`. -/
private theorem orient_pairs {A : Type*} [Finite A] (r : A × Bool → A × Bool)
    (hr : Function.Involutive r) (hrf : ∀ x, r x ≠ x) :
    ∃ (out : A → Bool) (arr : Perm A), ∀ i, r (i, out i) = (arr i, !out (arr i)) := by
  classical
  let m (x : A × Bool) := (x.1, !x.2)
  have hm : Function.Involutive m := fun x => Prod.ext rfl (Bool.not_not _)
  have hmf (x : A × Bool) : m x ≠ x := fun h => Bool.not_ne_self _ (congrArg Prod.snd h)
  obtain ⟨P, hR, hM⟩ := alternating_coloring r m hr hm hrf hmf
  let out (i : A) := decide (P (i, true))
  have side (i : A) (b : Bool) : P (i, b) ↔ b = out i := by
    cases b with
    | true => simp [out]
    | false => simpa [m, out] using hM (i, true)
  let f (i : A) := (r (i, out i)).1
  have edge (i : A) : r (i, out i) = (f i, !out (f i)) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Bool.eq_not_of_ne
    intro h
    exact (hR _).mp ((side _ _).mpr h) ((side _ _).mpr rfl)
  have inj : Function.Injective f := by
    intro i j h
    have e : r (i, out i) = r (j, out j) := by rw [edge i, edge j, h]
    exact congrArg Prod.fst (hr.injective e)
  exact ⟨out, Equiv.ofBijective f inj.bijective_of_finite, edge⟩

private abbrev Slot {V : Type*} (k : V → ℕ) := (v : V) × Fin (k v)

/-- An enumeration of the darts at each vertex in consecutive blocks of two. In particular,
*both* neighbors in an earlier block are smaller than *either* neighbor in a later block. -/
private structure Pairs {V : Type*} [LinearOrder V] (G : SimpleGraph V) where
  k : V → ℕ
  dart : (Slot k × Bool) ≃ G.Dart
  base : ∀ i b, (dart (i, b)).fst = i.1
  sorted : ∀ v (i j : Fin (k v)) (b c : Bool), i < j →
    (dart (⟨v, i⟩, b)).snd < (dart (⟨v, j⟩, c)).snd

private theorem exists_pairs {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (even : ∀ v, Even (G.degree v)) : Nonempty (Pairs G) := by
  classical
  choose k hk using even
  have card (v : V) : Fintype.card (G.neighborSet v) = k v * 2 := by
    rw [G.card_neighborSet_eq_degree, hk, Nat.mul_two]
  let sorted (v : V) := Fintype.orderIsoFinOfCardEq (G.neighborSet v) (card v)
  let index (v : V) : Fin (k v) × Bool ≃ Fin (k v * 2) :=
    ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let atV (v : V) := (index v).trans (sorted v).toEquiv
  let assemble : ((v : V) × G.neighborSet v) ≃ G.Dart :=
    { toFun := fun x => G.dartOfNeighborSet x.1 x.2
      invFun := fun d => ⟨d.fst, d.snd, d.adj⟩ }
  let d := ((Equiv.sigmaProdDistrib (fun v => Fin (k v)) Bool).trans
    (Equiv.sigmaCongrRight atV)).trans assemble
  refine ⟨⟨k, d, fun _ _ => rfl, ?_⟩⟩
  intro v i j b c hij
  change ((sorted v) (index v (i, b))).val < ((sorted v) (index v (j, c))).val
  apply (sorted v).strictMono
  change (finTwoEquiv.symm b).val + 2 * i.val < (finTwoEquiv.symm c).val + 2 * j.val
  have := (finTwoEquiv.symm b).isLt
  change i.val < j.val at hij
  omega

/-- Consistently orient all edges. Each pair has an outgoing dart, whose reversal is the
incoming dart of the arrival pair. The outgoing darts enumerate the undirected edges once. -/
private theorem orient {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} (p : Pairs G) :
    ∃ (out : Slot p.k → Bool) (arr : Perm (Slot p.k)) (E : Slot p.k ≃ G.edgeSet),
      (∀ i, (p.dart (i, out i)).symm = p.dart (arr i, !out (arr i))) ∧
      (∀ i, (E i).val = (p.dart (i, out i)).edge) := by
  classical
  let r (x : Slot p.k × Bool) := p.dart.symm (p.dart x).symm
  have decode (x) : p.dart (r x) = (p.dart x).symm := p.dart.apply_symm_apply _
  have hr : Function.Involutive r := by
    intro x
    simp only [r, Equiv.apply_symm_apply, Dart.symm_symm, Equiv.symm_apply_apply]
  have hrf (x) : r x ≠ x := fun h => (p.dart x).symm_ne ((decode x).symm.trans (congrArg p.dart h))
  obtain ⟨out, arr, h⟩ := orient_pairs r hr hrf
  have rev (i) : (p.dart (i, out i)).symm = p.dart (arr i, !out (arr i)) :=
    (decode _).symm.trans (congrArg p.dart (h i))
  let E (i : Slot p.k) : G.edgeSet := ⟨(p.dart (i, out i)).edge, Dart.edge_mem _⟩
  have inj : Function.Injective E := by
    intro i j he
    rcases (dart_edge_eq_iff _ _).mp (congrArg Subtype.val he) with h | h
    · exact congrArg Prod.fst (p.dart.injective h)
    · rw [rev j] at h
      have eqs := p.dart.injective h
      have hi : i = arr j := congrArg Prod.fst eqs
      have hb : out i = !out (arr j) := congrArg Prod.snd eqs
      rw [hi] at hb
      exact (Bool.not_ne_self _ hb.symm).elim
  have surj : Function.Surjective E := by
    rintro ⟨e, he⟩
    obtain ⟨u, v⟩ := e
    let d : G.Dart := ⟨(u, v), he⟩
    obtain ⟨⟨i, b⟩, hd⟩ := p.dart.surjective d
    by_cases hb : b = out i
    · subst b
      exact ⟨i, Subtype.ext (congrArg Dart.edge hd)⟩
    · have hb' := Bool.eq_not_of_ne hb
      obtain ⟨j, rfl⟩ := arr.surjective i
      refine ⟨j, Subtype.ext ?_⟩
      calc (p.dart (j, out j)).edge = (p.dart (j, out j)).symm.edge := (Dart.edge_symm _).symm
        _ = d.edge := by rw [rev j, ← hb', hd]
  exact ⟨out, arr, Equiv.ofBijective E ⟨inj, surj⟩, rev, fun _ => rfl⟩

/-- The only possible failure of strict increase under cyclic successor is at the last index.
This formulation includes the empty index type without requiring `NeZero n`. -/
private theorem last_of_no_increase {n : ℕ} (i : Fin n) (h : ¬ i < finRotate n i) :
    i.val + 1 = n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have e : i = Fin.last n := by simpa only [lt_finRotate_iff_ne_last, not_not] using h
    rw [e]
    rfl

private theorem last_slot_ext {V : Type*} {k : V → ℕ} {i j : Slot k} (hv : i.1 = j.1)
    (hi : i.2.val + 1 = k i.1) (hj : j.2.val + 1 = k j.1) : i = j := by
  obtain ⟨v, i⟩ := i
  obtain ⟨w, j⟩ := j
  obtain rfl : v = w := hv
  exact congrArg (Sigma.mk v) (Fin.ext (Nat.add_right_cancel (hi.trans hj.symm)))

/-- A tour of the undirected edges with at most one skip-one descent per vertex.
The permutation can have several cycles; no connectedness assumption is needed. The neighbor
and edge `Fintype` instances can be inferred classically or supplied by the caller. -/
theorem exists_low_descent_tour_le_card {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] [Fintype G.edgeSet]
    (even : ∀ v, Even (G.degree v)) :
    ∃ (tail : G.edgeSet → V) (σ : Perm G.edgeSet),
      (∀ e, s(tail e, tail (σ e)) = e.val) ∧ descents tail σ ≤ Fintype.card V := by
  classical
  obtain ⟨p⟩ := exists_pairs G even
  obtain ⟨out, arr, E, rev, hE⟩ := orient p
  let shift : Perm (Slot p.k) := Equiv.sigmaCongrRight fun v => finRotate (p.k v)
  let ρ := arr.trans shift
  have head (i : Slot p.k) : (p.dart (i, out i)).snd = (ρ i).1 :=
    (congrArg (fun d : G.Dart => d.fst) (rev i)).trans (p.base _ _)
  have source (i : Slot p.k) : (p.dart (arr i, !out (arr i))).snd = i.1 :=
    (congrArg (fun d : G.Dart => d.snd) (rev i)).symm.trans (p.base _ _)
  have last (i : Slot p.k) (hi : (ρ (ρ i)).1 < i.1) : (arr i).2.val + 1 = p.k (arr i).1 := by
    apply last_of_no_increase
    intro inc
    have hsort := p.sorted (arr i).1 _ _ (!out (arr i)) (out (ρ i)) inc
    change (p.dart (arr i, !out (arr i))).snd < (p.dart (ρ i, out (ρ i))).snd at hsort
    rw [source, head] at hsort
    exact (not_lt_of_gt hi) hsort
  -- Transport the tour on pair indices to the actual edge set.
  let tail (e : G.edgeSet) := (E.symm e).1
  let σ := E.permCongr ρ
  have tail_E (i) : tail (E i) = i.1 := congrArg Sigma.fst (E.symm_apply_apply i)
  have next_E (i) : σ (E i) = E (ρ i) := by
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  refine ⟨tail, σ, ?_, ?_⟩
  · intro e
    obtain ⟨i, rfl⟩ := E.surjective e
    rw [next_E, tail_E, tail_E, hE, Dart.edge, p.base, head]
  · have desc (i) (hi : E i ∈ descentSet tail σ) : (ρ (ρ i)).1 < i.1 := by
      simpa only [next_E, tail_E] using mem_descentSet.mp hi
    change (descentSet tail σ).card ≤ Fintype.card V
    rw [← Finset.card_univ]
    -- Charge every descent to its middle vertex. Two charges there would both have
    -- to use its unique last arrival pair, and `arr` is injective.
    apply Finset.card_le_card_of_injOn (fun e => (arr (E.symm e)).1) (fun _ _ => Finset.mem_univ _)
    intro e he f hf hef
    obtain ⟨i, rfl⟩ := E.surjective e
    obtain ⟨j, rfl⟩ := E.surjective f
    have hb : (arr i).1 = (arr j).1 := by simpa only [Equiv.symm_apply_apply] using hef
    exact congrArg E (arr.injective (last_slot_ext hb (last i (desc i he)) (last j (desc j hf))))

/-- In particular the starting tour satisfies the `2 * card V` bound. -/
theorem exists_low_descent_tour {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (even : ∀ v, Even (G.degree v)) :
    ∃ (tail : G.edgeSet → V) (σ : Perm G.edgeSet),
      (∀ e, s(tail e, tail (σ e)) = e.val) ∧ descents tail σ ≤ 2 * Fintype.card V := by
  obtain ⟨tail, σ, he, hd⟩ := exists_low_descent_tour_le_card G even
  exact ⟨tail, σ, he, by omega⟩

end Erdos184.StartTour
