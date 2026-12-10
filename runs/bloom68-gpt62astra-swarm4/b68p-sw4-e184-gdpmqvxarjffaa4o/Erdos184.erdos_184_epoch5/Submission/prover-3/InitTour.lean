import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.SetTheory.Cardinal.Order

/-! An initial system of oriented tours with at most one descent at each vertex. -/

open SimpleGraph

namespace Erdos184.Ordered

open scoped Classical in
/-- The alternating product of two fixed-point-free involutions has no orbit that
contains both `x` and `r x`. Ordering the orbits therefore gives opposite colors
at the ends of both kinds of pair. -/
private theorem color_involutions {X : Type*} [Fintype X] (r t : Equiv.Perm X)
    (rr : Function.Involutive r) (tt : Function.Involutive t)
    (rn : ∀ x, r x ≠ x) (tn : ∀ x, t x ≠ x) :
    ∃ P : X → Prop, (∀ x, P (r x) ↔ ¬ P x) ∧ (∀ x, P (t x) ↔ ¬ P x) := by
  let f := r * t
  have no : ∀ (n : ℕ) (x : X), (f ^ n) x ≠ r x := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => intro x; simpa using (rn x).symm
    | one => intro x; simpa [f, Equiv.Perm.mul_apply] using tn x
    | more n ih _ =>
      intro x h
      apply ih (f x)
      apply f.injective
      calc
        f ((f ^ n) (f x)) = (f ^ (n + 2)) x := by
          rw [pow_succ f (n + 1), pow_succ' f n]
          rfl
        _ = r x := h
        _ = f (r (f x)) := by
          change r x = r (t (r (r (t x))))
          rw [rr (t x), tt x]
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  let cl : X → Q := Quotient.mk _
  have nc (x) : cl x ≠ cl (r x) := by
    intro h
    have sc : f.SameCycle x (r x) := Quotient.exact h
    obtain ⟨n, _, _, hn⟩ := sc.exists_pow_eq f
    exact no n x hn
  have cf (x) : cl (f x) = cl x :=
    Quotient.sound ((Equiv.Perm.SameCycle.refl f x).apply_left)
  have ct (x) : cl (t x) = cl (r x) := by
    calc
      cl (t x) = cl (r (t (t x))) := (cf (t x)).symm
      _ = cl (r x) := by rw [tt x]
  let : LinearOrder Q := linearOrderOfSTO WellOrderingRel
  refine ⟨fun x ↦ cl x < cl (r x), ?_, ?_⟩
  · intro x
    change cl (r x) < cl (r (r x)) ↔ ¬ cl x < cl (r x)
    rw [rr x, not_lt]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (nc x).symm⟩
  · intro x
    change cl (t x) < cl (f x) ↔ ¬ cl x < cl (r x)
    rw [ct, cf, not_lt]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (nc x).symm⟩

/-- Number the pairs at each vertex; the Boolean coordinate selects one of two
consecutive neighbors in its sorted neighbor list. -/
private abbrev Blocks {V : Type*} (k : V → ℕ) := Σ v, Fin (k v)

private def dartCoords {V : Type*} [LinearOrder V] (G : SimpleGraph V) (k : V → ℕ)
    (enum : ∀ v, Fin (k v * 2) ≃o G.neighborSet v) : Blocks k × Bool ≃ G.Dart :=
  let e (v : V) : Fin (k v) × Bool ≃ G.neighborSet v :=
    (((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).trans (enum v).toEquiv
  (Equiv.sigmaProdDistrib (fun v ↦ Fin (k v)) Bool).trans <| (Equiv.sigmaCongrRight e).trans
    { toFun := fun w ↦ G.dartOfNeighborSet w.1 w.2
      invFun := fun d ↦ ⟨d.fst, d.snd, d.adj⟩ }

open scoped Classical in
/-- After coloring, the chosen dart in each pair realizes precisely one edge.
Reversing it reaches the *unchosen* dart of another pair. -/
private theorem orient_pairs {V B : Type*} [Fintype V] [Fintype B] {G : SimpleGraph V}
    (D : B × Bool ≃ G.Dart) :
    ∃ (bit : B → Bool) (q : Equiv.Perm B) (E : B ≃ G.edgeSet),
      (∀ w, (D (w, bit w)).edge = (E w).val) ∧
      (∀ w, (D (w, bit w)).symm = D (q w, !(bit (q w)))) := by
  let rev (x : B × Bool) := D.symm (D x).symm
  have rr : Function.Involutive rev := by intro x; simp [rev]
  have rn (x) : rev x ≠ x := by
    intro h
    exact (D x).symm_ne (by simpa [rev] using congrArg D h)
  let flip : Equiv.Perm (B × Bool) := (Equiv.refl B).prodCongr Equiv.boolNot
  have tt : Function.Involutive flip := by rintro ⟨w, b⟩; cases b <;> rfl
  have tn : ∀ x, flip x ≠ x := by rintro ⟨w, b⟩; cases b <;> simp [flip]
  obtain ⟨P, hr, ht⟩ := color_involutions rr.toPerm flip rr tt rn tn
  change ∀ x, P (rev x) ↔ ¬ P x at hr
  let bit w := decide (P (w, true))
  have good : ∀ x : B × Bool, P x ↔ x.2 = bit x.1 := by
    rintro ⟨w, b⟩; cases b with
    | false => simpa [bit, flip] using ht (w, true)
    | true => simp [bit]
  let out (w : B) := (w, bit w)
  have pos (w) : P (out w) := (good _).2 rfl
  have neg (w) : ¬ P (rev (out w)) := fun h ↦ (hr _).1 h (pos w)
  let next (w : B) := (rev (out w)).1
  have reach (w) : rev (out w) = (next w, !(bit (next w))) := by
    refine Prod.ext ?_ ?_
    · rfl
    change (rev (out w)).2 = !(bit (next w))
    have h := mt (good _).2 (neg w)
    change (rev (out w)).2 ≠ bit (next w) at h
    revert h
    generalize (rev (out w)).2 = b
    cases b <;> cases bit (next w) <;> decide
  have inj : Function.Injective next := by
    intro a b h
    have h' : rev (out a) = rev (out b) := by rw [reach a, reach b, h]
    exact congrArg Prod.fst (rr.injective h')
  let q := Equiv.ofBijective next ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  let edge (w : B) : G.edgeSet := ⟨(D (out w)).edge, (D (out w)).edge_mem⟩
  have einj : Function.Injective edge := by
    intro a b h
    rcases (G.dart_edge_eq_iff _ _).1 (congrArg Subtype.val h) with he | he
    · exact congrArg Prod.fst (D.injective he)
    · have hor : out a = rev (out b) := by simpa [rev] using congrArg D.symm he
      exact False.elim (neg b (hor ▸ pos a))
  have ec : Fintype.card B = Fintype.card G.edgeSet := by
    have hc := Fintype.card_congr D
    rw [Fintype.card_prod, Fintype.card_bool, G.dart_card_eq_twice_card_edges,
      G.edgeFinset_card] at hc
    omega
  let E := Equiv.ofBijective edge ((Fintype.bijective_iff_injective_and_card edge).2 ⟨einj, ec⟩)
  refine ⟨bit, q, E, fun _ ↦ rfl, fun w ↦ ?_⟩
  exact (D.apply_symm_apply _).symm.trans (congrArg D (reach w))

/-- Rotate the pairs at every vertex independently, including the empty fibers at
isolated vertices. -/
private def rotate {V : Type*} (k : V → ℕ) : Equiv.Perm (Blocks k) :=
  Equiv.sigmaCongrRight (fun v ↦ finRotate (k v))

/-- Except at the wraparound, even the larger neighbor in the old pair is
smaller than the smaller neighbor in the new pair. -/
private theorem rotate_increases {V : Type*} [LinearOrder V] (G : SimpleGraph V) (k : V → ℕ)
    (enum : ∀ v, Fin (k v * 2) ≃o G.neighborSet v) (w : Blocks k)
    (h : w.2.val + 1 < k w.1) (b c : Bool) :
    (dartCoords G k enum (w, b)).snd < (dartCoords G k enum (rotate k w, c)).snd := by
  obtain ⟨v, i⟩ := w
  change i.val + 1 < k v at h
  change enum v (finProdFinEquiv (i, finTwoEquiv.symm b)) <
    enum v (finProdFinEquiv (finRotate (k v) i, finTwoEquiv.symm c))
  apply (enum v).strictMono
  change (finTwoEquiv.symm b).val + 2 * i.val <
    (finTwoEquiv.symm c).val + 2 * (finRotate (k v) i).val
  have step : (finRotate (k v) i).val = i.val + 1 := by
    rw [finRotate_apply]
    exact Fin.val_add_one_of_lt' h
  have hb := (finTwoEquiv.symm b).isLt
  omega

open scoped Classical in
/-- Every finite ordered graph of even degrees admits a system of oriented tours
covering its edges once, with at most `Fintype.card V` descending transitions. -/
theorem init_tour {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (heven : ∀ v, Even (G.degree v)) :
    ∃ (tail head : G.edgeSet → V) (p : Equiv.Perm G.edgeSet),
      (∀ a, s(tail a, head a) = a.val) ∧
      (∀ a, tail (p a) = head a) ∧
      (Finset.univ.filter (fun a : G.edgeSet ↦ head (p a) < tail a)).card ≤ Fintype.card V := by
  let k (v : V) := (heven v).choose
  let enum (v : V) : Fin (k v * 2) ≃o G.neighborSet v :=
    Fintype.orderIsoFinOfCardEq _ (by
      rw [G.card_neighborSet_eq_degree]
      simpa [k, Nat.mul_two] using (heven v).choose_spec)
  let D := dartCoords G k enum
  obtain ⟨bit, q, E, edge, rev⟩ := orient_pairs D
  let tail (a : G.edgeSet) := (D (E.symm a, bit (E.symm a))).fst
  let head (a : G.edgeSet) := (D (E.symm a, bit (E.symm a))).snd
  -- `arr a` is the pair containing the incoming end of `a`.
  let arr := E.symm.trans q
  let p := E.permCongr (q.trans (rotate k))
  have succ_pair (a) : E.symm (p a) = rotate k (arr a) := by simp [p, arr]
  have head_eq (a) : head a = (arr a).1 :=
    congrArg (fun d : G.Dart ↦ d.fst) (rev (E.symm a))
  have tail_eq (a) : tail a = (D (arr a, !(bit (arr a)))).snd :=
    congrArg (fun d : G.Dart ↦ d.snd) (rev (E.symm a))
  have last_pair (a) (ha : head (p a) < tail a) : (arr a).2.val + 1 = k (arr a).1 := by
    apply Nat.le_antisymm (Nat.succ_le_of_lt (arr a).2.isLt)
    by_contra! h
    change (D (E.symm (p a), bit (E.symm (p a)))).snd < tail a at ha
    rw [succ_pair, tail_eq] at ha
    exact (not_lt_of_gt (rotate_increases G k enum (arr a) h _ _)) ha
  refine ⟨tail, head, p, ?_, ?_, ?_⟩
  · intro a
    exact (edge (E.symm a)).trans (congrArg Subtype.val (E.apply_symm_apply a))
  · intro a
    change (D (E.symm (p a), bit (E.symm (p a)))).fst = head a
    rw [succ_pair, head_eq]
    rfl
  · rw [← Finset.card_univ (α := V)]
    refine Finset.card_le_card_of_injOn head (fun _ _ ↦ Finset.mem_univ _) ?_
    intro a ha b hb he
    have ha' := last_pair a (Finset.mem_filter.mp ha).2
    have hb' := last_pair b (Finset.mem_filter.mp hb).2
    have hv : (arr a).1 = (arr b).1 := (head_eq a).symm.trans (he.trans (head_eq b))
    apply arr.injective
    have hk := congrArg k hv
    exact Sigma.ext hv ((Fin.heq_ext_iff hk).2 (by omega))

end Erdos184.Ordered
