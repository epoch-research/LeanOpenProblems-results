import Submission.GraphAux.OrbitSplit
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort

/-!
# A bounded-endpoint path partition of any finite simple graph

At each vertex, separate its incidences according as their other endpoint lies to its left
or right in a fixed vertex order. In each resulting port, order the incidences from farthest
to nearest and pair consecutive ones. To orient all these pairs, use two sheets of darts:
concatenate the two local lists before pairing. This handles odd degrees (the last dart
on the first sheet pairs with the first on the second sheet), without a parity assumption.

On the first sheet, continue each arrival to the departure in the next pair at its port,
if present. Each continuation strictly nests the edge intervals, so the maximal chains
project to vertex-simple paths. Only the first pair can start a chain; only the last two
pairs meeting the first sheet can end one. See `exists_stair_paths` for the list interface.
-/

namespace Erdos184.StairPaths

open Equiv SimpleGraph OrbitSplit
open scoped Classical

noncomputable section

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

private abbrev Slot {P : Type*} (n : P → ℕ) := (p : P) × Fin (n p)

private def span {V : Type*} {G : SimpleGraph V} (a : V → ℕ) (d : G.Dart) : ℕ :=
  max (a d.fst) (a d.snd) - min (a d.fst) (a d.snd)

private def port {V : Type*} {G : SimpleGraph V} (a : V → ℕ) (d : G.Dart) : V × Bool :=
  (d.fst, decide (a d.fst < a d.snd))

private theorem same_port {V : Type*} {G : SimpleGraph V} {a : V → ℕ} {d e : G.Dart}
    (h : port a d = port a e) : d.fst = e.fst ∧ (a d.fst < a d.snd ↔ a e.fst < a e.snd) :=
  ⟨congrArg (fun p : V × Bool => p.1) h, decide_eq_decide.mp (congrArg (fun p : V × Bool => p.2) h)⟩

private theorem exists_ordered_ports {V : Type*} [Fintype V] {G : SimpleGraph V}
    (a : V → ℕ) (ha : Function.Injective a) :
    ∃ (n : V × Bool → ℕ) (d : Slot n ≃ G.Dart),
      (∀ i, port a (d i) = i.1) ∧
      ∀ p (i j : Fin (n p)), i < j → span a (d ⟨p,j⟩) < span a (d ⟨p,i⟩) := by
  classical
  let fiber (p : V × Bool) := {x : G.Dart // port a x = p}
  let score (p) (x : fiber p) := OrderDual.toDual (span a x.val)
  have inj (p) : Function.Injective (score p) := by
    rintro ⟨d, hd⟩ ⟨e, he⟩ h
    obtain ⟨h₁,h₂⟩ := same_port (hd.trans he.symm)
    have h₃ : span a d = span a e := h
    apply Subtype.ext
    apply Dart.ext
    apply Prod.ext h₁
    apply ha
    simp only [span, h₁] at h₃
    rw [h₁] at h₂
    omega
  let ord (p) : LinearOrder (fiber p) := LinearOrder.lift' (score p) (inj p)
  let n (p) := Fintype.card (fiber p)
  let order (p) := Fintype.orderIsoFinOfCardEq (fiber p) (k := n p) rfl
  let d := (Equiv.sigmaCongrRight (fun p => (order p).toEquiv)).trans (Equiv.sigmaFiberEquiv (port a))
  exact ⟨n, d, fun i => ((order i.1) i.2).property, fun p _ _ hij => (order p).strictMono hij⟩

/-- Local position of side `b` of pair `i` in the concatenated list. -/
private def pos {n : ℕ} (i : Fin n) (b : Bool) := 2 * i.val + b.toNat

private def interleave (n : ℕ) : Fin n × Bool ≃ Fin (2*n) := by
  let f (x : Fin n × Bool) : Fin (2*n) := ⟨pos x.1 x.2, by
    obtain ⟨i, b⟩ := x
    have := i.isLt
    cases b <;> simp [pos]
    omega⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have h' := congrArg Fin.val h
    cases b <;> cases c <;> simp [f, pos, Fin.ext_iff] at h' ⊢ <;> omega
  · intro i
    have := i.isLt
    refine ⟨(⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1)), Fin.ext ?_⟩
    by_cases hb : i.val % 2 = 1 <;> simp [f, pos, hb] <;> omega

private def layerPos {n : ℕ} (i : Fin n) (s : Bool) : ℕ := if s then n + i.val else i.val

private def concatenate (n : ℕ) : Fin n × Bool ≃ Fin (2*n) := by
  let f (x : Fin n × Bool) : Fin (2*n) := ⟨layerPos x.1 x.2, by
    obtain ⟨i, b⟩ := x
    have := i.isLt
    cases b <;> simp [layerPos] <;> omega⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hi := i.isLt
    have hj := j.isLt
    have h' := congrArg Fin.val h
    cases b <;> cases c <;> simp [f, layerPos, Fin.ext_iff] at h' ⊢ <;> omega
  · intro i
    have := i.isLt
    by_cases h : i.val < n
    · exact ⟨(⟨i.val, h⟩, false), Fin.ext rfl⟩
    · exact ⟨(⟨i.val - n, by omega⟩, true), Fin.ext (show n + (i.val - n) = i.val by omega)⟩

private def shuffle (n : ℕ) := (interleave n).trans (concatenate n).symm

private theorem shuffle_spec {n : ℕ} (i : Fin n) (b : Bool) :
    layerPos (shuffle n (i,b)).1 (shuffle n (i,b)).2 = pos i b :=
  congrArg Fin.val ((concatenate n).apply_symm_apply ((interleave n) (i,b)))

private theorem real_shuffle {n : ℕ} (i : Fin n) (b : Bool) :
    (shuffle n (i,b)).2 = false ↔ pos i b < n := by
  have h := shuffle_spec i b
  have := (shuffle n (i,b)).1.isLt
  cases hb : (shuffle n (i,b)).2 <;> simp [layerPos, hb] at h ⊢ <;> omega

/-- The doubled local lists, read by port, pair number, and side. The second sheet does
not participate in any final path. -/
private structure Frame {V : Type*} (G : SimpleGraph V) (a : V → ℕ) where
  n : V × Bool → ℕ
  read : (Slot n × Bool) ≃ G.Dart × Bool
  real_iff : ∀ i b, (read (i,b)).2 = false ↔ pos i.2 b < n i.1
  at_port : ∀ i b, port a (read (i,b)).1 = i.1
  shorter : ∀ p (i j : Fin (n p)) b c, i < j →
    (read (⟨p,i⟩,b)).2 = false → (read (⟨p,j⟩,c)).2 = false →
    span a (read (⟨p,j⟩,c)).1 < span a (read (⟨p,i⟩,b)).1

private theorem exists_frame {V : Type*} [Fintype V] {G : SimpleGraph V} (a : V → ℕ)
    (ha : Function.Injective a) : Nonempty (Frame G a) := by
  obtain ⟨n, d, hp, hs⟩ := exists_ordered_ports (G := G) a ha
  let gather := Equiv.sigmaProdDistrib (fun p => Fin (n p)) Bool
  let read := ((gather.trans (Equiv.sigmaCongrRight (fun p => shuffle (n p)))).trans
    gather.symm).trans (d.prodCongr (Equiv.refl Bool))
  refine ⟨⟨n, read, fun i b => real_shuffle i.2 b, fun i b => hp _, ?_⟩⟩
  intro p i j b c hij hi hj
  apply hs
  change (shuffle (n p) (i,b)).1.val < (shuffle (n p) (j,c)).1.val
  change (shuffle (n p) (i,b)).2 = false at hi
  change (shuffle (n p) (j,c)).2 = false at hj
  have h₁ := shuffle_spec i b
  have h₂ := shuffle_spec j c
  simp only [layerPos, hi, hj, Bool.false_eq_true, if_false] at h₁ h₂
  rw [h₁, h₂]
  have h : i.val < j.val := hij
  cases b <;> cases c <;> simp [pos] <;> omega

private structure Wiring {V : Type*} (G : SimpleGraph V) (a : V → ℕ) extends Frame G a where
  out : Slot n → Bool
  arr : Perm (Slot n)
  rev : ∀ i, ((read (i, out i)).1.symm, (read (i, out i)).2) = read (arr i, !out (arr i))

private theorem exists_wiring {V : Type*} [Fintype V] {G : SimpleGraph V} (a : V → ℕ)
    (ha : Function.Injective a) : Nonempty (Wiring G a) := by
  classical
  obtain ⟨F⟩ := exists_frame (G := G) a ha
  let flip (d : G.Dart × Bool) := (d.1.symm, d.2)
  let r (x : Slot F.n × Bool) := F.read.symm (flip (F.read x))
  have hr : Function.Involutive r := by intro x; simp [r, flip]
  have hrf (x) : r x ≠ x := by
    intro h
    have he := congrArg (fun y => (F.read y).1) h
    simp only [r, apply_symm_apply, flip] at he
    exact (F.read x).1.symm_ne he
  obtain ⟨out, arr, h⟩ := orient_pairs r hr hrf
  refine ⟨⟨F, out, arr, fun i => ?_⟩⟩
  simpa only [r, F.read.apply_symm_apply] using congrArg F.read (h i)

private theorem slot_ext {P : Type*} {n : P → ℕ} {i j : Slot n} (hp : i.1 = j.1)
    (hk : i.2.val = j.2.val) : i = j := by
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  obtain rfl : p = q := hp
  exact congrArg (Sigma.mk p) (Fin.ext hk)

private theorem Frame.shorter_of {V : Type*} {G : SimpleGraph V} {a : V → ℕ} (F : Frame G a)
    {i j : Slot F.n} {b c : Bool} (hp : i.1 = j.1) (hlt : i.2.val < j.2.val)
    (hi : (F.read (i,b)).2 = false) (hj : (F.read (j,c)).2 = false) :
    span a (F.read (j,c)).1 < span a (F.read (i,b)).1 := by
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  obtain rfl : p = q := hp
  exact F.shorter _ _ _ _ _ hlt hi hj

namespace Wiring

variable {V : Type*} {G : SimpleGraph V} {a : V → ℕ} (W : Wiring G a)

/-- An oriented edge on the first sheet. -/
private abbrev Edge := {i : Slot W.n // (W.read (i,W.out i)).2 = false}

private def dart (e : W.Edge) := (W.read (e.val, W.out e.val)).1

private theorem in_dart (e : W.Edge) : (W.read (W.arr e, !W.out (W.arr e))).1 = (W.dart e).symm :=
  congrArg Prod.fst (W.rev e).symm

private theorem in_real (i : Slot W.n) :
    (W.read (W.arr i, !W.out (W.arr i))).2 = (W.read (i,W.out i)).2 :=
  by
    have h := congrArg Prod.snd (W.rev i).symm
    exact h

private theorem edge_inj : Function.Injective (fun e : W.Edge => (W.dart e).edge) := by
  intro i j he
  rcases (dart_edge_eq_iff _ _).mp he with h | h
  · have hs : W.read (i.val,W.out i) = W.read (j.val,W.out j) := Prod.ext h (i.property.trans j.property.symm)
    exact Subtype.ext (congrArg Prod.fst (W.read.injective hs))
  · have hs : W.read (i.val,W.out i) = W.read (W.arr j,!W.out (W.arr j)) :=
      Prod.ext (h.trans (W.in_dart j).symm) (i.property.trans (j.property.symm.trans (W.in_real j).symm))
    have hh := W.read.injective hs
    have hi : i.val = W.arr j := congrArg Prod.fst hh
    have hb : W.out i = !W.out (W.arr j) := congrArg Prod.snd hh
    exact (Bool.not_ne_self _ (hi ▸ hb.symm)).elim

private theorem covers {k : Sym2 V} (hk : k ∈ G.edgeSet) : ∃ e : W.Edge, (W.dart e).edge = k := by
  obtain ⟨x,y⟩ := k
  let d : G.Dart := ⟨(x,y), hk⟩
  obtain ⟨⟨i,b⟩, h⟩ := W.read.surjective (d,false)
  by_cases hb : b = W.out i
  · subst b
    exact ⟨⟨i, congrArg Prod.snd h⟩, congrArg (fun z : G.Dart × Bool => z.1.edge) h⟩
  · have hb' := Bool.eq_not_of_ne hb
    obtain ⟨j,rfl⟩ := W.arr.surjective i
    rw [hb'] at h
    have h₂ : (W.read (j,W.out j)).2 = false := (W.in_real j).symm.trans (congrArg Prod.snd h)
    refine ⟨⟨j,h₂⟩, ?_⟩
    calc (W.dart ⟨j,h₂⟩).edge = (W.dart ⟨j,h₂⟩).symm.edge := (Dart.edge_symm _).symm
      _ = d.edge := by rw [← W.in_dart]; exact congrArg (fun z : G.Dart × Bool => z.1.edge) h

/-- From an arrival in one pair continue with the departure in the next pair, without
wraparound and without using second-sheet darts. -/
private def Link (e f : W.Edge) : Prop :=
  (W.arr e).1 = f.val.1 ∧ (W.arr e).2.val + 1 = f.val.2.val

private theorem next_unique {e f g : W.Edge} (h : W.Link e f) (h' : W.Link e g) : f = g :=
  Subtype.ext (slot_ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))

private theorem prev_unique {e f g : W.Edge} (h : W.Link e g) (h' : W.Link f g) : e = f :=
  Subtype.ext (W.arr.injective (slot_ext (h.1.trans h'.1.symm) (Nat.add_right_cancel (h.2.trans h'.2.symm))))

private theorem shrink {e f : W.Edge} (h : W.Link e f) : span a (W.dart f) < span a (W.dart e) := by
  have hs := W.shorter_of h.1 (Nat.lt_of_succ_le (Nat.le_of_eq h.2))
    ((W.in_real _).trans e.property) f.property
  rw [W.in_dart] at hs
  change span a (W.dart f) < max (a (W.dart e).snd) (a (W.dart e).fst) -
    min (a (W.dart e).snd) (a (W.dart e).fst) at hs
  rw [max_comm (a (W.dart e).snd), min_comm (a (W.dart e).snd)] at hs
  exact hs

private theorem turn {e f : W.Edge} (h : W.Link e f) :
    (W.dart e).snd = (W.dart f).fst ∧
    (a (W.dart e).snd < a (W.dart e).fst ↔ a (W.dart f).fst < a (W.dart f).snd) := by
  apply same_port (d := (W.dart e).symm)
  rw [← W.in_dart]
  exact (W.at_port ..).trans (h.1.trans (W.at_port ..).symm)

private theorem interior (ha : Function.Injective a) {e f : W.Edge} (h : W.Link e f) :
    (a (W.dart e).fst < a (W.dart f).snd ∧ a (W.dart f).snd < a (W.dart e).snd) ∨
    (a (W.dart e).snd < a (W.dart f).snd ∧ a (W.dart f).snd < a (W.dart e).fst) := by
  obtain ⟨hj,hs⟩ := W.turn h
  have hl := W.shrink h
  have hn := ha.ne (W.dart f).fst_ne_snd
  simp only [span, hj] at hl
  rw [hj] at hs ⊢
  omega

private abbrev First (s : W.Edge) : Prop := ∀ e, ¬ W.Link e s
private abbrev Last (t : W.Edge) : Prop := ∀ f, ¬ W.Link t f

private theorem first_zero {s : W.Edge} (h : W.First s) : s.val.2.val = 0 := by
  by_contra hn
  let k := s.val.2.val
  have hk : k < W.n s.val.1 := s.val.2.isLt
  let i : Slot W.n := ⟨s.val.1, ⟨k - 1, by omega⟩⟩
  let j := W.arr.symm i
  have hj : W.arr j = i := W.arr.apply_symm_apply i
  have hk' : 2*k ≤ pos s.val.2 (W.out s) := Nat.le_add_right ..
  have hs := (W.real_iff _ _).mp s.property
  have hi : (W.read (i,!W.out i)).2 = false := by
    apply (W.real_iff ..).mpr
    change 2 * (k - 1) + (!W.out i).toNat < W.n s.val.1
    have : k ≠ 0 := hn
    cases W.out i <;> simp <;> omega
  have hr : (W.read (j,W.out j)).2 = false := by rw [← W.in_real, hj]; exact hi
  apply h ⟨j,hr⟩
  constructor
  · change (W.arr j).1 = s.val.1
    rw [hj]
  · change (W.arr j).2.val + 1 = s.val.2.val
    rw [hj]
    change k - 1 + 1 = k
    have : k ≠ 0 := hn
    omega

private theorem last_window {t : W.Edge} (h : W.Last t) :
    2 * (W.arr t).2.val < W.n (W.arr t).1 ∧ W.n (W.arr t).1 ≤ 2 * (W.arr t).2.val + 3 := by
  let i := W.arr t
  have hi := (W.real_iff _ _).mp ((W.in_real _).trans t.property)
  change 2*i.2.val + (!W.out i).toNat < W.n i.1 at hi
  change 2*i.2.val < W.n i.1 ∧ W.n i.1 ≤ 2*i.2.val + 3
  refine ⟨by omega, ?_⟩
  by_contra hn
  let j : Slot W.n := ⟨i.1, ⟨i.2.val + 1, by omega⟩⟩
  have hr : (W.read (j,W.out j)).2 = false := by
    apply (W.real_iff ..).mpr
    change 2*(i.2.val+1) + (W.out j).toNat < W.n i.1
    cases W.out j <;> simp <;> omega
  exact h ⟨j,hr⟩ ⟨rfl,rfl⟩

private def beginTag (e : W.Edge) : Bool := e.val.1.2
private def endTag (e : W.Edge) : Bool × Fin 2 :=
  ((W.arr e).1.2, ⟨(W.arr e).2.val % 2, Nat.mod_lt _ (by decide)⟩)

/-- There is at most one start per port. -/
private theorem first_ext {s t : W.Edge} (hs : W.First s) (ht : W.First t)
    (hv : (W.dart s).fst = (W.dart t).fst) (htg : W.beginTag s = W.beginTag t) : s = t := by
  have hp (e : W.Edge) : (W.dart e).fst = e.val.1.1 := congrArg (fun z : V × Bool => z.1) (W.at_port e (W.out e))
  exact Subtype.ext (slot_ext (Prod.ext ((hp _).symm.trans (hv.trans (hp _))) htg)
    ((W.first_zero hs).trans (W.first_zero ht).symm))

/-- There are at most two end pairs per port, distinguished by the parity of the pair index. -/
private theorem last_ext {s t : W.Edge} (hs : W.Last s) (ht : W.Last t)
    (hv : (W.dart s).snd = (W.dart t).snd) (htg : W.endTag s = W.endTag t) : s = t := by
  have hp (e : W.Edge) : (W.dart e).snd = (W.arr e).1.1 := by
    change (W.dart e).symm.fst = (W.arr e).1.1
    rw [← W.in_dart]
    exact congrArg (fun z : V × Bool => z.1) (W.at_port ..)
  have hp' : (W.arr s).1 = (W.arr t).1 := Prod.ext ((hp _).symm.trans (hv.trans (hp _))) (congrArg Prod.fst htg)
  have hmod : (W.arr s).2.val % 2 = (W.arr t).2.val % 2 := congrArg (fun z : Bool × Fin 2 => z.2.val) htg
  obtain ⟨hs₁,hs₂⟩ := W.last_window hs
  obtain ⟨ht₁,ht₂⟩ := W.last_window ht
  have hn := congrArg W.n hp'
  exact Subtype.ext (W.arr.injective (slot_ext hp' (by omega)))

end Wiring

/-- The unordered edges between consecutive entries of a vertex list. This uses the same
recursion as `Erdos184.EG.pathEdges` in the edge-set cost interface. -/
def pathEdges {V : Type*} [DecidableEq V] : List V → Finset (Sym2 V)
  | [] | [_] => ∅
  | x :: y :: l => insert s(x,y) (pathEdges (y :: l))

@[simp] theorem pathEdges_nil {V : Type*} [DecidableEq V] : pathEdges ([] : List V) = ∅ := rfl
@[simp] theorem pathEdges_singleton {V : Type*} [DecidableEq V] (v : V) : pathEdges [v] = ∅ := rfl
@[simp] theorem pathEdges_cons_cons {V : Type*} [DecidableEq V] (v w : V) (l : List V) :
    pathEdges (v :: w :: l) = insert s(v,w) (pathEdges (w :: l)) := rfl

namespace Wiring

open Relation

variable {V : Type*} {G : SimpleGraph V} {a : V → ℕ} (W : Wiring G a)

private abbrev Reaches (e f : W.Edge) := ReflTransGen W.Link e f

private theorem reach_stop {e f : W.Edge} (h : W.Last e) : W.Reaches e f ↔ f = e := by
  refine ⟨fun h' => ?_, fun he => he ▸ ReflTransGen.refl⟩
  rcases h'.cases_head with hh | ⟨c,hc,_⟩
  · exact hh.symm
  · exact (h c hc).elim

private theorem reach_step {e f : W.Edge} (h : W.Link e f) (g : W.Edge) :
    W.Reaches e g ↔ g = e ∨ W.Reaches f g := by
  constructor
  · intro hg
    rcases hg.cases_head with hh | ⟨c,hc,hg⟩
    · exact Or.inl hh.symm
    · exact Or.inr (W.next_unique hc h ▸ hg)
  · rintro (rfl | hg)
    · exact .refl
    · exact hg.head h

private def within (e : W.Edge) (v : V) : Prop :=
  min (a (W.dart e).fst) (a (W.dart e).snd) ≤ a v ∧ a v ≤ max (a (W.dart e).fst) (a (W.dart e).snd)

private theorem within_fst (e : W.Edge) : W.within e (W.dart e).fst := ⟨min_le_left .., le_max_left ..⟩
private theorem within_snd (e : W.Edge) : W.within e (W.dart e).snd := ⟨min_le_right .., le_max_right ..⟩

/-- The entire next interval excludes the old tail. This is the step that proves simplicity
on the original vertices (not just on ports or darts). -/
private theorem within_step (ha : Function.Injective a) {e f : W.Edge} (h : W.Link e f) {v : V}
    (hv : W.within f v) : W.within e v ∧ v ≠ (W.dart e).fst := by
  have hi := W.interior ha h
  have hj := (W.turn h).1
  simp only [within, hj] at hv hi ⊢
  refine ⟨⟨by omega, by omega⟩, fun he => ?_⟩
  have := congrArg a he
  omega

variable [DecidableEq V]

/-- A maximal forward continuation, including both endpoints of its first dart. Its exact
edge specification uses reachability in the partial successor relation. -/
private structure Track (e : W.Edge) where
  rest : List V
  tip : W.Edge
  stop : W.Last tip
  reaches : W.Reaches e tip
  last? : ((W.dart e).fst :: (W.dart e).snd :: rest).getLast? = some (W.dart tip).snd
  simple : ((W.dart e).fst :: (W.dart e).snd :: rest).Nodup
  bounded : ∀ v ∈ (W.dart e).fst :: (W.dart e).snd :: rest, W.within e v
  exactEdges : ∀ k, k ∈ pathEdges ((W.dart e).fst :: (W.dart e).snd :: rest) ↔
    ∃ f : W.Edge, W.Reaches e f ∧ (W.dart f).edge = k

private theorem exists_track (ha : Function.Injective a) (e : W.Edge) : Nonempty (W.Track e) := by
  classical
  by_cases has : ∃ f, W.Link e f
  · obtain ⟨f,h⟩ := has
    obtain ⟨T⟩ := exists_track ha f
    have meet := (W.turn h).1
    refine ⟨⟨(W.dart f).snd :: T.rest, T.tip, T.stop, T.reaches.head h, ?_, ?_, ?_, ?_⟩⟩
    · rw [List.getLast?_cons_cons, meet]
      exact T.last?
    · apply List.nodup_cons.mpr
      rw [meet]
      refine ⟨fun hv => ?_, T.simple⟩
      exact (W.within_step ha h (T.bounded _ hv)).2 rfl
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact W.within_fst _
      · rw [meet] at hv
        exact (W.within_step ha h (T.bounded _ hv)).1
    · intro k
      rw [pathEdges_cons_cons, Finset.mem_insert]
      conv_lhs => rhs; rw [meet, T.exactEdges]
      constructor
      · rintro (rfl | ⟨g,hg,rfl⟩)
        · exact ⟨e,.refl,rfl⟩
        · exact ⟨g,hg.head h,rfl⟩
      · rintro ⟨g,hg,rfl⟩
        rcases (W.reach_step h g).mp hg with rfl | hh
        · exact Or.inl rfl
        · exact Or.inr ⟨_,hh,rfl⟩
  · have stop : W.Last e := fun f hf => has ⟨f,hf⟩
    refine ⟨⟨[], e, stop, .refl, by simp, by simp, ?_, ?_⟩⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact W.within_fst _
      · rw [List.mem_singleton.mp hv]
        exact W.within_snd _
    · intro k
      simp only [pathEdges_cons_cons, pathEdges_singleton, Finset.mem_insert, Finset.notMem_empty,
        or_false, W.reach_stop stop, exists_eq_left, Dart.edge]
      exact eq_comm
termination_by span a (W.dart e)
decreasing_by exact W.shrink h

omit [DecidableEq V] in
/-- Every edge belongs to exactly one maximal chain: trace backward through the unique
predecessor. The span is bounded above, so backward extension terminates too. -/
private theorem exists_unique_first (N : ℕ) (hN : ∀ v, a v ≤ N) (e : W.Edge) :
    ∃! s, W.First s ∧ W.Reaches s e := by
  classical
  by_cases he : W.First e
  · refine ⟨e, ⟨he, .refl⟩, ?_⟩
    rintro s ⟨_,h⟩
    rcases h.cases_tail with hh | ⟨c,_,hc⟩
    · exact hh.symm
    · exact (he c hc).elim
  · obtain ⟨f,hf⟩ : ∃ f, W.Link f e := by simpa [First] using he
    obtain ⟨s, ⟨hs,hr⟩, huniq⟩ := exists_unique_first N hN f
    refine ⟨s, ⟨hs,hr.tail hf⟩, ?_⟩
    rintro t ⟨ht,hh⟩
    rcases hh.cases_tail with rfl | ⟨c,hr',hc⟩
    · exact (ht f hf).elim
    · exact huniq _ ⟨ht, W.prev_unique hc hf ▸ hr'⟩
termination_by N - span a (W.dart e)
decreasing_by
  have h₁ := W.shrink hf
  have h₂ : span a (W.dart f) ≤ N :=
    (Nat.sub_le ..).trans (max_le (hN _) (hN _))
  omega

end Wiring

/-- Every finite simple graph admits a partition of its edges into at most `2 * |V|`
nontrivial vertex-simple paths. At most six paths have an endpoint at any specified vertex.
The paths are given as lists in traversal order; the union and disjointness assertions refer
to their consecutive unordered edges. Empty vertex and edge sets are allowed. -/
theorem exists_stair_paths {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ P : Finset (List V), (∀ p ∈ P, 2 ≤ p.length ∧ p.Nodup) ∧
      (P : Set (List V)).PairwiseDisjoint pathEdges ∧ P.biUnion pathEdges = G.edgeFinset ∧
      (∀ v, (P.filter (fun p => p.head? = some v ∨ p.getLast? = some v)).card ≤ 6) ∧
      P.card ≤ 2 * Fintype.card V := by
  classical
  let a (v : V) := ((Fintype.equivFin V) v).val
  have ha : Function.Injective a := Fin.val_injective.comp (Fintype.equivFin V).injective
  have hN (v : V) : a v ≤ Fintype.card V := ((Fintype.equivFin V v).isLt).le
  obtain ⟨W⟩ := exists_wiring (G := G) a ha
  let T (e : W.Edge) := Classical.choice (W.exists_track ha e)
  let view (e : W.Edge) := (W.dart e).fst :: (W.dart e).snd :: (T e).rest
  let S := Finset.univ.filter W.First
  let P := S.image view
  have memS {s : W.Edge} : s ∈ S ↔ W.First s := by simp [S]
  have owner {s t e : W.Edge} (hs : s ∈ S) (ht : t ∈ S) (hr : W.Reaches s e) (hr' : W.Reaches t e) : s = t :=
    (W.exists_unique_first _ hN e).unique ⟨memS.mp hs,hr⟩ ⟨memS.mp ht,hr'⟩
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨by simp [view], (T s).simple⟩
  · intro p hp q hq hpq
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨e,hr,he⟩ := ((T s).exactEdges k).mp hk
    obtain ⟨f,hr',hf⟩ := ((T t).exactEdges k).mp hk'
    exact hpq (congrArg view (owner hs ht hr (W.edge_inj (hf.trans he.symm) ▸ hr')))
  · ext k
    rw [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨p,hp,hk⟩
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e,_,rfl⟩ := ((T s).exactEdges k).mp hk
      exact (W.dart e).edge_mem
    · intro hk
      obtain ⟨e,rfl⟩ := W.covers hk
      obtain ⟨s,⟨hs,hr⟩,_⟩ := W.exists_unique_first _ hN e
      exact ⟨view s, Finset.mem_image_of_mem _ (memS.mpr hs), ((T s).exactEdges _).mpr ⟨e,hr,rfl⟩⟩
  · intro v
    let A := S.filter fun e => (W.dart e).fst = v
    let B := S.filter fun e => (W.dart (T e).tip).snd = v
    have hA : A.card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn W.beginTag (fun _ _ => Finset.mem_univ _)
      intro s hs t ht hh
      obtain ⟨hs,hsv⟩ := Finset.mem_filter.mp hs
      obtain ⟨ht,htv⟩ := Finset.mem_filter.mp ht
      exact W.first_ext (memS.mp hs) (memS.mp ht) (hsv.trans htv.symm) hh
    have hB : B.card ≤ (Finset.univ : Finset (Bool × Fin 2)).card := by
      apply Finset.card_le_card_of_injOn (fun e => W.endTag (T e).tip) (fun _ _ => Finset.mem_univ _)
      intro s hs t ht hh
      obtain ⟨hs,hsv⟩ := Finset.mem_filter.mp hs
      obtain ⟨ht,htv⟩ := Finset.mem_filter.mp ht
      have he := W.last_ext (T s).stop (T t).stop (hsv.trans htv.symm) hh
      exact owner hs ht (T s).reaches (he ▸ (T t).reaches)
    have sub : P.filter (fun p => p.head? = some v ∨ p.getLast? = some v) ⊆ (A ∪ B).image view := by
      intro p hp
      obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
      apply Finset.mem_image_of_mem
      apply Finset.mem_union.mpr
      rcases hv with hh | hh
      · exact Or.inl (Finset.mem_filter.mpr ⟨hs, Option.some.inj hh⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hs, Option.some.inj ((T s).last?.symm.trans hh)⟩)
    calc _ ≤ (A ∪ B).card := (Finset.card_le_card sub).trans Finset.card_image_le
         _ ≤ A.card + B.card := Finset.card_union_le ..
         _ ≤ 6 := by simpa using Nat.add_le_add hA hB
  · have hS : S.card ≤ (Finset.univ : Finset (V × Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun e => ((W.dart e).fst, W.beginTag e)) (fun _ _ => Finset.mem_univ _)
      intro s hs t ht hh
      have h₁ := congrArg Prod.fst hh
      have h₂ := congrArg Prod.snd hh
      exact W.first_ext (memS.mp hs) (memS.mp ht) h₁ h₂
    exact Finset.card_image_le.trans (by simpa [Nat.mul_comm] using hS)

/-- The actual list of unordered edges, before taking a finset. -/
abbrev edgeList {V : Type*} (l : List V) : List (Sym2 V) := l.zipWith (fun x y => s(x,y)) l.tail

@[simp] theorem edgeList_toFinset {V : Type*} [DecidableEq V] (l : List V) :
    (edgeList l).toFinset = pathEdges l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      change (s(x,y) :: edgeList (y::l)).toFinset = _
      rw [List.toFinset_cons, ih, pathEdges_cons_cons]

private theorem vertex_mem_of_edge_mem {V : Type*} {l : List V} {v : V} {e : Sym2 V}
    (he : e ∈ edgeList l) (hv : v ∈ e) : v ∈ l := by
  induction l with
  | nil => cases he
  | cons x l ih =>
    cases l with
    | nil => cases he
    | cons y l =>
      rcases List.mem_cons.mp he with rfl | he
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih he)

/-- Vertex simplicity implies that taking `pathEdges` does not lose multiplicities. -/
theorem edgeList_nodup {V : Type*} {l : List V} (hl : l.Nodup) : (edgeList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    cases l with
    | nil => exact List.nodup_nil
    | cons y l =>
      obtain ⟨hx,ht⟩ := List.nodup_cons.mp hl
      exact List.nodup_cons.mpr ⟨fun he => hx (vertex_mem_of_edge_mem he (Sym2.mem_mk_left x y)), ih ht⟩

/-- A finset inclusion of consecutive edges gives the conventional adjacent-vertex predicate. -/
theorem isChain_of_pathEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {l : List V}
    (h : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) : l.IsChain G.Adj := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    cases l with
    | nil => exact .singleton _
    | cons y l =>
      exact .cons_cons (h _ (Finset.mem_insert_self ..)) (ih (fun e he => h e (Finset.mem_insert_of_mem he)))

/-- Occurrence-count version: counting every position in every edge list gives exactly one
for graph edges and zero for all other unordered pairs. In particular `IsChain` refers to the
original graph and `Nodup` to the original vertex type. -/
theorem exists_stair_paths_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ P : Finset (List V), (∀ p ∈ P, 2 ≤ p.length ∧ p.Nodup ∧ p.IsChain G.Adj) ∧
      (∀ e : Sym2 V, (∑ p ∈ P, (edgeList p).count e) = if e ∈ G.edgeSet then 1 else 0) ∧
      (∀ v, (P.filter (fun p => p.head? = some v ∨ p.getLast? = some v)).card ≤ 6) ∧
      P.card ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨P,hp,hd,hcov,hload,hsize⟩ := exists_stair_paths G
  have valid {p e} (h : p ∈ P) (he : e ∈ pathEdges p) : e ∈ G.edgeSet :=
    mem_edgeFinset.mp (hcov ▸ Finset.mem_biUnion.mpr ⟨p,h,he⟩)
  refine ⟨P, fun p h => ⟨(hp p h).1, (hp p h).2, isChain_of_pathEdges (fun _ => valid h)⟩, ?_, hload, hsize⟩
  intro e
  have count (p) (h : p ∈ P) : (edgeList p).count e = if e ∈ pathEdges p then 1 else 0 := by
    rw [(edgeList_nodup (hp p h).2).count, ← edgeList_toFinset]
    simp only [List.mem_toFinset]
  by_cases he : e ∈ G.edgeSet
  · rw [if_pos he]
    obtain ⟨p,hp',he'⟩ := Finset.mem_biUnion.mp (hcov.symm ▸ mem_edgeFinset.mpr he)
    rw [Finset.sum_eq_single_of_mem p hp', count p hp', if_pos he']
    intro q hq hqp
    rw [count q hq, if_neg (fun hh => Finset.disjoint_left.mp (hd hq hp' hqp) hh he')]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro p hp'
    rw [count p hp', if_neg (fun hh => he (valid hp' hh))]

end

end Erdos184.StairPaths
