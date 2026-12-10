import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Ordered walk pairs and clean cycles

These facts use mathlib walks directly. A pair of walks with common ends is
read as a closed walk, traversing the second walk backwards. Positions in its
half-open index interval include every vertex of both walks, counting the
shared ends just once.
-/

namespace Erdos571.Theta
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x y z : V} {n k : ℕ}

abbrev Route (G : SimpleGraph V) (n : ℕ) (x y : V) := {w : G.Walk x y // w.length = n}

namespace Route

abbrev get (p : Route G n x y) (a : ℕ) := p.1.getVert a
@[simp] lemma get_zero (p : Route G n x y) : p.get 0 = x := p.1.getVert_zero
@[simp] lemma get_last (p : Route G n x y) : p.get n = y := (congrArg p.1.getVert p.2).symm.trans p.1.getVert_length
lemma adj (p : Route G n x y) {a : ℕ} (h : a < n) : G.Adj (p.get a) (p.get (a+1)) := p.1.adj_getVert_succ (h.trans_eq p.2.symm)

lemma ext_pos {p q : Route G n x y} (h : ∀ i ≤ n, p.get i = q.get i) : p = q :=
  Subtype.ext (Walk.ext_getVert_le_length (p.2.trans q.2.symm) fun i hi ↦ h i (p.2 ▸ hi))

/-- Subwalk at fixed positions, with explicitly named endpoints. -/
def cut (p : Route G n x y) (a m : ℕ) (h : a+m ≤ n) {v w : V}
    (hs : p.get a = v) (he : p.get (a+m) = w) : Route G m v w :=
  ⟨((p.1.drop a).take m).copy hs ((p.1.drop_getVert a m).trans he), by
    simp [p.2, min_eq_left (show m ≤ n-a by omega)]⟩

@[simp] lemma cut_get (p : Route G n x y) {a m : ℕ} {h : a+m ≤ n} {v w : V}
    {hs : p.get a = v} {he : p.get (a+m) = w} {i : ℕ} (hi : i ≤ m) :
    (p.cut a m h hs he).get i = p.get (a+i) := by simp [cut,get,min_eq_right hi]

/-- Concatenation of two walks with common ends, the second reversed. -/
def round (p q : Route G k x y) : Route G (2*k) x x :=
  ⟨p.1.append q.1.reverse, by simp [p.2,q.2,two_mul]⟩

lemma round_first (p q : Route G k x y) {i : ℕ} (h : i ≤ k) :
    (p.round q).get i = p.get i := by simp [get,round,Walk.getVert_append',p.2,h]

lemma round_second (p q : Route G k x y) {i : ℕ} (h : i ≤ k) :
    (p.round q).get (2*k-i) = q.get i := by
  simp only [get,round,Walk.getVert_append,p.2,if_neg (by omega : ¬2*k-i < k),Walk.getVert_reverse,q.2]
  congr 1; omega

/-- Distinct positions before closing the walk. -/
def Clean (p : Route G n x x) := Function.Injective (fun i : Fin n ↦ p.get i)

lemma Clean.pos {p : Route G n x x} (h : Clean p) {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : p.get i = p.get j) : i = j := congrArg Fin.val (h (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) he)

lemma round_inj_first (hk : 0 < k) {p q : Route G k x y} (h : Clean (p.round q))
    {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (e : p.get a = p.get b) : a = b :=
  h.pos (by omega) (by omega) (by simpa only [round_first _ _ ha,round_first _ _ hb] using e : (p.round q).get a = (p.round q).get b)

lemma round_disjoint {p q : Route G k x y} (h : Clean (p.round q)) {a b : ℕ}
    (ha : a < k) (hb₀ : 0 < b) (hb : b < k) : p.get a ≠ q.get b := by
  intro e
  have h' : (p.round q).get a = (p.round q).get (2*k-b) := by rwa [round_first _ _ ha.le,round_second _ _ hb.le]
  have := h.pos (by omega) (by omega) h'; omega

/-- The midpoint and the two oriented halves are recovered from the closed walk. -/
lemma round_injective (G : SimpleGraph V) (k : ℕ) (x : V) :
    Function.Injective (fun p : Σ y, Route G k x y × Route G k x y ↦ p.2.1.round p.2.2) := by
  rintro ⟨y,p,q⟩ ⟨y',p',q'⟩ he
  change p.round q = p'.round q' at he
  have hh := congrArg (fun w : Route G (2*k) x x ↦ w.get k) he
  obtain rfl : y = y' := by simpa only [round_first _ _ le_rfl,get_last] using hh
  have hp : p = p' := ext_pos fun i hi ↦ by
    simpa only [round_first _ _ hi] using congrArg (fun w : Route G (2*k) x x ↦ w.get i) he
  have hq : q = q' := ext_pos fun i hi ↦ by
    simpa only [round_second _ _ hi] using congrArg (fun w : Route G (2*k) x x ↦ w.get (2*k-i)) he
  cases hp; cases hq; rfl

end Route

/-- A convenient union bound for a finite family of sets covering `s`. -/
lemma card_le_sum_cover {A I : Type*} [Fintype I] (s : Finset A) (f : I → Finset A)
    (hf : ∀ a ∈ s, ∃ i, a ∈ f i) : s.card ≤ ∑ i, (f i).card := by
  classical
  exact (card_le_card (t := univ.biUnion f) (fun a ha ↦ by simpa using hf a ha)).trans card_biUnion_le

end Erdos571.Theta
