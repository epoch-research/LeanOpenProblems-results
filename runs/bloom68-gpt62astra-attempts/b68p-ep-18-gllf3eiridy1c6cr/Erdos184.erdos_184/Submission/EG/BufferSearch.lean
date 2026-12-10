import Submission.EG.BufferScales
import Submission.EG.BufferRefine

/-! # Comparable robust child in the multiscale search

We carry a positive density margin for each as-yet unexamined width. Thus the
chain can be explored from the top down: even its next child already has the
required order. If it is not comparable, its parent's order drops by a factor
of `ratio`. This cannot happen `rounds n` times. -/

namespace EG.Buffer
open Finset

/-- At level `i` the boundary budget of the *parent* is still measured at the
lower width. The new child is certified at the next width. -/
structure Located (V : Vs) (E : Ed) (n i : ℕ) (P Q X : Vs) : Prop where
  level : i < rounds n
  parent : P ⊆ V
  removed : X ⊆ V
  apart : Disjoint P X
  child : Q ⊆ P
  large : n < gain n * Q.card
  comparable : P.card ≤ ratio * Q.card
  strong : Robust Q (inside E Q) (betaDen n) (width n (i+1))
  sep : betaDen n * X.card ≤ i * lg n * n
  thin : (fringe E V P X).card ≤ i * width n i * lg n * n

private structure State (V : Vs) (E : Ed) (n i d : ℕ) (P X : Vs) : Prop where
  level : i+d = rounds n
  part : P ⊆ V
  removed : X ⊆ V
  apart : Disjoint P X
  sep : betaDen n * X.card ≤ i * lg n * n
  thin : (fringe E V P X).card ≤ i * width n i * lg n * n
  shrink : ratio^i * P.card ≤ n
  dense : (betaDen n * n + d*margin n) * P.card < gain n * betaDen n * (inside E P).card

private theorem large_of_dense {n d : ℕ} {P : Vs} {E : Ed}
    (hd : (betaDen n * n + d*margin n) * P.card < gain n * betaDen n * (inside E P).card) :
    n < gain n * P.card := by
  by_contra! h
  have hcard : (inside E P).card ≤ P.card*P.card := cross_card_le E P P
  nlinarith only [hd, Nat.mul_le_mul_left (gain n * betaDen n) hcard,
    Nat.mul_le_mul_right (betaDen n * P.card) h, Nat.zero_le (d*margin n*P.card)]

private theorem search {V : Vs} {E : Ed} {n : ℕ} (hV : V.card = n) (hk : 2 ≤ lg n) (d : ℕ) :
    ∀ i P X, State V E n i d P X → ∃ i P Q X, Located V E n i P Q X := by
  induction d with
  | zero =>
    intro i P X st
    have hl := large_of_dense st.dense
    have hi : i = rounds n := by simpa using st.level
    have hh := Nat.mul_le_mul_right P.card (enough_rounds hk)
    rw [← hi] at hh
    exact False.elim (hl.not_ge (hh.trans st.shrink))
  | succ d ih =>
    intro i P X st
    have hl := st.level
    have hi : i+1 ≤ rounds n := by omega
    have hp : P.card ≤ n := hV ▸ card_le_card st.part
    have hw := width_mono n hi
    have localCost : gain n * (betaDen n * width n (i+1) + n) * charge P.card ≤ margin n * P.card := by
      calc
        _ ≤ gain n * (betaDen n * width n (rounds n) + n) * (lg n * P.card) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)) (charge_le hp)
        _ = _ := by unfold margin; ring
    have hd : (betaDen n*n + d*margin n)*P.card +
        gain n * (betaDen n * width n (i+1) + n) * charge P.card <
        gain n * betaDen n * (inside E P).card := calc
      _ ≤ (betaDen n*n + d*margin n)*P.card + margin n * P.card := Nat.add_le_add_left localCost _
      _ = (betaDen n*n + (d+1)*margin n)*P.card := by ring
      _ < _ := st.dense
    obtain ⟨Q,Y,w⟩ := refine_dense E P hp hd
    by_cases good : P.card ≤ ratio*Q.card
    · exact ⟨i,P,Q,X,hi,st.part,st.removed,st.apart,w.child,large_of_dense w.dense,
        good,w.robust,st.sep,st.thin⟩
    apply ih (i+1) Q (X ∪ Y)
    have hcap := (charge_le hp).trans (Nat.mul_le_mul_left (lg n) hp)
    refine ⟨by omega,w.child.trans st.part,union_subset st.removed (w.removed.trans st.part),
      disjoint_union_right.mpr ⟨st.apart.mono_left w.child,w.apart⟩,?_,?_,?_,w.dense⟩
    · calc
        _ ≤ betaDen n * (X.card + Y.card) := Nat.mul_le_mul_left _ (card_union_le ..)
        _ = _ := Nat.mul_add ..
        _ ≤ i*lg n*n + lg n*n := Nat.add_le_add st.sep (w.sep.trans hcap)
        _ = _ := by ring
    · have hm : i * width n i * lg n * n ≤ i * width n (i+1) * lg n * n := by
        gcongr; exact width_mono n (Nat.le_succ i)
      calc
        _ ≤ _ := fringe_card_nested w.child
        _ ≤ i * width n (i+1) * lg n * n + width n (i+1)*(lg n*n) :=
          Nat.add_le_add (st.thin.trans hm) (w.thin.trans (Nat.mul_le_mul_left _ hcap))
        _ = _ := by ring
    · calc
        _ = ratio^i * (ratio*Q.card) := by rw [pow_succ,Nat.mul_assoc]
        _ ≤ ratio^i * P.card := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := st.shrink

/-- Unpaid search in the original induced graphs, with a boundary certificate
at the preceding width. -/
theorem locate {n : ℕ} (hn : 0 < n) (hk : 2^100 ≤ lg n) {V : Vs} {E : Ed}
    (hV : V.card = n) (hon : On V E) (hd : n^2 ≤ E.card*(lg n)^4) :
    ∃ i P Q X, Located V E n i P Q X := by
  apply search hV (by omega) (rounds n) 0 V ∅
  refine ⟨by simp, Subset.rfl, empty_subset _, by simp, by simp, by simp, by simp [hV], ?_⟩
  rw [hV,inside_on_eq hon]
  calc
    _ < (betaDen n*n + betaDen n*n)*n := Nat.mul_lt_mul_of_pos_right
      (Nat.add_lt_add_left (margins_small hn.ne' hk) _) hn
    _ = (2*betaDen n)*n^2 := by ring
    _ ≤ (2*betaDen n)*(E.card*(lg n)^4) := Nat.mul_le_mul_left _ hd
    _ = _ := by unfold gain; ring

end EG.Buffer
