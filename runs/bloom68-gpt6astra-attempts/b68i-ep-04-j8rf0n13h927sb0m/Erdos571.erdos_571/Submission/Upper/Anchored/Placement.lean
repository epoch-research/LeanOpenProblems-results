import Submission.Upper.Anchored.Layout

/-! # The fixed part of the heavy configuration

Both quotient parities and both remainder cases are represented by one map.
The right tree has its anchor at height `ell-r-1`. For odd quotients the left
anchor is the external vertex; for even quotients it is the other tree star.
-/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths
namespace Blocks

variable {V : Type*} [Fintype V] {J : SimpleGraph V} {c : J.Coloring (Fin 2)}
    {m q ell r : ℕ}

abbrev Place (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m ell r : ℕ) :=
  Unit ⊕ (TailTree J c ell r ⊕ (BmVertex J c m ⊕ BmVertex J c m))

/-- The three fixed sources: tree vertices, selected members of X, and fresh
members of Y. `Unit` denotes the external left anchor. -/
def place (he : 2 ≤ ell) (hr : r < ell) (hm : m = q * ell + r) :
    BmVertex J c m → Place J c m ell r
  | .inl v => if c v = 0 ∧ q % 2 = 1 then .inr (.inr (.inl (oldVertex v)))
      else .inr (.inl (TailTree.old v))
  | .inr (.inl (e, i)) =>
    if hi : q * ell ≤ i.val + 1 then
      .inr (.inl (TailTree.leg e ⟨m - 2 - i.val, by omega⟩))
    else if (q - (i.val + 1) / ell) % 2 = 1 then
      .inr (.inr (.inl (innerVertex e i)))
    else .inr (.inr (.inr (innerVertex e i)))
  | .inr (.inr a) => if a = 0 then
      if q % 2 = 1 then .inl () else .inr (.inl (TailTree.leftAnchor he))
    else .inr (.inl (TailTree.rightAnchor hr))

theorem place_injective (he : 2 ≤ ell) (hr : r < ell) (hm : m = q * ell + r) :
    Function.Injective (place (J := J) (c := c) he hr hm) := by
  rintro (v | (⟨e, i⟩ | a)) (w | (⟨f, j⟩ | b)) h
  all_goals try (fin_cases a)
  all_goals try (fin_cases b)
  all_goals simp only [place] at h
  all_goals try (split_ifs at h)
  all_goals try (simp only [TailTree.old, TailTree.leg, TailTree.leftAnchor, TailTree.rightAnchor,
    Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq,
    Fin.mk.injEq] at h)
  all_goals try contradiction
  all_goals try (rcases h with ⟨rfl, h⟩)
  all_goals try (subst w; rfl)
  all_goals try rfl
  all_goals try (have hij : i = j := Fin.ext (by omega); subst j; rfl)

/-- The coordinate of a target path vertex, placed in the small tree when it is
in the remainder leg (including its terminal junction). -/
theorem place_tail (he : 2 ≤ ell) (hr : r < ell) (hm : m = q * ell + r)
    (hm0 : 1 ≤ m) (e : OrientedEdge J c) (k : ℕ) (hk0 : 0 < k)
    (hkm : k < m) (hk : q * ell ≤ k) :
    place he hr hm (pathVertex (A := Fin 2) (k := m - 1) e ⟨k, by omega⟩) =
      .inr (.inl (TailTree.leg e ⟨m - 1 - k, by omega⟩)) := by
  have h0 : k ≠ 0 := by omega
  have hl : k ≠ m - 1 + 1 := by omega
  simp only [pathVertex, h0, hl, dite_false, place]
  have hi : k - 1 + 1 = k := by omega
  simp only [hi, hk, dite_true]
  congr 4 <;> omega

/-- The final rich-link endpoint lies in the last tree level, even when the
remainder is zero and it is the old right vertex itself. -/
def terminal (he : 2 ≤ ell) (hr : r < ell) (e : OrientedEdge J c) : TailTree J c ell r :=
  if h : r = 0 then TailTree.old e.val.2 else TailTree.leg e ⟨r - 1, by omega⟩

theorem terminal_depth (he : 2 ≤ ell) (hr : r < ell) (e : OrientedEdge J c) :
    TailTree.depth (terminal he hr e) = ell := by
  have hc : c e.val.2 ≠ 0 := by rw [e.property.2.2]; decide
  unfold terminal
  split_ifs with h
  · simp [TailTree.old, TailTree.depth, hc, h]
  · simp only [TailTree.leg, TailTree.depth]
    omega

theorem place_terminal (he : 2 ≤ ell) (hr : r < ell) (hm : m = q * ell + r)
    (hq : 1 ≤ q) (e : OrientedEdge J c) :
    place he hr hm (pathVertex (A := Fin 2) (k := m - 1) e ⟨q * ell, by
      have hp := Nat.mul_pos (by omega : 0 < q) (by omega : 0 < ell); omega⟩) =
      .inr (.inl (terminal he hr e)) := by
  have hp := Nat.mul_pos (by omega : 0 < q) (by omega : 0 < ell)
  have hc : c e.val.2 ≠ 0 := by rw [e.property.2.2]; decide
  by_cases h : r = 0
  · have hidx : (⟨q * ell, by omega⟩ : Fin ((m - 1) + 2)) = Fin.last ((m - 1) + 1) :=
      Fin.ext (by dsimp; omega)
    rw [hidx, pathVertex_last]
    simp [place, hc, terminal, h]
  · rw [place_tail he hr hm (by omega) e _ hp (by omega) le_rfl]
    simp only [terminal, h, dite_false]
    congr 4 <;> omega

/-- At a strict junction, the X/Y role is exactly the parity remaining before
the final Y endpoint. -/
theorem place_junction (he : 2 ≤ ell) (hr : r < ell) (hm : m = q * ell + r)
    (j : ℕ) (hj0 : 0 < j) (hjq : j < q) (e : OrientedEdge J c) :
    place he hr hm (pathVertex (A := Fin 2) (k := m - 1) e ⟨j * ell, by
      have hmul := Nat.mul_lt_mul_of_pos_right hjq (by omega : 0 < ell); omega⟩) =
      if (q - j) % 2 = 1 then
        .inr (.inr (.inl (pathVertex e ⟨j * ell, by
          have hmul := Nat.mul_lt_mul_of_pos_right hjq (by omega : 0 < ell); omega⟩)))
      else .inr (.inr (.inr (pathVertex e ⟨j * ell, by
        have hmul := Nat.mul_lt_mul_of_pos_right hjq (by omega : 0 < ell); omega⟩))) := by
  have hpos := Nat.mul_pos hj0 (by omega : 0 < ell)
  have hlt := Nat.mul_lt_mul_of_pos_right hjq (by omega : 0 < ell)
  have h0 : j * ell ≠ 0 := by omega
  have hl : j * ell ≠ m - 1 + 1 := by omega
  simp only [pathVertex, h0, hl, dite_false, place]
  have hsucc : j * ell - 1 + 1 = j * ell := by omega
  simp only [hsucc, show ¬q * ell ≤ j * ell by omega, dite_false,
    Nat.mul_div_left _ (by omega : 0 < ell)]

end Blocks
end Erdos571Proof.Anchored
