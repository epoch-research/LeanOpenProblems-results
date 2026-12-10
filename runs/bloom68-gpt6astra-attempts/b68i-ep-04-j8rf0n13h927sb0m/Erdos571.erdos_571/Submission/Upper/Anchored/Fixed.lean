import Submission.Upper.Anchored.Placement

/-! # Evaluating the fixed quotient/remainder configuration in a host -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths
namespace Blocks

variable {V W : Type*} [Fintype V] {J : SimpleGraph V} {c : J.Coloring (Fin 2)}
    {m q ell r : ℕ} {G : SimpleGraph W}

def evaluate (v : W) (t : TailTree J c ell r → W) (x y : BmVertex J c m → W) :
    Place J c m ell r → W := Sum.elim (fun _ => v) (Sum.elim t (Sum.elim x y))

theorem evaluate_injective (v : W) (t : TailTree J c ell r → W) (x y : BmVertex J c m → W)
    (ht : Function.Injective t) (hx : Function.Injective x) (hy : Function.Injective y)
    (hvt : ∀ a, v ≠ t a) (hvx : ∀ a, v ≠ x a) (hvy : ∀ a, v ≠ y a)
    (htx : ∀ a b, t a ≠ x b) (hty : ∀ a b, t a ≠ y b) (hxy : ∀ a b, x a ≠ y b) :
    Function.Injective (evaluate v t x y) := by
  apply (Function.injective_of_subsingleton (fun _ : Unit => v)).sumElim
  · apply ht.sumElim (hx.sumElim hy hxy)
    rintro a (b | b)
    · exact htx a b
    · exact hty a b
  · rintro _ (a | (a | a))
    · exact hvt a
    · exact hvx a
    · exact hvy a

theorem fixed_edge_tail (he : 2 ≤ ell) (hm : 1 ≤ m) (hql : q * ell ≤ m)
    (e : OrientedEdge J c) (i : Fin ((m - 1) + 1))
    (h0 : pathVertex e i.castSucc ∈ fixed J c m q ell)
    (h1 : pathVertex e i.succ ∈ fixed J c m q ell) : q * ell ≤ i.val := by
  rw [path_fixed_iff hm hql] at h0 h1
  dsimp at h0 h1
  by_contra hn
  have hi : i.val % ell = 0 := h0.resolve_left hn
  have hi' : (i.val + 1) % ell = 0 := by
    rcases h1 with h1 | h1
    · have hh : i.val + 1 = q * ell := by omega
      simp [hh]
    · exact h1
  have hd : ell ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_of_mod_eq_zero hi)).mpr (Nat.dvd_of_mod_eq_zero hi')
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

/-- Every fixed-fixed target edge is a spoke or belongs to a remainder leg. -/
theorem fixed_edge_image (he : 2 ≤ ell) (hr : r < ell) (hm : m = q * ell + r)
    (hq : 1 ≤ q) (v : W) (t : TailTree J c ell r → W) (x y : BmVertex J c m → W)
    (ht : ∀ a, a ≠ TailTree.root hr →
      G.Adj (t (TailTree.parent he hr a)) (t a))
    (hx : ∀ a, G.Adj (x a) v)
    (a b : BmVertex J c m) (ha : a ∈ fixed J c m q ell) (hb : b ∈ fixed J c m q ell)
    (hab : (Bm J c m).Adj a b) :
    G.Adj (evaluate v t x y (place he hr hm a)) (evaluate v t x y (place he hr hm b)) := by
  have hmul : 0 < q * ell := Nat.mul_pos (by omega) (by omega)
  have hm0 : 1 ≤ m := by omega
  have hql : q * ell ≤ m := by omega
  have hspoke (u : V) : G.Adj
      (evaluate v t x y (place he hr hm (oldVertex u)))
      (evaluate v t x y (place he hr hm (anchorVertex (c u)))) := by
    have htree := (ht (TailTree.old u) (by simp [TailTree.old, TailTree.root])).symm
    by_cases hc : c u = 0
    · by_cases hqodd : q % 2 = 1
      · simpa [place, hc, hqodd, evaluate] using hx (oldVertex u)
      · simpa [place, hc, hqodd, evaluate, TailTree.parent, TailTree.old] using htree
    · have hc1 : c u = 1 := by have := (c u).isLt; apply Fin.ext; omega
      simpa [place, hc, hc1, evaluate, TailTree.parent, TailTree.old] using htree
  have hpath (e : OrientedEdge J c) (i : Fin ((m - 1) + 1))
      (hi0 : pathVertex e i.castSucc ∈ fixed J c m q ell)
      (hi1 : pathVertex e i.succ ∈ fixed J c m q ell) :
      G.Adj (evaluate v t x y (place he hr hm (pathVertex e i.castSucc)))
        (evaluate v t x y (place he hr hm (pathVertex e i.succ))) := by
    have hk := fixed_edge_tail he hm0 hql e i hi0 hi1
    have hipos : 0 < i.val := by omega
    have him : i.val < m := by omega
    have hplace0 := place_tail he hr hm hm0 e i.val hipos him hk
    let node : TailTree J c ell r := TailTree.leg e ⟨m - 1 - i.val, by omega⟩
    have hnode := (ht node (by simp [node, TailTree.leg, TailTree.root])).symm
    by_cases hi : i.val + 1 = m
    · have hlast : i.succ = Fin.last ((m - 1) + 1) := Fin.ext (by dsimp; omega)
      have hc : c e.val.2 ≠ 0 := by rw [e.property.2.2]; decide
      rw [hlast, pathVertex_last]
      rw [show place he hr hm (pathVertex e i.castSucc) = .inr (.inl node) from hplace0]
      simpa [evaluate, place, hc, node, TailTree.parent, TailTree.leg,
        show m - 1 - i.val = 0 by omega] using hnode
    · have hplace1 := place_tail he hr hm hm0 e (i.val + 1) (by omega) (by omega) (by omega)
      rw [show place he hr hm (pathVertex e i.castSucc) = .inr (.inl node) from hplace0]
      rw [show place he hr hm (pathVertex e i.succ) =
        .inr (.inl (TailTree.leg e ⟨m - 1 - (i.val + 1), by omega⟩)) from hplace1]
      have hpar : TailTree.parent he hr node = TailTree.leg e ⟨m - 1 - (i.val + 1), by omega⟩ := by
        simp only [node, TailTree.parent, TailTree.leg, show m - 1 - i.val ≠ 0 by omega, dite_false]
        congr 3 <;> omega
      simpa only [hpar, evaluate, Sum.elim_inr, Sum.elim_inl] using hnode
  rcases (Bm_adj_iff a b).mp hab with ⟨e, i, h | h⟩ | ⟨u, h | h⟩
  · rcases h with ⟨rfl, rfl⟩
    exact hpath e i ha hb
  · rcases h with ⟨rfl, rfl⟩
    exact (hpath e i hb ha).symm
  · rcases h with ⟨rfl, rfl⟩
    exact hspoke u
  · rcases h with ⟨rfl, rfl⟩
    exact (hspoke u).symm

/-- Each block junction lies on its specified side of the auxiliary complete
relation. In particular `Y` is a leaf-endpoint set, not a distance sphere. -/
theorem multiple_side (he : 2 ≤ ell) (hr : r < ell) (hm : m = q * ell + r)
    (hq : 1 ≤ q) (v : W) (t : TailTree J c ell r → W) (x y : BmVertex J c m → W)
    (X Y : Finset W) (hx : ∀ a, x a ∈ X) (hy : ∀ a, y a ∈ Y)
    (hleaf : ∀ a, TailTree.depth a = ell → t a ∈ Y)
    (e : OrientedEdge J c) (j : ℕ) (hj : j ≤ q) :
    let a := pathVertex (A := Fin 2) (k := m - 1) e ⟨j * ell, by
      have hpos := Nat.mul_pos (by omega : 0 < q) (by omega : 0 < ell)
      have hmul := Nat.mul_le_mul_right ell hj; omega⟩
    ((q - j) % 2 = 1 → evaluate v t x y (place he hr hm a) ∈ X) ∧
      ((q - j) % 2 ≠ 1 → evaluate v t x y (place he hr hm a) ∈ Y) := by
  dsimp only
  by_cases hj0 : j = 0
  · subst j
    have hidx : (⟨0 * ell, by
        have hpos := Nat.mul_pos (by omega : 0 < q) (by omega : 0 < ell); omega⟩ :
        Fin ((m - 1) + 2)) = 0 := Fin.ext (by simp)
    rw [hidx, pathVertex_zero]
    have hc := e.property.2.1
    constructor
    · intro hodd
      simp only [Nat.sub_zero] at hodd
      simpa [place, hc, hodd, evaluate] using hx (oldVertex e.val.1)
    · intro heven
      simp only [Nat.sub_zero] at heven
      have hh := hleaf (TailTree.old e.val.1) (by simp [TailTree.old, TailTree.depth, hc])
      simpa [place, hc, heven, evaluate] using hh
  by_cases hjq : j = q
  · subst j
    rw [place_terminal he hr hm hq]
    constructor
    · simp
    · intro _
      exact hleaf (terminal he hr e) (terminal_depth he hr e)
  · rw [place_junction he hr hm j (by omega) (by omega)]
    constructor
    · intro hodd
      simpa only [hodd, if_true, evaluate, Sum.elim_inr, Sum.elim_inl] using hx
        (pathVertex e ⟨j * ell, by
          have hmul := Nat.mul_lt_mul_of_pos_right (by omega : j < q) (by omega : 0 < ell); omega⟩)
    · intro heven
      simpa only [heven, if_false, evaluate, Sum.elim_inr] using hy
        (pathVertex e ⟨j * ell, by
          have hmul := Nat.mul_lt_mul_of_pos_right (by omega : j < q) (by omega : 0 < ell); omega⟩)

end Blocks
end Erdos571Proof.Anchored
