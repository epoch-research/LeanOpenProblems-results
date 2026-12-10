import Submission.NonFano.CBBase

/-! Absolute bounds for failed cone samples. The encodings retain an actual common
neighbor of a bad pair precisely in the two events charged to the weighted count `W`. -/

namespace NonFano.CB
noncomputable section
open scoped Classical
open Finset SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}

private def tag {a b : V} (h : codegree G a b ≠ 1) : ↥(badPairs G) :=
  ⟨(a,b), mem_filter.mpr ⟨mem_univ _,h⟩⟩

private abbrev Wedge (G : SimpleGraph V) := (p : ↥(badPairs G)) × G.commonNeighbors p.1.1 p.1.2

private def wedge {a b z : V} (h : codegree G a b ≠ 1) (ha : G.Adj a z) (hb : G.Adj b z) :
    Wedge G := ⟨tag h, ⟨z, ha, hb⟩⟩

private theorem card_wedge : Fintype.card (Wedge G) = W G := by
  rw [Fintype.card_sigma]
  exact sum_coe_sort _ (fun p : V × V => codegree G p.1 p.2)

private theorem wedge_inj {a b z a' b' z' : V} {h : codegree G a b ≠ 1} {h' : codegree G a' b' ≠ 1}
    {ha : G.Adj a z} {hb : G.Adj b z} {ha' : G.Adj a' z'} {hb' : G.Adj b' z'}
    (e : wedge h ha hb = wedge h' ha' hb') : a = a' ∧ b = b' ∧ z = z' :=
  ⟨congrArg (fun c : Wedge G => c.1.1.1) e, congrArg (fun c : Wedge G => c.1.1.2) e,
   congrArg (fun c : Wedge G => c.2.1) e⟩

variable (D : ∀ u, G.degree u ≤ d) (t : Order3)
include D

/-- A collision leaves only two free axis slots. -/
private theorem collisions : count (fun s : Sample G => axis s (t 0) = axis s (t 1)) ≤
    Fintype.card V ^ 2 * d^2 := by
  let f (s : Sample G) (_ : axis s (t 0) = axis s (t 1)) : V × V × Fin d × Fin d :=
    (root s, s.2, slot D (spoke s (t 0)), slot D (spoke s (t 2)))
  have H := count_encode f (by
    intro s r hs hr e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨hu,hw,e0,e2⟩ := e
    have h0 := unslot hu e0
    exact sample_ext t hu hw h0 (hs.symm.trans (h0.trans hr)) (unslot hu e2))
  refine H.trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Bad axis pair: charge the root as its common neighbor. -/
private theorem bad_axes : count (fun s : Sample G => codegree G (axis s (t 0)) (axis s (t 1)) ≠ 1) ≤
    W G * d * Fintype.card V := by
  let f (s : Sample G) (h : codegree G (axis s (t 0)) (axis s (t 1)) ≠ 1) : Wedge G × Fin d × V :=
    (wedge h (spoke s (t 0)).symm (spoke s (t 1)).symm, slot D (spoke s (t 2)), s.2)
  have H := count_encode f (by
    intro s r _ _ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨h0,h1,hu⟩ := wedge_inj e.1
    exact sample_ext t hu e.2.2 h0 h1 (unslot hu e.2.1))
  refine H.trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, card_wedge]; ring

/-- Failed test against an axis: remember the ordered bad pair, the root slot
relative to the axis, and the two remaining axis slots relative to the root. -/
private theorem bad_hit : count (fun s : Sample G => codegree G s.2 (axis s (t 0)) ≠ 1) ≤
    Ecount G * d^3 := by
  let f (s : Sample G) (h : codegree G s.2 (axis s (t 0)) ≠ 1) :
      ↥(badPairs G) × Fin d × Fin d × Fin d :=
    (tag h, slot D (spoke s (t 0)).symm, slot D (spoke s (t 1)), slot D (spoke s (t 2)))
  have H := count_encode f (by
    intro s r _ _ e
    simp only [f, Prod.mk.injEq] at e
    have hw := congrArg (fun p : ↥(badPairs G) => p.1.1) e.1
    have h0 := congrArg (fun p : ↥(badPairs G) => p.1.2) e.1
    have hu := unslot h0 e.2.1
    exact sample_ext t hu hw h0 (unslot hu e.2.2.1) (unslot hu e.2.2.2))
  refine H.trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Ecount]; ring

omit D

/-- Equality to a specified cone vertex leaves no choice for the test vertex. -/
private theorem eq_vertex (v : Cone G → V) : count (fun s : Sample G => s.2 = v s.1) ≤ mass G := by
  apply le_trans _ card_cone.le
  exact count_encode (fun s _ => s.1) (fun s r hs hr e => Prod.ext e (hs.trans ((congrArg v e).trans hr.symm)))

include D

private theorem adj_vertex (v : Cone G → V) : count (fun s : Sample G => G.Adj (v s.1) s.2) ≤
    mass G * d := by
  let f (s : Sample G) (h : G.Adj (v s.1) s.2) : Cone G × Fin d := (s.1, slot D h)
  have H := count_encode f (by
    intro s r _ _ e
    simp only [f, Prod.mk.injEq] at e
    exact Prod.ext e.1 (unslot (congrArg v e.1) e.2))
  simpa only [Fintype.card_prod, card_cone, Fintype.card_fin] using H

/-- Bad pair of chosen points: the test vertex is a common neighbor of this bad
pair. Two slots recover the first two axes; their codegree-one test recovers the
root *without* spending a slot. Only one further axis slot is needed. -/
private theorem bad_meets : count (fun s : Sample G => badMeet s (t 0) (t 1)) ≤ W G * d^3 := by
  let f (s : Sample G) (h : badMeet s (t 0) (t 1)) : Wedge G × Fin d × Fin d × Fin d :=
    (wedge h.2.2.2 (meet_mem h.2.1).1.symm (meet_mem h.2.2.1).1.symm,
     slot D (meet_mem h.2.1).2.symm, slot D (meet_mem h.2.2.1).2.symm, slot D (spoke s (t 2)))
  have H := count_encode f (by
    intro s r hs hr e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨hp,hq,hw⟩ := wedge_inj e.1
    have h0 := unslot hp e.2.1
    have h1 := unslot hq e.2.2.1
    have hu := common_eq hs.1 ⟨(spoke s (t 0)).symm, (spoke s (t 1)).symm⟩
      (y := root r) (by rw [h0,h1]; exact ⟨(spoke r (t 0)).symm, (spoke r (t 1)).symm⟩)
    exact sample_ext t hu hw h0 h1 (unslot hu e.2.2.2))
  refine H.trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fin, card_wedge]; ring

omit D

private theorem add_or {α : Type*} [Fintype α] {P Q : α → Prop} {a b : ℕ}
    (hP : count P ≤ a) (hQ : count Q ≤ b) : count (fun s => P s ∨ Q s) ≤ a+b :=
  (count_or P Q).trans (Nat.add_le_add hP hQ)

include D

/-- Union bound over the tests and all six orderings of the axes. -/
theorem failures_le (hd : 1 ≤ d) : count (fun s : Sample G => ¬Good s) ≤ error G d := by
  let n := Fintype.card V
  let k := n^2*d^2 + (W G*d*n + (Ecount G*d^3 + (mass G + (mass G +
    (mass G*d + (mass G*d + W G*d^3))))))
  have H (o : Order3) : count (fun s : Sample G => fault s (o 0) (o 1)) ≤ k :=
    add_or (collisions D o) (add_or (bad_axes D o) (add_or (bad_hit D o)
      (add_or (eq_vertex (fun c => c.1)) (add_or (eq_vertex (fun c => (c.2 (o 0)).1))
      (add_or (adj_vertex D (fun c => c.1)) (add_or (adj_vertex D (fun c => (c.2 (o 0)).1))
      (bad_meets D o)))))))
  have h := (count_mono (fun (s : Sample G) (hs : ¬Good s) => blame hs)).trans
    (count_exists_le _ k H)
  have hc : Fintype.card Order3 = 6 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
  rw [hc] at h
  have m := mass_le D
  have h3 : mass G ≤ n*d^4 := m.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide : 3 ≤ 4)))
  have h4 : mass G*d ≤ n*d^4 := (Nat.mul_le_mul_right d m).trans_eq (by dsimp [n]; ring)
  calc
    _ ≤ 6*k := h
    _ ≤ 6*(n^2*d^2 + (W G*d*n + (Ecount G*d^3 + (n*d^4 + (n*d^4 +
        (n*d^4 + (n*d^4 + W G*d^3))))))) := by dsimp only [k]; gcongr
    _ ≤ error G d := by dsimp only [error,n]; ring_nf; omega

end
end NonFano.CB
