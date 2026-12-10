import Submission.Upper.Avoidance
import Submission.Upper.CommonLeaves

/-!
# A quantified rich-tree extraction theorem

This file assembles the finite, audited argument: high-degree columns, many
paths, bounded avoidance, a common prefix, walk thresholds, an injective
complete tree, dense leaves, and a common-leaf subtree disjoint from the
surviving rows. No extraction or path-count axiom is assumed.

The parameters are natural numbers and all losses are explicit. `X` should be
the row set **after** removing forbidden vertices; column degrees are computed
against precisely this `X`. A height `a+1` tree is extracted from paths of length
`p+a+1`. The final inequality is a division-free positive-fraction estimate.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper

open Finset Function SimpleGraph CompleteTree

/-- Columns of relation degree at least `q`, with the degree recomputed in `X`. -/
def highColumns {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (Y : Finset B) (R : A → B → Prop) [DecidableRel R] (q : ℕ) : Finset B :=
  Y.filter (fun y => q ≤ (X.filter (fun x => R x y)).card)

/-- Dense rows leave a row with many high-degree columns. The strict inequality
is a convenient integral form with arbitrary fixed-factor slack. -/
theorem exists_row_high_columns {A B : Type*} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (Y : Finset B) (R : A → B → Prop) [DecidableRel R]
    (r q t : ℕ) (hrow : ∀ x ∈ X, r ≤ (Y.filter (R x)).card)
    (hgap : X.card * t + Y.card * q < X.card * r) :
    ∃ x ∈ X, t < ((highColumns X Y R q).filter (R x)).card := by
  classical
  let U := highColumns X Y R q
  let W := Y.filter (fun y => ¬ q ≤ (X.filter (fun x => R x y)).card)
  have htotal : X.card * r ≤ ∑ y ∈ Y, (X.filter (fun x => R x y)).card := by
    rw [← sum_row_eq_sum_column X Y R]
    calc
      X.card * r = ∑ _x ∈ X, r := by simp
      _ ≤ _ := sum_le_sum hrow
  have hW : (∑ y ∈ W, (X.filter (fun x => R x y)).card) ≤ Y.card * q := by
    calc
      _ ≤ ∑ _y ∈ W, q := by
        apply sum_le_sum
        intro y hy
        exact Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hy).2)
      _ = W.card * q := by simp
      _ ≤ Y.card * q := Nat.mul_le_mul_right _ (card_filter_le _ _)
  by_contra hn
  push Not at hn
  have hU : (∑ y ∈ U, (X.filter (fun x => R x y)).card) ≤ X.card * t := by
    rw [← sum_row_eq_sum_column X U R]
    calc
      _ ≤ ∑ _x ∈ X, t := sum_le_sum fun x hx => hn x hx
      _ = _ := by simp
  have hsplit : (∑ y ∈ U, (X.filter (fun x => R x y)).card) +
      (∑ y ∈ W, (X.filter (fun x => R x y)).card) =
      ∑ y ∈ Y, (X.filter (fun x => R x y)).card :=
    sum_filter_add_sum_filter_not _ _ _
  omega

/-- **Finite rich-tree extraction.**

* `r` is a row-degree lower bound; `q` is the high-column threshold.
* `t+1` is the number of high-column terminals supplied by pigeonhole.
* `Q` counts actual injective paths per related pair.
* `p+a+1` is the path length; `a+1` is the tree height.
* `M` includes the entire forbidden-vertex and complete-tree budget.

The resulting tree is a genuine subgraph copy, avoids `Z`, and every leaf is
related to every surviving row. The row set avoids all tree vertices. The last
inequality records the quantitative positive-fraction loss, including the
bounded deletion of tree vertices. -/
theorem rich_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y Z : Finset V) (R : V → V → Prop) [DecidableRel R]
    (b D a p Δ M r q t Q : ℕ)
    (hb : 1 ≤ b) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hXZ : ∀ x ∈ X, x ∉ Z)
    (hrow : ∀ x ∈ X, r ≤ (Y.filter (R x)).card)
    (hcolumn_gap : X.card * t + Y.card * q < X.card * r)
    (hpaths : ∀ x ∈ X, ∀ y ∈ Y, R x y →
      Q ≤ FPath.countBetween G (p + a + 1) x y)
    (hpath_gap : Z.card * (p + a + 1) * Δ ^ (p + a) +
      Δ ^ p * ((a + 1) * M * Δ ^ a) < Q * (t + 1))
    (hbudget : Z.card + size D (a + 1) ≤ M)
    (hleaf_gap : X.card * leafThreshold b D (a + 1) < q * D ^ (a + 1)) :
    ∃ (f : (CompleteTree.graph b (a + 1)).Copy G) (X' : Finset V),
      X' ⊆ X ∧ (∀ s, f s ∉ Z) ∧
      (∀ x ∈ X', ∀ s, x ≠ f s) ∧
      (∀ x ∈ X', ∀ w, R x (f (leaf b (a + 1) w))) ∧
      (∀ w, f (leaf b (a + 1) w) ∈ Y) ∧
      q * D ^ (a + 1) ≤ X.card * leafThreshold b D (a + 1) +
        D ^ (a + 1) * (size D (a + 1) ^ size b (a + 1)) *
          (X'.card + size b (a + 1)) := by
  classical
  let Y' := highColumns X Y R q
  obtain ⟨x, hx, hxt⟩ := exists_row_high_columns X Y R r q t hrow hcolumn_gap
  let S := Y'.filter (R x)
  have hS : t + 1 ≤ S.card := hxt
  have hbundles : Q * (t + 1) ≤ FWalk.countTo G Y' (p + a + 1) x := by
    calc
      Q * (t + 1) ≤ Q * S.card := Nat.mul_le_mul_left _ hS
      _ ≤ FWalk.countTo G S (p + a + 1) x := by
        apply FWalk.mul_card_le_countTo
        intro y hy
        rcases mem_filter.mp hy with ⟨hy, hR⟩
        have hyY : y ∈ Y := (mem_filter.mp hy).1
        exact (hpaths x hx y hyY hR).trans (FPath.countBetween_le_walk _ _ _)
      _ ≤ FWalk.countTo G Y' (p + a + 1) x :=
        FWalk.countTo_mono (filter_subset _ _) _ _
  let G₀ := avoidGraph G Z
  have hΔ₀ : ∀ v, G₀.degree v ≤ Δ := fun v => (degree_avoid_le Z v).trans (hΔ v)
  have hgood : Δ ^ p * ((a + 1) * M * Δ ^ a) <
      FWalk.countTo G₀ Y' (p + (a + 1)) x := by
    have hbad := FWalk.countTo_le_bad_add_avoid Y' Z Δ hΔ (p + a) x (hXZ x hx)
    change FWalk.countTo G Y' (p + a + 1) x ≤
      Z.card * (p + a + 1) * Δ ^ (p + a) +
        FWalk.countTo G₀ Y' (p + a + 1) x at hbad
    rw [← Nat.add_assoc]
    omega
  obtain ⟨u, hu⟩ := FWalk.exists_rich_tail Y' M Δ hΔ₀ p a x hgood
  have hM : 0 < M := (size_pos D (a + 1)).trans_le (by omega)
  have huZ : u.val.finish ∉ Z :=
    not_mem_of_mem_rich_avoid Y' Z M a hM u.val.finish hu
  have huG : u.val.finish ∈ rich G Y' M (a + 1) :=
    rich_mono (avoidGraph_le G Z) Y' M (a + 1) hu
  obtain ⟨φ, _, hφZ, hφY⟩ := CompleteTree.embed_of_rich G D (a + 1) M Y' Z
    u.val.finish huZ huG hbudget
  have hcol : ∀ w : Fin (a + 1) → Fin D,
      q ≤ (X.filter (fun x => R x (φ (leaf D (a + 1) w)))).card := by
    intro w
    exact (mem_filter.mp (hφY w)).2
  obtain ⟨f, X', hX', hdisj, hrel, him, hleaves, _, hquant⟩ :=
    common_subtree_of_dense_columns G b D (a + 1) hb φ X R q hcol hleaf_gap
  refine ⟨f, X', hX', ?_, hdisj, hrel, ?_, hquant⟩
  · intro s
    obtain ⟨s', hs⟩ := him s
    rw [hs]
    exact hφZ s'
  · intro w
    obtain ⟨z, hz⟩ := hleaves w
    rw [hz]
    exact (mem_filter.mp (hφY z)).1


/-- Convert the finite common-row inequality into a positive-fraction bound.
Here `A` is an inverse density parameter, `C` bounds the number of candidate
subtrees, and `B` is the number of vertices deleted from the selected fiber. -/
theorem common_row_fraction (N q L F C B R A : ℕ)
    (hL : 0 < L) (hcol : N ≤ A * q) (hsparse : 2 * A * F ≤ L)
    (hlarge : 4 * A * C * B ≤ N)
    (hmass : q * L ≤ N * F + L * C * (R + B)) :
    N ≤ 4 * A * C * R := by
  have h₁ := Nat.mul_le_mul_right L hcol
  have h₂ := Nat.mul_le_mul_left A hmass
  have h₃ := Nat.mul_le_mul_left N hsparse
  have hmid : N * L ≤ 2 * A * C * (R + B) * L := by nlinarith
  have hmid' : N ≤ 2 * A * C * (R + B) := Nat.le_of_mul_le_mul_right hmid hL
  nlinarith

end Erdos571.Upper
