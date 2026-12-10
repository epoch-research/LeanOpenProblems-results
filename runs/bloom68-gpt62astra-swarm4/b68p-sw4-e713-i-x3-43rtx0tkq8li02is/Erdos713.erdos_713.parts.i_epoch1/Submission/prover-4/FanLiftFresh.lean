import Submission.FanLiftDefs
import Submission.Mask713

/-! # A fresh center avoiding previously used labels

A finite, quantitative version of the center selection in the lift. The
forbidden set can include arbitrary old labels, not just a union of clusters.
-/

namespace Erdos713.Fan

open Finset

variable {W I : Type*} [Fintype W] [DecidableEq W]

/-- At least one of the still available neighbors of the representative misses
at most `1/k` of the cluster. Transposing the missing rectangle makes the
average depend on neighborhood *diameter*, not on the number of clusters. -/
theorem exists_fresh_center (H : SimpleGraph W) [DecidableRel H.Adj]
    (A avoid : Finset W) (x : W) {k d : ℕ} (hused : 2 * avoid.card < d)
    (hdeg : d ≤ H.degree x)
    (hdiam : ∀ y ∈ A, 2 * k * (H.neighborFinset x \ H.neighborFinset y).card ≤ d) :
    ∃ c ∈ H.neighborFinset x \ avoid, k * (A \ H.neighborFinset c).card ≤ A.card := by
  let N := H.neighborFinset x
  let T := N \ avoid
  let miss (z : W) := (A \ H.neighborFinset z).card
  have hn : d ≤ N.card := hdeg.trans_eq (H.card_neighborFinset_eq_degree x).symm
  have hT : d ≤ 2 * T.card := by
    have h : N.card ≤ T.card + avoid.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨c,hc,hmin⟩ := T.exists_min_image miss (card_pos.mp (by omega))
  have hmin' : T.card * miss c ≤ ∑ z ∈ N, miss z := calc
    _ = ∑ _z ∈ T, miss c := by simp
    _ ≤ ∑ z ∈ T, miss z := sum_le_sum hmin
    _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  -- Transpose via the two missing-plus-adjacent identities of the mask API.
  let B : Bool → Finset W := fun i ↦ if i then N else A
  have h₁ := Compress.missing_add_Eij H B true false
  have h₂ := Compress.missing_add_Eij H B false true
  rw [Compress.Eij_comm H B false true, Nat.mul_comm] at h₂
  have ht : ∑ z ∈ N, miss z = ∑ y ∈ A, (N \ H.neighborFinset y).card :=
    Nat.add_right_cancel (h₁.trans h₂.symm)
  have hmass : (2 * k) * (∑ z ∈ N, miss z) ≤ A.card * d := by
    rw [ht, mul_sum]
    exact (sum_le_sum hdiam).trans_eq (by simp)
  refine ⟨c,hc, Nat.le_of_mul_le_mul_left (c := d) ?_ (by omega)⟩
  calc
    d * (k * miss c) ≤ (2 * T.card) * (k * miss c) := Nat.mul_le_mul_right _ hT
    _ = (2 * k) * (T.card * miss c) := by ring
    _ ≤ (2 * k) * (∑ z ∈ N, miss z) := Nat.mul_le_mul_left _ hmin'
    _ ≤ d * A.card := hmass.trans_eq (Nat.mul_comm _ _)

/-- Public supply estimate on a specified point of an ordinary diagram. One
can take `old` to include the centers chosen so far. The count is relative to
the actual cluster; the last inequality records an absolute `0.98s` budget
whenever the cluster has at least `0.99s` members. -/
theorem Diagram.fresh_center {Q : SimpleGraph I} (D : Diagram Q) (H : SimpleGraph W)
    [DecidableRel H.Adj] (C : I → Finset W) (b : Bundle) (old : Finset W) {r d : ℕ}
    (hold : old.card ≤ Fintype.card (V r)) (hhi : ∀ i, 10 * (C i).card ≤ 11 * s r)
    (hne : (C (D.lab (.inl b))).Nonempty)
    (hdeg : ∀ x ∈ C (D.lab (.inl b)), d ≤ H.degree x)
    (hdiam : ∀ x ∈ C (D.lab (.inl b)), ∀ y ∈ C (D.lab (.inl b)),
      1000000 * (H.neighborFinset x \ H.neighborFinset y).card ≤ d)
    (hbig : 100 * (Fintype.card (V r) + 100 * s r) ≤ d) :
    ∃ c, c ∉ old ∧ (∀ a : MV, c ∉ C (D.lab a)) ∧
      500000 * (C (D.lab (.inl b)) \ H.neighborFinset c).card ≤ (C (D.lab (.inl b))).card ∧
      (99 * s r ≤ 100 * (C (D.lab (.inl b))).card →
        98 * s r ≤ 100 * (C (D.lab (.inl b)) ∩ H.neighborFinset c).card) := by
  let S (a : MV) := C (D.lab a)
  let U := univ.biUnion S
  have hu : 10 * U.card ≤ 29 * (11 * s r) := calc
    _ ≤ 10 * ∑ a, (S a).card := Nat.mul_le_mul_left 10 card_biUnion_le
    _ = ∑ a, 10 * (S a).card := mul_sum ..
    _ ≤ ∑ _a : MV, 11 * s r := sum_le_sum fun a _ ↦ hhi (D.lab a)
    _ = _ := by simp [show Fintype.card MV = 29 by decide]
  have used : 2 * (old ∪ U).card < d := by
    have := card_union_le old U
    have hs : 0 < s r := by unfold s; omega
    omega
  obtain ⟨x,hx⟩ := hne
  obtain ⟨c,hc,hc'⟩ := exists_fresh_center H (S (.inl b)) (old ∪ U) x (k := 500000)
    used (hdeg x hx) (hdiam x hx)
  obtain ⟨ho,hU⟩ := not_or.mp (fun h ↦ (mem_sdiff.mp hc).2 (mem_union.mpr h))
  refine ⟨c,ho, fun a ha ↦ hU (mem_biUnion.mpr ⟨a,mem_univ a,ha⟩),hc',?_⟩
  intro hlo
  have hcount := card_sdiff_add_card_inter (S (.inl b)) (H.neighborFinset c)
  change 99 * s r ≤ 100 * (S (.inl b)).card at hlo
  change 98 * s r ≤ 100 * (S (.inl b) ∩ H.neighborFinset c).card
  omega

end Erdos713.Fan
