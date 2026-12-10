import Submission.CoronaFrontierState

/-!
# A strict finite rank for every frontier dependency

Reverse rooted height replaces a postorder enumeration: only strict decrease
below the selected edge is needed. The scalar rank decreases for every full
or partial Case-U parent and every Case-K component, even when different
occurrences have isomorphic ordinary profiles. Thresholds are assigned once,
independently of the P2 cutoff and tail tolerances.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset
variable {A B : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- A positions do not contribute to the maximum B height. -/
def bHeight (r : A ⊕ B) : A ⊕ B → ℕ
  | .inl _ => 0
  | .inr b => height C.graph r (.inr b)

def topHeight (r : A ⊕ B) (N : Finset (A ⊕ B)) : ℕ := N.sup (C.bHeight r)

/-- The secondary coordinate is bounded by the total core order. -/
def rank (r : A ⊕ B) (N : Finset (A ⊕ B)) : ℕ :=
  (Fintype.card (A ⊕ B) + 1) * C.topHeight r N + (Fintype.card (A ⊕ B) - N.card)

lemma topHeight_positive {N : Finset (A ⊕ B)} (hN : C.Admissible N) (r : A ⊕ B) :
    0 < C.topHeight r N := by
  obtain ⟨b,hb⟩ := Admissible.exists_B C hN
  have hh : 0 < C.bHeight r (.inr b) := by
    have hd := dist_lt_card C.tree r (.inr b)
    change 0 < Fintype.card (A ⊕ B) - C.graph.dist r (.inr b)
    omega
  exact hh.trans_le (Finset.le_sup hb)

lemma pendant_bHeight_lt {N : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (r : A ⊕ B) (hr : r ∉ C.pendant p) {v : A ⊕ B} (hv : v ∈ C.pendant p) :
    C.bHeight r v < C.topHeight r N := by
  cases v with
  | inl a => exact C.topHeight_positive hN r
  | inr b =>
    exact (C.pendant_height_lt p r hr hv).trans_le (Finset.le_sup (f := C.bHeight r) (C.anchor_mem p))

/-- Adding any part of the downward pendant does not change the maximum B height. -/
theorem parent_topHeight {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (r : A ⊕ B) (hr : r ∉ C.pendant p) (hK : K ⊆ C.pendant p) :
    C.topHeight r (N ∪ K) = C.topHeight r N := by
  unfold topHeight
  rw [Finset.sup_union]
  apply sup_eq_left.mpr
  apply Finset.sup_le
  intro v hv
  exact (C.pendant_bHeight_lt hN p r hr (hK hv)).le

/-- Any set contained in the downward pendant has a strictly smaller B maximum. -/
theorem component_topHeight_lt {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (r : A ⊕ B) (hr : r ∉ C.pendant p) (hK : K ⊆ C.pendant p) :
    C.topHeight r K < C.topHeight r N := by
  apply (Finset.sup_lt_iff (C.topHeight_positive hN r)).mpr
  intro v hv
  exact C.pendant_bHeight_lt hN p r hr (hK hv)

lemma rank_lt_of_same_top {N M : Finset (A ⊕ B)} (r : A ⊕ B)
    (htop : C.topHeight r M = C.topHeight r N) (hsize : N.card < M.card) :
    C.rank r M < C.rank r N := by
  have hm := Finset.card_le_univ M
  unfold rank
  rw [htop]
  omega

lemma rank_lt_of_lower_top {N M : Finset (A ⊕ B)} (r : A ⊕ B)
    (htop : C.topHeight r M < C.topHeight r N) : C.rank r M < C.rank r N := by
  have hmul := Nat.mul_le_mul_left (Fintype.card (A ⊕ B)+1) (Nat.succ_le_iff.mpr htop)
  unfold rank
  have ht : Fintype.card (A ⊕ B) - M.card ≤ Fintype.card (A ⊕ B) := Nat.sub_le _ _
  nlinarith

/-- Strict drop for every selected connected parent, including the full D parent. -/
theorem parent_rank_lt {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (r : A ⊕ B) (hr : r ∉ C.pendant p) (hK : K ⊆ C.pendant p)
    (hyK : Sum.inl p.val ∈ K) : C.rank r (N ∪ K) < C.rank r N := by
  apply C.rank_lt_of_same_top r (C.parent_topHeight hN p r hr hK)
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left, ?_⟩
  intro he
  exact p.property.1 ((Finset.subset_of_eq he.symm) (Finset.mem_union_right N hyK))

/-- Strict drop for every Case-K ordinary component, with no assumption that
it shares an input source or root tuple with the old label. -/
theorem component_rank_lt {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (r : A ⊕ B) (hr : r ∉ C.pendant p) (hK : K ⊆ C.pendant p) :
    C.rank r K < C.rank r N :=
  C.rank_lt_of_lower_top r (C.component_topHeight_lt hN p r hr hK)

/-- Label ranks ignore the fold but keep the actual core positions. -/
def labelRank (r : A ⊕ B) (v : C.Label) : ℕ := C.rank r v.1.val

/-- All permitted dependencies form a well-founded relation, not a threshold self-cycle. -/
theorem label_rank_wellFounded (r : A ⊕ B) :
    WellFounded (fun w v : C.Label => C.labelRank r w < C.labelRank r v) :=
  InvImage.wf (C.labelRank r) Nat.lt_wfRel.wf

/-- Explicit threshold scale, larger than both the core and root budgets. -/
def scale (_C : Core A B) : ℕ := 2 * (Fintype.card (A ⊕ B) + Fintype.card A) + 2

/-- One-port labels keep Q; every other label receives its once-for-all ranked threshold. -/
def threshold (r : A ⊕ B) (Q : ℕ) (v : C.Label) : ℕ :=
  if Fintype.card (C.Port v.1.val) = 1 then Q
  else C.scale ^ (C.labelRank r v + 1) * (Q + 1)

lemma scale_two_le : 2 ≤ C.scale := by unfold scale; omega

/-- A lower-ranked threshold is bounded in terms of the current rank alone. -/
theorem threshold_of_lower_rank (r : A ⊕ B) (Q : ℕ) {w v : C.Label}
    (h : C.labelRank r w < C.labelRank r v) :
    C.threshold r Q w ≤ C.scale ^ C.labelRank r v * (Q+1) := by
  have hs : 1 ≤ C.scale := (by have := C.scale_two_le; omega)
  have hp : 1 ≤ C.scale ^ C.labelRank r v := one_le_pow₀ hs
  unfold threshold
  split_ifs
  · nlinarith
  · exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ hs (Nat.succ_le_iff.mpr h))

/-- The explicit ranked threshold dominates the physical one-input restoration
budget `(a0+L)*u-a0+g`. The hypotheses are only vertex-count inequalities. -/
theorem threshold_dominates_restoration (r : A ⊕ B) (Q : ℕ) {w v : C.Label}
    (h : C.labelRank r w < C.labelRank r v)
    (hports : Fintype.card (C.Port v.1.val) ≠ 1)
    (a0 L g : ℕ) (ha : a0+L ≤ Fintype.card (A ⊕ B))
    (hg : g ≤ Fintype.card (A ⊕ B) + Fintype.card A) :
    (a0+L) * C.threshold r Q w - a0 + g ≤ C.threshold r Q v := by
  let H := C.scale ^ C.labelRank r v * (Q+1)
  have hu : C.threshold r Q w ≤ H := C.threshold_of_lower_rank r Q h
  have hH : 1 ≤ H := by
    have hp : 1 ≤ C.scale ^ C.labelRank r v := one_le_pow₀ (by have := C.scale_two_le; omega)
    dsimp [H]
    nlinarith
  have hmul := Nat.mul_le_mul ha hu
  have hsub : (a0+L) * C.threshold r Q w - a0 ≤ (a0+L) * C.threshold r Q w := Nat.sub_le _ _
  have hs : Fintype.card (A ⊕ B) + (Fintype.card (A ⊕ B) + Fintype.card A) ≤ C.scale := by
    unfold scale
    omega
  have hbudget : (a0+L) * C.threshold r Q w - a0 + g ≤ C.scale * H := by
    nlinarith
  calc
    _ ≤ C.scale * H := hbudget
    _ = C.threshold r Q v := by
      rw [threshold, if_neg hports, pow_succ]
      dsimp [H]
      ring

end Erdos571.CoronaFrontier.Core
