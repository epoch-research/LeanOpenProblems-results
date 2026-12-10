import FormalConjecturesUtil

/-! # Robust layer growth from cuts between large sets

Inside a piece `B`, start at the neighbours of a source `x`. Add vertices with at least `q`
neighbours in the reached set, until the unreached set has fewer than `a` vertices. Under a
large-cut hypothesis, every step before termination gains at least `q` vertices.
-/

noncomputable section
open Finset SimpleGraph
open scoped Classical

namespace Erdos184Prep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbours of a vertex in a specified set. -/
def blockNb (G : SimpleGraph V) (S : Finset V) (z : V) : Finset V :=
  S.filter (G.Adj z)

@[simp] theorem mem_blockNb (G : SimpleGraph V) (S : Finset V) (z w : V) :
    w ∈ blockNb G S z ↔ w ∈ S ∧ G.Adj z w := by
  simp [blockNb]

/-- The next robust frontier within `B`: each new vertex has at least `q` predecessors. -/
def blockFront (G : SimpleGraph V) (B A : Finset V) (q : ℕ) : Finset V :=
  (B \ A).filter (fun z ↦ q ≤ (blockNb G A z).card)

@[simp] theorem mem_blockFront (G : SimpleGraph V) (B A : Finset V) (q : ℕ) (z : V) :
    z ∈ blockFront G B A q ↔ (z ∈ B ∧ z ∉ A) ∧ q ≤ (blockNb G A z).card := by
  simp only [blockFront, mem_filter, mem_sdiff]

theorem blockFront_disjoint (G : SimpleGraph V) (B A : Finset V) (q : ℕ) :
    Disjoint A (blockFront G B A q) := by
  refine disjoint_left.mpr (fun z hA hf ↦ (mem_blockFront G B A q z).mp hf |>.1.2 hA)

private lemma interedges_le_sumNb (G : SimpleGraph V) (A R : Finset V) :
    (G.interedges A R).card ≤ ∑ z ∈ R, (blockNb G A z).card := by
  let _ : Std.Symm G.Adj := G.symm
  change (Rel.interedges G.Adj A R).card ≤ _
  rw [Rel.card_interedges_comm A R, Rel.interedges_eq_biUnion G.Adj]
  exact Finset.card_biUnion_le.trans (by simp [blockNb])

/-- The cut size guarantees a full batch of new vertices. -/
theorem blockFront_grows (G : SimpleGraph V) (B A : Finset V) (q : ℕ)
    (hn : 0 < Fintype.card V)
    (hcut : 2 * Fintype.card V * q ≤ (G.interedges A (B \ A)).card) :
    q ≤ (blockFront G B A q).card := by
  let R := B \ A
  let f := fun z : V ↦ (blockNb G A z).card
  let T := blockFront G B A q
  have hTR : T ⊆ R := Finset.filter_subset _ _
  have hl : (∑ z ∈ R \ T, f z) ≤ Fintype.card V * q := by
    calc
      _ ≤ (R \ T).card • q := Finset.sum_le_card_nsmul _ _ _ (by
        intro z hz
        have hzR := (Finset.mem_sdiff.mp hz).1
        have hnT := (Finset.mem_sdiff.mp hz).2
        by_contra! he
        exact hnT (Finset.mem_filter.mpr ⟨hzR, he.le⟩))
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  have hr : (∑ z ∈ T, f z) ≤ T.card * Fintype.card V :=
    Finset.sum_le_card_nsmul T f _ (fun z _ ↦ Finset.card_le_univ _)
  have ht : (G.interedges A R).card ≤ Fintype.card V * q + T.card * Fintype.card V := by
    calc
      _ ≤ ∑ z ∈ R, f z := interedges_le_sumNb G A R
      _ = _ := (Finset.sum_sdiff (f := f) hTR).symm
      _ ≤ _ := Nat.add_le_add hl hr
  change 2 * Fintype.card V * q ≤ (G.interedges A R).card at hcut
  have hprod : q * Fintype.card V ≤ T.card * Fintype.card V := by nlinarith
  exact Nat.le_of_mul_le_mul_right hprod hn

/-- Fixed nested layers, independent of the reservoir (and of all eventual path requests). -/
def blockLayer (G : SimpleGraph V) (B : Finset V) (q : ℕ) (x : V) : ℕ → Finset V
  | 0 => blockNb G B x
  | j+1 => let A := blockLayer G B q x j; A ∪ blockFront G B A q

@[simp] theorem blockLayer_zero (G : SimpleGraph V) (B : Finset V) (q : ℕ) (x : V) :
    blockLayer G B q x 0 = blockNb G B x := rfl

theorem blockLayer_mono (G : SimpleGraph V) (B : Finset V) (q : ℕ) (x : V) :
    Monotone (blockLayer G B q x) :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

theorem blockLayer_subset (G : SimpleGraph V) (B : Finset V) (q : ℕ) (x : V) (j : ℕ) :
    blockLayer G B q x j ⊆ B := by
  induction j with
  | zero => exact Finset.filter_subset _ _
  | succ j ih =>
    exact Finset.union_subset ih (fun z hz ↦ ((mem_blockFront _ _ _ _ _).1 hz).1.1)

theorem blockLayer_predecessors {G : SimpleGraph V} {B : Finset V} {q : ℕ} {x z : V} {j : ℕ}
    (hz : z ∈ blockLayer G B q x (j+1)) (hprev : z ∉ blockLayer G B q x j) :
    q ≤ (blockNb G (blockLayer G B q x j) z).card := by
  rcases mem_union.mp hz with hp | hf
  · contradiction
  · exact ((mem_blockFront _ _ _ _ _).mp hf).2

/-- After `r` rounds with `n < r*q`, nearly the whole block has been reached. -/
theorem blockLayer_reaches {G : SimpleGraph V} {B : Finset V} {a q r : ℕ} {x : V}
    (hs : a ≤ (blockNb G B x).card)
    (hcut : ∀ A ⊆ B, a ≤ A.card → a ≤ (B \ A).card →
      2 * Fintype.card V * q ≤ (G.interedges A (B \ A)).card)
    (hr : Fintype.card V < r * q) :
    (B \ blockLayer G B q x r).card < a := by
  let L := blockLayer G B q x
  have hmono : Monotone L := blockLayer_mono _ _ _ _
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  by_contra! h
  have hg (j : ℕ) (hj : j < r) : (L j).card + q ≤ (L (j+1)).card := by
    have ha : a ≤ (L j).card := hs.trans (Finset.card_le_card (hmono (Nat.zero_le j)))
    have hb : a ≤ (B \ L j).card := h.trans (Finset.card_le_card
      (Finset.sdiff_subset_sdiff_right B (hmono hj.le)))
    have hf := blockFront_grows G B (L j) q hn
      (hcut (L j) (blockLayer_subset _ _ _ _ _) ha hb)
    change (L j).card + q ≤ (L j ∪ blockFront G B (L j) q).card
    simpa [Finset.card_union_of_disjoint (blockFront_disjoint G B (L j) q)] using hf
  have hlarge (j : ℕ) (hj : j ≤ r) : j*q ≤ (L j).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (hg j (by omega))
  exact Nat.not_lt_of_ge ((hlarge r le_rfl).trans (Finset.card_le_univ _)) hr

/-- Every high-degree target has many neighbours in the last layer. -/
theorem blockLayer_last_quota {G : SimpleGraph V} {B : Finset V} {a q r : ℕ} {x y : V}
    (hreach : (B \ blockLayer G B q x r).card < a)
    (hy : a + q ≤ (blockNb G B y).card) :
    q ≤ (blockNb G (blockLayer G B q x r) y).card := by
  let L := blockLayer G B q x r
  have hsub : blockNb G L y ⊆ blockNb G B y :=
    Finset.filter_subset_filter _ (blockLayer_subset G B q x r)
  have hd : blockNb G B y \ blockNb G L y ⊆ B \ L := by
    intro z hz
    have ⟨hb, hn⟩ := mem_sdiff.mp hz
    obtain ⟨hzB, hAdj⟩ := (mem_blockNb _ _ _ _).mp hb
    exact mem_sdiff.mpr ⟨hzB, fun hzL ↦ hn ((mem_blockNb _ _ _ _).mpr ⟨hzL, hAdj⟩)⟩
  change (B \ L).card < a at hreach
  change q ≤ (blockNb G L y).card
  have := Finset.card_le_card hd
  have := Finset.card_sdiff_add_card_eq_card hsub
  omega

end Erdos184Prep
