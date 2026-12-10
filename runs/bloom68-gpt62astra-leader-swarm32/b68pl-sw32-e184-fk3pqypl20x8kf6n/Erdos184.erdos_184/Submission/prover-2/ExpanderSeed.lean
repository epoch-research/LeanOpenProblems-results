import FormalConjecturesUtil

/-! # Dense graphs contain induced edge-expanders

A graph with more than `d n + s n log₂ n` edges contains a nonempty induced edge-expander with
edge expansion at least `s` and more than `d` edges per vertex. Here and below `edgeCount` is
an ordered count; the final seed lemma is stated in terms of the usual undirected `edgeFinset`.
-/

namespace Erdos184.Expand

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Ordered edges with the first vertex in `A` and the second in `B`. -/
noncomputable def edgeCount (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card

/-- Every internal cut of `W` has size at least `s` times its smaller side. -/
def CutExp (W : Finset V) (s : ℕ) : Prop :=
  ∀ A ⊆ W, s * min A.card (W \ A).card ≤ edgeCount G A (W \ A)

lemma edgeCount_eq_sum (A B : Finset V) :
    edgeCount G A B = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  classical
  simp only [edgeCount, Finset.card_filter, Finset.sum_product]

lemma edgeCount_comm (A B : Finset V) : edgeCount G A B = edgeCount G B A := by
  classical
  simpa only [edgeCount] using Finset.card_bijective Prod.swap
    (Equiv.prodComm V V).bijective
    (s := ((A ×ˢ B).filter fun p => G.Adj p.1 p.2))
    (t := ((B ×ˢ A).filter fun p => G.Adj p.1 p.2))
    (fun ⟨a,b⟩ => by simp [and_comm (a := a ∈ A), adj_comm])

lemma edgeCount_le (A B : Finset V) : edgeCount G A B ≤ A.card * B.card := by
  classical
  simpa [edgeCount] using
    Finset.card_filter_le (A ×ˢ B) (fun p : V × V => G.Adj p.1 p.2)

lemma edgeCount_mono {A B A' B' : Finset V} (ha : A ⊆ A') (hb : B ⊆ B') :
    edgeCount G A B ≤ edgeCount G A' B' := by
  classical
  unfold edgeCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product ha hb))

lemma edgeCount_union_left {A A' : Finset V} (B : Finset V) (h : Disjoint A A') :
    edgeCount G (A ∪ A') B = edgeCount G A B + edgeCount G A' B := by
  classical
  simp only [edgeCount_eq_sum, Finset.sum_union h]

lemma edgeCount_union_right (A : Finset V) {B B' : Finset V} (h : Disjoint B B') :
    edgeCount G A (B ∪ B') = edgeCount G A B + edgeCount G A B' := by
  rw [edgeCount_comm, edgeCount_union_left _ _ h, edgeCount_comm _ B A, edgeCount_comm _ B' A]

lemma edgeCount_mono_graph {H : SimpleGraph V} (hle : H ≤ G) (A B : Finset V) :
    edgeCount H A B ≤ edgeCount G A B := by
  classical
  unfold edgeCount
  exact Finset.card_le_card (by intro p hp; simpa using (Finset.mem_filter.mp hp).imp_right (@hle _ _))

lemma edgeCount_empty_left (B : Finset V) : edgeCount G ∅ B = 0 := by simp [edgeCount_eq_sum]

lemma edgeCount_singleton_left (v : V) (B : Finset V) :
    edgeCount G {v} B = (B.filter (G.Adj v)).card := by simp [edgeCount_eq_sum]

lemma edgeCount_partition {W A : Finset V} (ha : A ⊆ W) :
    edgeCount G W W = edgeCount G A A + edgeCount G (W \ A) (W \ A) + 2 * edgeCount G A (W \ A) := by
  classical
  let B := W \ A
  have hu : A ∪ B = W := Finset.union_sdiff_of_subset ha
  have hd : Disjoint A B := Finset.disjoint_sdiff
  change edgeCount G W W = edgeCount G A A + edgeCount G B B + 2 * edgeCount G A B
  calc
    _ = edgeCount G (A ∪ B) (A ∪ B) := by rw [hu]
    _ = _ := by
      rw [edgeCount_union_right _ _ hd, edgeCount_union_left _ _ hd,
          edgeCount_union_left _ _ hd, edgeCount_comm _ B A]
      ring

lemma edgeCount_univ [Fintype V] [DecidableRel G.Adj] :
    edgeCount G univ univ = 2 * G.edgeFinset.card := by
  classical
  rw [edgeCount_eq_sum, ← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl; intro v _
  congr 1
  ext b; simp

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) h

/-- The decrease in the potential `k ↦ k log₂ k` pays for a cut proportional to the
smaller child. -/
lemma log_budget (a b : ℕ) :
    a * a.log2 + b * b.log2 + min a b ≤ (a+b) * (a+b).log2 := by
  wlog hab : a ≤ b generalizing a b
  · simpa [add_comm, add_left_comm, min_comm] using this b a (by omega)
  by_cases ha : a = 0
  · simp [ha]
  have h1 := log2_mono (show 2 * a ≤ a + b by omega)
  rw [Nat.log2_two_mul ha] at h1
  have h2 := log2_mono (show b ≤ a+b by omega)
  rw [min_eq_left hab, add_mul]
  have := Nat.mul_le_mul_left a h1
  have := Nat.mul_le_mul_left b h2
  nlinarith only [‹a * (a.log2 + 1) ≤ a * (a+b).log2›,
                   ‹b * b.log2 ≤ b * (a+b).log2›]

/-- Local form of the expansion seed bound. The order of `W` need not be the order of the
ambient graph. Both coefficients in `d * |W| + 2s * |W| * log₂ |W|` use the ordered-edge count. -/
theorem extract_seed {W : Finset V} (d s : ℕ)
    (h : d * W.card + 2*s*(W.card * W.card.log2) < edgeCount G W W) :
    ∃ U ⊆ W, d < U.card ∧ CutExp G U s ∧ d * U.card < edgeCount G U U := by
  classical
  induction hh : W.card using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases he : CutExp G W s
    · refine ⟨W, Subset.rfl, ?_, he, by omega⟩
      have h' := edgeCount_le G W W
      by_contra! hn
      have := Nat.mul_le_mul_right W.card hn
      omega
    · unfold CutExp at he
      push Not at he
      obtain ⟨A, hAW, hcut⟩ := he
      let B := W \ A
      change edgeCount G A B < s * min A.card B.card at hcut
      have hn : A.card + B.card = W.card := by
        simpa [add_comm, B] using Finset.card_sdiff_add_card_eq_card hAW
      have hapos : A.card ≠ 0 := by intro hz; simp [hz] at hcut
      have hbpos : B.card ≠ 0 := by intro hz; simp [hz] at hcut
      have hpot := Nat.mul_le_mul_left (2*s) (log_budget A.card B.card)
      rw [hn] at hpot
      have htot := edgeCount_partition G hAW
      change edgeCount G W W = edgeCount G A A + edgeCount G B B + 2 * edgeCount G A B at htot
      by_cases hA : d * A.card + 2*s*(A.card*A.card.log2) < edgeCount G A A
      · obtain ⟨U, hU, hh'⟩ := ih A.card (by omega) hA rfl
        exact ⟨U, hU.trans hAW, hh'⟩
      · have hB : d * B.card + 2*s*(B.card*B.card.log2) < edgeCount G B B := by
          have htwocut := Nat.mul_lt_mul_of_pos_left hcut (by decide : 0 < 2)
          have hd := congrArg (d * ·) hn
          simp only [Nat.mul_add] at hpot hd
          nlinarith only [h, htot, htwocut, hpot, hd, le_of_not_gt hA]
        obtain ⟨U, hU, hh'⟩ := ih B.card (by omega) hB rfl
        exact ⟨U, hU.trans Finset.sdiff_subset, hh'⟩

/-- A dense finite graph has a quantitatively large edge-expanding induced core. -/
theorem exists_seed [Fintype V] [DecidableRel G.Adj] (s γ : ℕ)
    (hedge : γ * Fintype.card V + s * (Fintype.card V * (Fintype.card V).log2) <
      G.edgeFinset.card) :
    ∃ U : Finset V, 2*γ < U.card ∧ CutExp G U s ∧ 2*γ * U.card < edgeCount G U U := by
  classical
  have h2 := Nat.mul_lt_mul_of_pos_left hedge (by decide : 0 < 2)
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← edgeCount_univ] at h2
  obtain ⟨U, _, hu⟩ := extract_seed G (W := univ) (2*γ) s (by simpa using h2)
  exact ⟨U, hu⟩

/-- The seed expanding set, using Mathlib's `interedges` in the conclusion. -/
theorem dense_seed [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {B : ℕ}
    (hdense : (Fintype.card V)^2 < G.edgeFinset.card * ((Fintype.card V).log2+1)^B) :
    let n := Fintype.card V
    let s := n / (n.log2 + 1)^(B+1)
    ∃ U : Finset V, 2*s < U.card ∧
      ∀ A ⊆ U, s * min A.card (U \ A).card ≤ (G.interedges A (U \ A)).card := by
  classical
  let n := Fintype.card V
  let d := n.log2 + 1
  let s := n / d^(B+1)
  change n^2 < G.edgeFinset.card * d^B at hdense
  have hmul : s * d^(B+1) ≤ n := Nat.div_mul_le_self _ _
  have hbudget : (s * n + s * (n*n.log2)) * d^B ≤ n^2 := by
    calc
      (s * n + s * (n*n.log2)) * d^B = n * (s * d^(B+1)) := by
        rw [pow_succ]; dsimp [d]; ring
      _ ≤ n*n := Nat.mul_le_mul_left n hmul
      _ = n^2 := by ring
  have hlt : s * n + s * (n*n.log2) < G.edgeFinset.card := by
    by_contra! hle
    exact not_le_of_gt hdense ((Nat.mul_le_mul_right (d^B) hle).trans hbudget)
  obtain ⟨U, hU, hE, -⟩ := exists_seed G s s hlt
  refine ⟨U, hU, ?_⟩
  intro A ha
  convert! hE A ha using 1
  · dsimp [s,d,n]; congr!
  · simp only [edgeCount, SimpleGraph.interedges_def]; congr!

end Erdos184.Expand
