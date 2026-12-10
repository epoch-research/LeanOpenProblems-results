import Submission.Recurrence
import Submission.SparseSplit

/-! # Greedy removal of long cycles and the sparse split with fees

A simple cyclic list of length at least three uses that many *distinct* undirected
edges. Remove any cycle longer than `t`, recurring on the strict subset of edges left.
`LongCycleRemoval` records exact coverage and disjointness, not just an inequality for
the cost. Combining it with the bounded-circumference split gives `sparse_split_with_fee`.
-/

namespace EG

private theorem steps_length (u : ℕ) (l : List ℕ) : (steps u l).length = l.length := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih => simp [steps, ih]

private theorem vertex_of_mem_steps {u : ℕ} {l : List ℕ} {e : Sym2 ℕ}
    (he : e ∈ steps u l) {w : ℕ} (hw : w ∈ e) : w ∈ u :: l := by
  induction l generalizing u with
  | nil => simp [steps] at he
  | cons v l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih he)

private theorem nodup_steps {u : ℕ} {l : List ℕ} (hn : (u :: l).Nodup) : (steps u l).Nodup := by
  induction l generalizing u with
  | nil => simp [steps]
  | cons v l ih =>
    exact List.nodup_cons.mpr ⟨fun he => (List.nodup_cons.mp hn).1
      (vertex_of_mem_steps he (Sym2.mem_mk_left u v)), ih hn.tail⟩

/-- Simple cyclic lists of length at least three have as many edges as vertices.
The length assumption excludes the two-vertex backtrack with just one undirected edge. -/
theorem card_cycE_of_nodup {l : List ℕ} (hn : l.Nodup) (hlen : 3 ≤ l.length) :
    (cycE l).card = l.length := by
  match l with
  | [] | [_] | [_, _] => simp at hlen
  | a :: b :: c :: xs =>
    have hpath : ((b :: c :: xs) ++ [a]).Nodup := List.nodup_append_comm.mpr hn
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    have hac : a ≠ c := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    have hfresh : s(a, b) ∉ steps b ((c :: xs) ++ [a]) := by
      intro he
      rcases List.mem_cons.mp he with he | he
      · have ha : a ∈ s(b, c) := he ▸ Sym2.mem_mk_left a b
        exact (Sym2.mem_iff.mp ha).elim hab hac
      · exact (List.nodup_cons.mp hpath).1 (vertex_of_mem_steps he (Sym2.mem_mk_right a b))
    have hn' : (steps a ((b :: c :: xs) ++ [a])).Nodup :=
      List.nodup_cons.mpr ⟨hfresh, nodup_steps hpath⟩
    exact (List.toFinset_card_of_nodup hn').trans (by simp [steps_length])

/-- A disjoint family `D` of long simple cycles, together with the exact remainder `F`,
which has no such cycle. The vertex support is not needed for greedy deletion. -/
structure LongCycleRemoval (E : Edges) (t : ℕ) (D : Finset Edges) (F : Edges) : Prop where
  long : ∀ P ∈ D, ∃ l : List ℕ, l.Nodup ∧ 3 ≤ l.length ∧ t < l.length ∧ P = cycE l
  pairwise : (D : Set Edges).PairwiseDisjoint id
  disjoint : Disjoint (D.biUnion id) F
  cover : D.biUnion id ∪ F = E
  short : ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → cycE l ⊆ F → l.length ≤ t

/-- Greedily delete long cycles until none remain. No connectivity or sparsity
hypothesis, and no special choice such as a *longest* cycle, is necessary. -/
theorem remove_long_cycles (E : Edges) (t : ℕ) :
    ∃ (D : Finset Edges) (F : Edges), LongCycleRemoval E t D F := by
  classical
  induction E using Finset.strongInduction with | H E ih => _
  by_cases hshort : ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → cycE l ⊆ E → l.length ≤ t
  · exact ⟨∅, E, ⟨by simp, by simp, by simp, by simp, hshort⟩⟩
  push Not at hshort
  obtain ⟨l, hn, hlen, hsub, ht⟩ := hshort
  let P := cycE l
  have hcard : P.card = l.length := card_cycE_of_nodup hn hlen
  have hP : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨D, F, h⟩ := ih (E \ P) (Finset.sdiff_ssubset hsub hP)
  have hDsub : D.biUnion id ⊆ E \ P := h.cover ▸ Finset.subset_union_left
  have hFsub : F ⊆ E \ P := h.cover ▸ Finset.subset_union_right
  have hD : Disjoint P (D.biUnion id) := Finset.disjoint_sdiff.mono_right hDsub
  have hF : Disjoint P F := Finset.disjoint_sdiff.mono_right hFsub
  refine ⟨insert P D, F, ?_⟩
  constructor
  · intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact ⟨l, hn, hlen, ht, rfl⟩
    · exact h.long Q hQ
  · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨h.pairwise, fun Q hQ _ => hD.mono_right (Finset.subset_biUnion_of_mem id hQ)⟩
  · rw [Finset.biUnion_insert, Finset.disjoint_union_left]
    exact ⟨hF, h.disjoint⟩
  · rw [Finset.biUnion_insert, Finset.union_assoc, h.cover]
    exact Finset.union_sdiff_of_subset hsub
  · exact h.short

namespace LongCycleRemoval

variable {E F : Edges} {t : ℕ} {D : Finset Edges}

theorem remainder_subset (h : LongCycleRemoval E t D F) : F ⊆ E :=
  h.cover ▸ Finset.subset_union_right

/-- Counting actual edges gives the slightly stronger bound with `t+1` edges per cycle. -/
theorem count_budget (h : LongCycleRemoval E t D F) : D.card * (t + 1) + F.card ≤ E.card := by
  have hsum : D.card * (t + 1) ≤ (D.biUnion id).card := calc
    _ = ∑ _P ∈ D, (t + 1) := by simp
    _ ≤ ∑ P ∈ D, P.card := Finset.sum_le_sum fun P hP => by
      obtain ⟨l, hn, hl, ht, rfl⟩ := h.long P hP
      rw [card_cycE_of_nodup hn hl]; omega
    _ = _ := (Finset.card_biUnion h.pairwise).symm
  rw [← h.cover, Finset.card_union_of_disjoint h.disjoint]
  exact Nat.add_le_add_right hsum _

theorem count_le (h : LongCycleRemoval E t D F) (ht : 0 < t) : D.card ≤ E.card / t := by
  apply (Nat.le_div_iff_mul_le ht).mpr
  have hh := h.count_budget
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

/-- Any decomposition of the remainder can be supplemented by the deleted cycles. -/
theorem cost_le_remainder (h : LongCycleRemoval E t D F) : cost E ≤ cost F + D.card := by
  have hp : Part (D.biUnion id) D := by
    refine ⟨?_, h.pairwise, rfl⟩
    intro P hP
    obtain ⟨l, hn, hl, _, rfl⟩ := h.long P hP
    exact Or.inr ⟨l, hn, hl, rfl⟩
  calc
    _ = cost (D.biUnion id ∪ F) := congrArg cost h.cover.symm
    _ ≤ cost (D.biUnion id) + cost F := cost_union_le h.disjoint
    _ ≤ cost F + D.card := by have := EG.cost_le hp; omega

end LongCycleRemoval

/-- List-indexed counterpart of `cost_biUnion_le`, matching the output of `sparse_split`. -/
theorem cost_list_biUnion_le {α : Type*} [DecidableEq α] (D : List α) (edge : α → Edges)
    (hp : D.Pairwise (fun P Q => Disjoint (edge P) (edge Q))) :
    cost (D.toFinset.biUnion edge) ≤ (D.map (fun P => cost (edge P))).sum := by
  induction D with
  | nil => simp
  | cons P D ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hp
    rw [List.toFinset_cons, Finset.biUnion_insert, List.map_cons, List.sum_cons]
    exact (cost_union_le ((Finset.disjoint_biUnion_right ..).mpr
      (fun Q hQ => hd Q (List.mem_toFinset.mp hQ)))).trans (Nat.add_le_add_left (ih hp) _)

/-- **Sparse split with charged long-cycle removal.** Here `n` is an external order
parameter: the quotient support itself need only have order at most `2*n`.
For the stated ceilings take `hnum := sparse_thresholds hlarge`, or use
`eventually_sparse_thresholds` in an asymptotic argument. All child edge sets and
all deleted cycles form an exact edge-disjoint cover. -/
theorem sparse_split_with_fee {n t L : ℕ} {S : Vert} {E : Edges} (hnum : SparseThresholds n t L)
    (hOn : On S E) (hq : S.card ≤ 2 * n) (he : (E.card : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 12) :
    ∃ (Cyc : Finset Edges) (D : List (Vert × Edges)),
      LongCycleRemoval E t Cyc (D.toFinset.biUnion Prod.snd) ∧
      (Cyc.card : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 4 ∧
      (∀ Q ∈ D, On Q.1 Q.2 ∧ Q.1 ⊆ S ∧ Q.2 ⊆ E ∧ Q.1.card ≤ n / 2) ∧
      D.Pairwise (fun P Q => Disjoint P.2 Q.2) ∧
      (((D.map (fun Q => Q.1.card)).sum : ℕ) : ℝ) ≤ S.card + 4 * (n : ℝ) / (Real.log n) ^ 5 ∧
      (cost E : ℝ) ≤ (((D.map (fun Q => cost Q.2)).sum : ℕ) : ℝ) + (n : ℝ) / (Real.log n) ^ 4 := by
  classical
  obtain ⟨Cyc, F, h⟩ := remove_long_cycles E t
  have hF : On S F := fun e he => hOn e (h.remainder_subset he)
  obtain ⟨D, hmem, hpair, hcover, hmass⟩ := sparse_split hF hnum.L_pos hnum.t_pos h.short
  have hcnt : (Cyc.card : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 4 := calc
    _ ≤ (↑(E.card / t) : ℝ) := by exact_mod_cast h.count_le hnum.t_pos
    _ ≤ (E.card : ℝ) / t := Nat.cast_div_le
    _ ≤ _ := hnum.cycle_fee _ he
  refine ⟨Cyc, D, hcover ▸ h, hcnt, ?_, hpair, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨hOnQ, hQS, hsize⟩ := hmem Q hQ
    have hQF : Q.2 ⊆ F := hcover ▸ Finset.subset_biUnion_of_mem Prod.snd (List.mem_toFinset.mpr hQ)
    exact ⟨hOnQ, hQS, hQF.trans h.remainder_subset, hsize.trans hnum.child_order⟩
  · calc
      _ ≤ (S.card : ℝ) + (↑(t * (S.card / L)) : ℝ) := by exact_mod_cast hmass
      _ ≤ _ := add_le_add le_rfl (hnum.inflation _ hq)
  · have hcostD : cost F ≤ (D.map (fun Q => cost Q.2)).sum :=
      hcover ▸ cost_list_biUnion_le D Prod.snd hpair
    calc
      _ ≤ (((D.map (fun Q => cost Q.2)).sum : ℕ) : ℝ) + (Cyc.card : ℝ) := by
        exact_mod_cast h.cost_le_remainder.trans (Nat.add_le_add_right hcostD _)
      _ ≤ _ := add_le_add le_rfl hcnt

end EG
