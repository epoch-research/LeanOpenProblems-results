import Submission.EG.AssemblyDefs
import Submission.EG.BatchTask
import Submission.EG.PriceBounds

/-! Combine local jobs by disjointness of their **bases**. No disjointness of
job indices or injectivity of the batch-to-task conversion is needed for costs. -/
namespace EG.Price

private lemma pairwise_union {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A B : Finset α} {f : α → Finset β} (hA : (A : Set α).PairwiseDisjoint f)
    (hB : (B : Set α).PairwiseDisjoint f) (hd : Disjoint (A.biUnion f) (B.biUnion f)) :
    (↑(A ∪ B) : Set α).PairwiseDisjoint f := by
  rw [Finset.coe_union]
  exact hA.union hB fun _ ha _ hb _ => hd.mono
    (Finset.subset_biUnion_of_mem f ha) (Finset.subset_biUnion_of_mem f hb)

private lemma add_bound {n a b : ℕ} {p q : ℝ} (h : n ≤ a + b)
    (ha : (a : ℝ) ≤ p) (hb : (b : ℝ) ≤ q) : (n : ℝ) ≤ p + q := calc
  _ ≤ (a : ℝ) + b := by exact_mod_cast h
  _ ≤ _ := add_le_add ha hb

/-- The three additive charges of a plan; width and forbidden-set size are
bounds per job and per request, respectively, so they do not add under union. -/
structure Work (N : ℕ) (U : Finset ℕ) (col : ℕ → Fin 3) (D : Finset Task)
    (A : Edges ℕ) (pieces count pressure : ℝ) : Prop where
  plan : LocalPlan D U col
  cover : bases D = A
  pieces_le : (D.card : ℝ) ≤ pieces
  calls_le : (calls D : ℝ) ≤ count
  width : ∀ t ∈ D, (t.req.length : ℝ) ≤ pw N 720
  load_le : ∀ x, (load D x : ℝ) ≤ pressure
  avoid : ∀ t ∈ D, ∀ a ∈ t.req, (a.avoid.card : ℝ) ≤ pw N 740

lemma Work.union {N : ℕ} {U : Finset ℕ} {col : ℕ → Fin 3} {D J : Finset Task}
    {A B : Edges ℕ} {p q n m l r : ℝ} (d : Work N U col D A p n l) (j : Work N U col J B q m r)
    (hd : Disjoint A B) : Work N U col (D ∪ J) (A ∪ B) (p + q) (n + m) (l + r) := by
  have hdj : Disjoint (bases D) (bases J) := by rwa [d.cover, j.cover]
  refine {
    plan := ⟨fun t ht => (Finset.mem_union.mp ht).elim (d.plan.good t) (j.plan.good t),
      pairwise_union d.plan.dj j.plan.dj hdj,
      fun t ht => (Finset.mem_union.mp ht).elim (d.plan.ends t) (j.plan.ends t)⟩
    cover := ?_
    pieces_le := add_bound (Finset.card_union_le ..) d.pieces_le j.pieces_le
    calls_le := add_bound (Fringe.sum_union_le D J fun t => t.req.length) d.calls_le j.calls_le
    width := fun t ht => (Finset.mem_union.mp ht).elim (d.width t) (j.width t)
    load_le := fun x => add_bound (Fringe.sum_union_le D J fun t => t.load x) (d.load_le x) (j.load_le x)
    avoid := fun t ht => (Finset.mem_union.mp ht).elim (d.avoid t) (j.avoid t) }
  rw [show bases (D ∪ J) = bases D ∪ bases J from Finset.union_biUnion, d.cover, j.cover]

/-- Convert the union of the internal and fringe batches once. All local
requests have empty avoid sets; only the lifted quotient jobs will need pins. -/
lemma local_work {N : ℕ} {S U Q : Finset ℕ} {col : ℕ → Fin 3} {G O M : Edges ℕ}
    {A B : Finset Batch} (hm : Margins N) (hlarge : pw N 998 ≤ U.card) (hsN : U.card ≤ N)
    (f : FringeJobs N S U G O col B Q M) (ha : Batches A U col)
    (hd : Disjoint (batchEdges A) (batchEdges B)) (hcost : A.card ≤ 6 * U.card)
    (hcalls : batchCalls A ≤ 6 * U.card) (hwidth : ∀ b ∈ A, b.paths.length = 1)
    (hload : ∀ x, (batchLoad A x : ℝ) ≤ pw N 700) :
    ∃ D, Work N U col D (batchEdges A ∪ batchEdges B) (12 * U.card)
      (6 * (N : ℝ) + 6 * pw N 1560) (2 * (pw N 700 + 6 * pw N 844)) := by
  have good : Batches (A ∪ B) U col :=
    ⟨fun b hb => (Finset.mem_union.mp hb).elim (ha.valid b) (f.good.valid b), pairwise_union ha.dj f.good.dj hd⟩
  obtain ⟨D, plan, cover, size, count, pressure, width, avoid, _⟩ := batches_to_tasks good
  refine ⟨D, {
    plan := plan
    cover := cover.trans Finset.union_biUnion
    pieces_le := ?_
    calls_le := ?_
    width := ?_
    load_le := ?_
    avoid := ?_ }⟩
  · have a : (A.card : ℝ) ≤ 6 * U.card := by exact_mod_cast hcost
    have b := f.cost.trans (mul_le_mul_of_nonneg_left ((Fringe.pw_mono hm.one (by decide)).trans hlarge)
      (by norm_num))
    have h := (Nat.cast_le.mpr size).trans (add_bound (Finset.card_union_le A B) a b)
    linarith only [h]
  · have a : (batchCalls A : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast hcalls.trans (Nat.mul_le_mul_left 6 hsN)
    exact (Nat.cast_le.mpr count).trans (add_bound (Fringe.sum_union_le A B fun b => b.paths.length) a f.count)
  · intro t ht
    obtain ⟨b, hb, heq⟩ := width t ht
    rw [heq]
    rcases Finset.mem_union.mp hb with hb | hb
    · rw [hwidth b hb]; exact (by norm_num : ((1 : ℕ) : ℝ) ≤ 3).trans hm.short
    · exact (f.width b hb).trans (Fringe.pw_mono hm.one (by decide))
  · intro x
    have h : (load D x : ℝ) ≤ 2 * (batchLoad (A ∪ B) x : ℝ) := by exact_mod_cast pressure x
    exact h.trans (mul_le_mul_of_nonneg_left
      (add_bound (Fringe.sum_union_le A B fun b => b.load x) (hload x) (f.load x)) (by norm_num))
  · intro t ht a ha
    rw [avoid t ht a ha, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg N.cast_nonneg _

end EG.Price
