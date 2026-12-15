import Submission.Graphs

/-! Evaluating the pair graphs by summing over the underlying integer pairs. -/
namespace Erdos66.Book
open Finset

variable {B : Book} {q : Params} {b : ℕ} {I : Finset ℕ}

/-- The multiplicity in `line` counts the fiber over a pair of keys. -/
private lemma Sites.estimate_edges (h : B.Sites q b) (hi : I ⊆ neighborhood q b)
    (τ u : Table) (p f : Option Bool) (n : ℤ) (x : Key → ℝ) :
    B.estimate τ u q p f I b n x = ∑ a ∈ I, (ords a b : ℝ) *
      ∑ y ∈ B.edges τ q p f a b n, x (B.key τ u a y) * x (B.key τ u b (n-y)) := by
  classical
  simp only [estimate, quadSum, graph, Nat.cast_sum, sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun a ha ↦ ?_
  let k (y : ℤ) := (B.key τ u a y, B.key τ u b (n-y))
  have hm : ∀ y ∈ B.edges τ q p f a b n, k y ∈ B.verts q b ×ˢ B.verts q b := by
    intro y hy
    obtain ⟨hc, ht⟩ := mem_filter.mp hy
    obtain ⟨hya, hyb⟩ := mem_cells.mp hc
    exact mem_product.mpr
      ⟨mem_biUnion.mpr ⟨a, hi ha, h.member a (mem_neighborhood.mp (hi ha)) p τ u y hya ht.1.1⟩,
       mem_biUnion.mpr ⟨b, mem_neighborhood.mpr (q.refl b),
         h.member b (q.refl b) p τ u (n-y) hyb ht.1.2⟩⟩
  rw [← sum_fiberwise_of_maps_to' hm (fun ij ↦ x ij.1 * x ij.2), sum_product]
  simp only [k, Prod.mk.injEq, sum_const, nsmul_eq_mul, line, Nat.cast_mul, mul_sum, mul_assoc]

theorem Sites.mean_eq (h : B.Sites q b) (hi : I ⊆ neighborhood q b) (τ u : Table)
    (p f : Option Bool) (n : ℤ) :
    B.estimate τ u q p f I b n B.prob = ∑ a ∈ I, B.mean τ q p f a b n :=
  h.estimate_edges hi τ u p f n B.prob

theorem Sites.actual_eq (h : B.Sites q b) (hi : I ⊆ neighborhood q b) (τ u : Table)
    (ω : Key → Bool) (n : ℤ) :
    B.estimate τ u q none none I b n (draw ω) = ∑ a ∈ I, actual (B.chosen τ u ω) a b n := by
  have hb (i j : Key) :
      draw ω i * draw ω j = if ω i = true ∧ ω j = true then 1 else 0 := by
    unfold draw bit
    cases ω i <;> cases ω j <;> simp
  rw [h.estimate_edges hi]
  simp only [hb, sum_boole, actual]
  refine sum_congr rfl fun a _ ↦ ?_
  apply congrArg (fun s : Finset ℤ ↦ (ords a b : ℝ) * s.card)
  ext y
  simp [edges, gate, test, pair, and_assoc, and_left_comm, and_comm]

theorem Sites.sand_estimate (h : B.Sites q b) (hi : I ⊆ neighborhood q b) (τ u : Table)
    (ω : Key → Bool) (n : ℤ) :
    B.estimate τ u q (some false) none I b n (draw ω) ≤
      B.estimate τ u q none none I b n (draw ω) ∧
    B.estimate τ u q none none I b n (draw ω) ≤
      B.estimate τ u q (some true) none I b n (draw ω) := by
  classical
  have mono (p p' : Option Bool) (hs : ∀ a, q.Close a b → B.gate q p a ⊆ B.gate q p' a) :
      B.estimate τ u q p none I b n (draw ω) ≤ B.estimate τ u q p' none I b n (draw ω) := by
    rw [h.estimate_edges hi, h.estimate_edges hi]
    refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg ?_ ?_) (Nat.cast_nonneg _)
    · apply filter_subset_filter
      intro y hy
      obtain ⟨hya, hyb⟩ := mem_cells.mp hy
      exact mem_cells.mpr ⟨hs a (mem_neighborhood.mp (hi ha)) hya, hs b (q.refl b) hyb⟩
    · intro y _ _
      unfold draw bit
      positivity
  exact ⟨mono _ _ (fun a ha ↦ (h.sand a ha).1), mono _ _ (fun a ha ↦ (h.sand a ha).2)⟩

theorem estimate_split (B : Book) (q : Params) (τ u : Table) (p : Option Bool)
    (I : Finset ℕ) (b : ℕ) (n : ℤ) (x : Key → ℝ) :
    B.estimate τ u q p none I b n x = B.estimate τ u q p (some false) I b n x +
      B.estimate τ u q p (some true) I b n x := by
  classical
  have hl (a : ℕ) (i j : Key) :
      B.line τ u q p none a b n i j = B.line τ u q p (some false) a b n i j +
        B.line τ u q p (some true) a b n i j := by
    unfold line
    rw [← mul_add, add_comm]
    apply congrArg (ords a b * ·)
    simpa only [edges, test, true_and, filter_filter, and_assoc, and_left_comm, and_comm] using
      (card_filter_add_card_filter_not (s := (B.edges τ q p none a b n).filter fun y ↦
        B.key τ u a y = i ∧ B.key τ u b (n-y) = j) (B.exceptional τ a b n)).symm
  simp only [estimate, quadSum, graph, hl, sum_add_distrib, Nat.cast_add, add_mul]

end Erdos66.Book
