import Submission.Proof713.Twins713.Common

/-!
# Finite exceptions to a common-neighbor threshold

Pairs are ordered throughout. The nonordinary set includes the diagonal;
`loosePairs`, on the other hand, counts only distinct endpoints of codegree two.
A low-degree common witness can spoil at most `D²` endpoint pairs. Outside these
three errors the two witness neighborhoods intersect in at least
`⌈D - 2 * δ * √n⌉₊` vertices.
-/

namespace Erdos713.Twins
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Two-join endpoint pairs admitting an ordered pair of distinct witnesses with
large one-sided neighborhood difference. Each endpoint pair is counted once. -/
def loosePairs (G : SimpleGraph V) (δ : ℝ) : Finset (V × V) := univ.filter fun p ↦
  p.1 ≠ p.2 ∧ cg G p.1 p.2 = 2 ∧
    ∃ w ∈ cn G p.1 p.2, ∃ s ∈ cn G p.1 p.2, w ≠ s ∧
      δ * √(Fintype.card V) < (#(G.neighborFinset w \ G.neighborFinset s) : ℝ)

def looseCount (G : SimpleGraph V) (δ : ℝ) : ℕ := #(loosePairs G δ)

private theorem inter_eq_cn (G : SimpleGraph V) (u v : V)
    [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)] :
    G.neighborFinset u ∩ G.neighborFinset v = cn G u v := by ext; simp

private theorem row_eq_cn (G : SimpleGraph V) (u : V) [Fintype (G.neighborSet u)] :
    G.neighborFinset u = cn G u u := by ext; simp

/-- Finset-extensional bridge to the intersection-based `Seq.loose` predicate.
It holds for any adjacency decision procedure, not just the classical one. -/
theorem loosePairs_eq_filter_inter (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ) :
    loosePairs G δ = (univ : Finset (V × V)).filter fun p ↦
      p.1 ≠ p.2 ∧ #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) = 2 ∧
        ∃ w ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2,
        ∃ s ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2, w ≠ s ∧
          δ * √(Fintype.card V) < (#(G.neighborFinset w \ G.neighborFinset s) : ℝ) := by
  ext p
  simp only [loosePairs, cg, mem_filter, ↓inter_eq_cn, row_eq_cn]

namespace Threshold

/-- Complement of the distinct, codegree-two pairs. -/
def nonordinary (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun p ↦ ¬ (p.1 ≠ p.2 ∧ cg G p.1 p.2 = 2)

private theorem sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, G.degree v = #(flags G) :=
  G.sum_degrees_eq_twice_card_edges.trans (card_flags_eq_twice_edges G).symm

/-- Double count ordered length-two walks, including walks with equal endpoints. -/
private theorem sum_cg (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ p : V × V, cg G p.1 p.2) = ∑ w, G.degree w ^ 2 := by
  classical
  let R (w : V) (p : V × V) := w ∈ cn G p.1 p.2
  have above (w : V) : univ.bipartiteAbove R w = G.neighborFinset w ×ˢ G.neighborFinset w := by
    ext p
    simp only [mem_bipartiteAbove, mem_univ, true_and, R, mem_cn, mem_product, mem_neighborFinset]
    exact and_congr (G.adj_comm _ _) (G.adj_comm _ _)
  have below (p : V × V) : univ.bipartiteBelow R p = cn G p.1 p.2 := by ext; simp [R]
  simpa only [above, below, card_product, card_neighborFinset_eq_degree, ← sq, cg]
    using (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ) R).symm

/-- Natural Cauchy--Schwarz lower bound for the full codegree mass. -/
theorem flags_sq_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(flags G)^2 ≤ Fintype.card V * ∑ p : V × V, cg G p.1 p.2 := by
  rw [sum_cg]
  simpa only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one, sum_degree]
    using sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ ↦ 1) (G.degree ·)

/-- One unit of deficit or excess pays for each nonordinary off-diagonal pair.
On the diagonal we separate the `degree` contribution to the full walk count. -/
theorem nonordinary_add_mass_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(nonordinary G) + (∑ p : V × V, cg G p.1 p.2) ≤
      2 * Fintype.card V ^ 2 + #(flags G) + 2 * excess G 2 := by
  classical
  have self (x : V) : cg G x x = G.degree x := by
    rw [cg, ← row_eq_cn G x, card_neighborFinset_eq_degree]
  have localLe (x y : V) : (if ¬ (x ≠ y ∧ cg G x y = 2) then 1 else 0) + cg G x y ≤
      2 + (if x = y then G.degree x else 0) + 2 * (if x ≠ y then cg G x y - 2 else 0) := by
    by_cases h : x = y
    · subst y; simp [self]
    · by_cases h₂ : cg G x y = 2 <;> simp [h, h₂]
      omega
  calc
    _ = ∑ x, ∑ y, ((if ¬ (x ≠ y ∧ cg G x y = 2) then 1 else 0) + cg G x y) := by
      simp only [nonordinary, card_filter, Fintype.sum_prod_type, sum_add_distrib]
    _ ≤ ∑ x, ∑ y, (2 + (if x = y then G.degree x else 0) +
        2 * (if x ≠ y then cg G x y - 2 else 0)) :=
      sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ localLe x y
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, excess, Fintype.sum_prod_type, sum_ite_eq,
        mem_univ, if_true, sum_degree, sum_const, card_univ, smul_eq_mul]
      ring

/-- The available integral threshold for tolerance `δ`. The natural ceiling also
handles a negative candidate, and for `0 ≤ δ` the threshold never exceeds the integer cap. -/
def candidate (n D : ℕ) (δ : ℝ) : ℕ := ⌈(D : ℝ) - 2 * δ * √n⌉₊

/-- Vertices using less than the cap by more than the witness tolerance. -/
def low (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (δ : ℝ) : Finset V :=
  univ.filter fun w ↦ (G.degree w : ℝ) + δ * √(Fintype.card V) < D

/-- Each low vertex accounts for at least `δ * √n` of unused capacity. -/
theorem low_gap (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (δ : ℝ)
    (hd : ∀ w, G.degree w ≤ D) :
    (#(low G D δ) : ℝ) * (δ * √(Fintype.card V)) ≤ (Fintype.card V : ℝ) * D - #(flags G) := by
  classical
  calc
    _ = ∑ _w ∈ low G D δ, δ * √(Fintype.card V) := by simp
    _ ≤ ∑ w ∈ low G D δ, ((D : ℝ) - G.degree w) := by
      apply sum_le_sum; intro w hw
      have h := (mem_filter.mp hw).2
      change (G.degree w : ℝ) + δ * √(Fintype.card V) < D at h
      linarith
    _ ≤ ∑ w : V, ((D : ℝ) - G.degree w) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ sub_nonneg.mpr (by exact_mod_cast hd w)
    _ = _ := by rw [sum_sub_distrib, ← sum_degree G, Nat.cast_sum]; simp

/-- The ordered endpoint pairs through a member of `L`. -/
private def through (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) : Finset (V × V) :=
  L.biUnion fun w ↦ G.neighborFinset w ×ˢ G.neighborFinset w

private theorem card_through_le (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (D : ℕ)
    (hd : ∀ w, G.degree w ≤ D) : #(through G L) ≤ #L * D^2 := calc
  _ ≤ ∑ w ∈ L, #(G.neighborFinset w ×ˢ G.neighborFinset w) := card_biUnion_le
  _ ≤ ∑ _w ∈ L, D^2 := sum_le_sum fun w _ ↦ by
    simpa only [card_product, card_neighborFinset_eq_degree, ← sq] using Nat.pow_le_pow_left (hd w) 2
  _ = _ := by simp

/-- A deterministic cover: every missing good pair is nonordinary, loose, or
has a low-degree witness. No independence of its two witnesses is needed. -/
theorem cover (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (δ : ℝ)
    (hd : ∀ w, G.degree w ≤ D) :
    Fintype.card V ^ 2 ≤ #(goodPairs G (candidate (Fintype.card V) D δ)) + #(nonordinary G) +
      looseCount G δ + #(low G D δ) * D^2 := by
  classical
  let A := goodPairs G (candidate (Fintype.card V) D δ)
  let B := nonordinary G
  let C := loosePairs G δ
  let E := through G (low G D δ)
  have hcover : univ ⊆ A ∪ B ∪ C ∪ E := by
    rintro ⟨x,y⟩ _
    simp only [mem_union]
    by_cases ho : x ≠ y ∧ cg G x y = 2
    swap
    · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _,ho⟩)))
    by_cases hl : (x,y) ∈ C
    · exact Or.inl (Or.inr hl)
    by_cases he : (x,y) ∈ E
    · exact Or.inr he
    refine Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨mem_univ _, ho.1, ho.2, ?_⟩)))
    intro w hw s hs hws
    have hnlow : w ∉ low G D δ := fun h ↦ he <| mem_biUnion.mpr ⟨w, h, mem_product.mpr
      ⟨(G.mem_neighborFinset w x).mpr (mem_cn.mp hw).1.symm,
       (G.mem_neighborFinset w y).mpr (mem_cn.mp hw).2.symm⟩⟩
    have hdeg : (D : ℝ) ≤ G.degree w + δ * √(Fintype.card V) := by simpa [low] using hnlow
    have hdiff : (#(G.neighborFinset w \ G.neighborFinset s) : ℝ) ≤ δ * √(Fintype.card V) := by
      by_contra! h
      apply hl
      rw [show C = loosePairs G δ from rfl, loosePairs_eq_filter_inter]
      simp only [mem_filter, mem_univ, true_and, inter_eq_cn]
      exact ⟨ho.1, ho.2, w, hw, s, hs, hws, h⟩
    have hcount : #(G.neighborFinset w \ G.neighborFinset s) + cg G w s = G.degree w := by
      simpa only [inter_eq_cn, cg, card_neighborFinset_eq_degree] using
        card_sdiff_add_card_inter (G.neighborFinset w) (G.neighborFinset s)
    apply Nat.ceil_le.mpr
    have hc := congrArg (Nat.cast : ℕ → ℝ) hcount
    push_cast at hc
    linarith only [hdiff, hc, hdeg]
  have hsize : #(A ∪ B ∪ C ∪ E) ≤ #A + #B + #C + #E := by
    have h₁ := card_union_le A B
    have h₂ := card_union_le (A ∪ B) C
    have h₃ := card_union_le (A ∪ B ∪ C) E
    omega
  have hn : Fintype.card V ^ 2 ≤ #A + #B + #C + #E := by
    simpa [sq] using (card_le_card hcover).trans hsize
  exact hn.trans (Nat.add_le_add_left (card_through_le G (low G D δ) D hd) _)

end Threshold
end
end Erdos713.Twins
