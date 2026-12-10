import FormalConjecturesUtil
import Submission.WQuotTail

/-!
# Abundance of root pairs with intersecting pools

The pools are rows of an incidence relation; membership in another vertex's pool need not
be symmetric. We count collisions by their common column, then charge them to the light
support, the ambient graph's ordered off-diagonal codegree tail, or the diagonal.
-/

namespace Erdos713.Residual31

open Finset Filter Erdos713.QuotTail

section Rectangular

variable {X Y : Type*} [Fintype X] [DecidableEq Y]

section Support

variable [DecidableEq X]

/-- Ordered pairs of *distinct* roots with at least one common pool element. -/
def offDiagPoolSupport (U : X → Finset Y) : Finset (X × X) :=
  univ.filter fun p ↦ p.1 ≠ p.2 ∧ (U p.1 ∩ U p.2).Nonempty

theorem offDiagPoolSupport_subset (U : X → Finset Y) :
    offDiagPoolSupport U ⊆ univ.filter (fun p : X × X ↦ (U p.1 ∩ U p.2).Nonempty) := by
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2⟩

/-- Forget distinctness and divide out a positive cutoff. This gives the cardinal of the
unrestricted support relation, as needed by dense biclique estimates. -/
theorem poolSupport_card_of_offDiag (U : X → Finset Y) {h : ℕ} (hh : 0 < h) {A : ℝ}
    (hoff : A ≤ (h : ℝ) * #(offDiagPoolSupport U)) :
    A / h ≤ (#(univ.filter (fun p : X × X ↦ (U p.1 ∩ U p.2).Nonempty)) : ℝ) := by
  calc
    _ ≤ (#(offDiagPoolSupport U) : ℝ) := (div_le_iff₀' (by exact_mod_cast hh)).mpr hoff
    _ ≤ _ := by exact_mod_cast card_le_card (offDiagPoolSupport_subset U)

end Support

/-- Convert the unrestricted pair cardinal to a column sum. The right side is
definitionally `Biclique12.edges (fun a b ↦ (U a ∩ U b).Nonempty)` when that module is
available; it is written using `QuotTail.edgeMass` to avoid a dependency on the seed API. -/
theorem poolSupport_card_eq_column_mass (U : X → Finset Y) :
    #(univ.filter (fun p : X × X ↦ (U p.1 ∩ U p.2).Nonempty)) =
      edgeMass (fun b a ↦ (U a ∩ U b).Nonempty) univ univ := by
  simp only [card_filter, edgeMass, Fintype.sum_prod_type]
  rw [sum_comm]

variable [Fintype Y]

/-- Count all ordered pool collisions, including repeated roots, by their common column. -/
theorem pool_collision_count (U : X → Finset Y) :
    (∑ a, ∑ b, #(U a ∩ U b)) = ∑ x, #(univ.filter fun a ↦ x ∈ U a) ^ 2 := by
  let R (p : X × X) (x : Y) : Prop := x ∈ U p.1 ∧ x ∈ U p.2
  have row (p : X × X) : univ.bipartiteAbove R p = U p.1 ∩ U p.2 := by
    ext x; simp [R]
  have col (x : Y) : univ.bipartiteBelow R x =
      (univ.filter fun a ↦ x ∈ U a) ×ˢ (univ.filter fun b ↦ x ∈ U b) := by
    ext p; simp [R]
  calc
    _ = ∑ p : X × X, #(univ.bipartiteAbove R p) := by simp only [row, Fintype.sum_prod_type]
    _ = ∑ x, #(univ.bipartiteBelow R x) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = _ := by simp only [col, card_product, sq]

/-- Cauchy–Schwarz on the *column* loads bounds the squared pool mass. -/
theorem pool_mass_sq_le_collisions (U : X → Finset Y) :
    (∑ a, #(U a)) ^ 2 ≤ Fintype.card Y * ∑ a, ∑ b, #(U a ∩ U b) := by
  let R (a : X) (x : Y) : Prop := x ∈ U a
  have row (a : X) : univ.bipartiteAbove R a = U a := by ext x; simp [R]
  have mass : (∑ a, #(U a)) = ∑ x, #(univ.filter fun a ↦ x ∈ U a) := by
    simpa only [row, bipartiteBelow, R] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ) R)
  rw [mass, pool_collision_count]
  exact sq_sum_le_card_mul_sum_sq

end Rectangular

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Split collisions into at most `h` per supported light pair, the ambient heavy tail,
and the diagonal. The diagonal costs exactly the pool mass, not a codegree-tail term. -/
theorem pool_collisions_le_support_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : V → Finset V) (h : ℕ) (hU : ∀ a, U a ⊆ G.neighborFinset a) :
    (∑ a, ∑ b, #(U a ∩ U b)) ≤
      h * #(offDiagPoolSupport U) + tailMass G.Adj h + ∑ a, #(U a) := by
  let good (a b : V) : Prop := a ≠ b ∧ (U a ∩ U b).Nonempty
  have dom (a b : V) : #(U a ∩ U b) ≤ coIn G.Adj univ a b := by
    apply card_le_card
    intro x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(G.mem_neighborFinset a x).mp (hU a ha), (G.mem_neighborFinset b x).mp (hU b hb)⟩
  have point (a b : V) : #(U a ∩ U b) ≤
      (if good a b then h else 0) + wt G.Adj h a b + (if a = b then #(U a) else 0) := by
    by_cases hab : a = b
    · subst b; simp [good, wt]
    have hc := dom a b
    by_cases ht : h < coIn G.Adj univ a b
    · rw [wt, if_pos (show a ≠ b ∧ h < coIn G.Adj univ a b from ⟨hab, ht⟩)]; omega
    by_cases hi : (U a ∩ U b).Nonempty
    · rw [if_pos (show good a b from ⟨hab, hi⟩)]; omega
    · simp [not_nonempty_iff_eq_empty.mp hi]
  have count : (∑ a, ∑ b, if good a b then h else 0) = h * #(offDiagPoolSupport U) := calc
    _ = ∑ p : V × V, if good p.1 p.2 then h else 0 := (Fintype.sum_prod_type _).symm
    _ = ∑ _p ∈ offDiagPoolSupport U, h := by
      rw [offDiagPoolSupport, sum_filter]
    _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ a, ∑ b, ((if good a b then h else 0) + wt G.Adj h a b +
          (if a = b then #(U a) else 0)) := sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ point a b
    _ = _ := by simp [sum_add_distrib, count, tailMass]

/-- Finite, division-free support estimate. The tail is `QuotTail.tailMass` of `G` itself;
no tail hypothesis on the pools or on their transpose is needed. -/
theorem pool_mass_sq_le_support_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : V → Finset V) (h : ℕ) (hU : ∀ a, U a ⊆ G.neighborFinset a) :
    (∑ a, #(U a)) ^ 2 ≤ Fintype.card V *
      (h * #(offDiagPoolSupport U) + tailMass G.Adj h + ∑ a, #(U a)) :=
  (pool_mass_sq_le_collisions U).trans
    (Nat.mul_le_mul_left _ (pool_collisions_le_support_tail G U h hU))

/-- At the `n * √n` pool-mass scale, the weighted support, ambient tail and diagonal
together pay at least `ε² * n²`. This form allows arbitrary tail and diagonal budgets. -/
theorem pool_density_le_support_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : V → Finset V) (h : ℕ) (hU : ∀ a, U a ⊆ G.neighborFinset a) {ε : ℝ} (hε : 0 ≤ ε)
    (hmass : ε * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ≤ ∑ a, (#(U a) : ℝ)) :
    ε ^ 2 * (Fintype.card V : ℝ) ^ 2 ≤
      (h : ℝ) * #(offDiagPoolSupport U) + tailMass G.Adj h + ∑ a, (#(U a) : ℝ) := by
  let n : ℝ := Fintype.card V
  let M : ℝ := ∑ a, (#(U a) : ℝ)
  change ε * n * Real.sqrt n ≤ M at hmass
  change ε ^ 2 * n ^ 2 ≤ (h : ℝ) * #(offDiagPoolSupport U) + tailMass G.Adj h + M
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rcases hn.eq_or_lt with hz | hpos
  · simp only [← hz, zero_pow (by decide : 2 ≠ 0), mul_zero]; dsimp only [M]; positivity
  have hcs : M ^ 2 ≤ n * ((h : ℝ) * #(offDiagPoolSupport U) + tailMass G.Adj h + M) := by
    dsimp only [M, n]; exact_mod_cast pool_mass_sq_le_support_tail G U h hU
  apply le_of_mul_le_mul_left (a := n) _ hpos
  calc
    _ = (ε * n * Real.sqrt n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn]; ring
    _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hmass 2
    _ ≤ _ := hcs

/-- Explicit large-order estimate. The condition `4*K ≤ ε²*√n` makes the diagonal
cost at most `ε²*n²/4`; the same budget for the coarse tail leaves half the mass on support. -/
theorem offDiagPoolSupport_dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : V → Finset V) (h : ℕ) (hU : ∀ a, U a ⊆ G.neighborFinset a) {ε K : ℝ} (hε : 0 ≤ ε)
    (hdeg : ∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt (Fintype.card V))
    (hlarge : 4 * K ≤ ε ^ 2 * Real.sqrt (Fintype.card V))
    (hmass : ε * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) ≤ ∑ a, (#(U a) : ℝ))
    (htail : (tailMass G.Adj h : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) ^ 2 / 4) :
    ε ^ 2 * (Fintype.card V : ℝ) ^ 2 / 2 ≤ (h : ℝ) * #(offDiagPoolSupport U) := by
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  change 4 * K ≤ ε ^ 2 * Real.sqrt n at hlarge
  have hrow : K * Real.sqrt n ≤ ε ^ 2 * n / 4 := by
    have H := mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg n)
    rw [mul_assoc (ε ^ 2), Real.mul_self_sqrt hn] at H
    linarith only [H]
  have hdiag : (∑ a, (#(U a) : ℝ)) ≤ ε ^ 2 * n ^ 2 / 4 := calc
    _ ≤ ∑ _a : V, K * Real.sqrt n := by
      refine sum_le_sum fun a _ ↦ le_trans ?_ (hdeg a)
      exact_mod_cast (show #(U a) ≤ G.degree a from card_le_card (hU a))
    _ = n * (K * Real.sqrt n) := by simp [n]
    _ ≤ n * (ε ^ 2 * n / 4) := mul_le_mul_of_nonneg_left hrow hn
    _ = _ := by ring
  linarith only [pool_density_le_support_tail G U h hU hε hmass, htail, hdiag]

end Graph

/-- For fixed `ε > 0` and degree constant `K`, the order threshold is uniform over all
graphs, asymmetric pools, and cutoffs. The tail is only required at the chosen cutoff. -/
theorem eventually_offDiagPoolSupport_dense (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (U : Fin n → Finset (Fin n)) (h : ℕ), (∀ a, U a ⊆ G.neighborFinset a) →
      (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) →
      ε * n * Real.sqrt n ≤ ∑ a, (#(U a) : ℝ) →
      (tailMass G.Adj h : ℝ) ≤ ε ^ 2 * (n : ℝ) ^ 2 / 4 →
      ε ^ 2 * (n : ℝ) ^ 2 / 2 ≤ (h : ℝ) * #(offDiagPoolSupport U) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : ∀ᶠ n : ℕ in atTop, 4 * K / ε ^ 2 ≤ Real.sqrt n := tendsto_atTop.mp ht _
  filter_upwards [hl] with n hn
  intro G _ U h hU hd hm hc
  have hlarge : 4 * K ≤ ε ^ 2 * Real.sqrt n := (div_le_iff₀' (sq_pos_of_pos hε)).mp hn
  have hdense := offDiagPoolSupport_dense (K := K) G U h hU hε.le
  simp only [Fintype.card_fin] at hdense
  exact hdense hd hlarge hm hc

/-- Downstream density form: for cutoff `h ≥ 1`, use `δ = ε²/(2*h)` in the relation
`R a b := (U a ∩ U b).Nonempty`. Its cardinal here does not require `a ≠ b`. -/
theorem eventually_poolSupport_dense (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (U : Fin n → Finset (Fin n)) (h : ℕ), 1 ≤ h → (∀ a, U a ⊆ G.neighborFinset a) →
      (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) →
      ε * n * Real.sqrt n ≤ ∑ a, (#(U a) : ℝ) →
      (tailMass G.Adj h : ℝ) ≤ ε ^ 2 * (n : ℝ) ^ 2 / 4 →
      ε ^ 2 / (2 * (h : ℝ)) * (n : ℝ) ^ 2 ≤
        (#(univ.filter (fun p : Fin n × Fin n ↦ (U p.1 ∩ U p.2).Nonempty)) : ℝ) := by
  filter_upwards [eventually_offDiagPoolSupport_dense K hε] with n hn
  intro G _ U h hh hU hd hm hc
  rw [div_mul_eq_mul_div, ← div_div]
  exact poolSupport_card_of_offDiag U hh (hn G U h hU hd hm hc)

end Erdos713.Residual31
