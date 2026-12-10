import Submission.Proof.F160UpperBasics

/-! Two-choice dependent random choice, as exact finite double-counting.
We count ORDERED bad pairs, retaining the exact integer codegree bound
codeg < t implies codeg ≤ t-1. At t=24 this proves scaffold constant12. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace F160.Upper
open SimpleGraph Finset
open scoped Classical
attribute [local instance 2000] graphDecidable
universe u
variable {V : Type u} [Fintype V]

/-- Count common neighbors of ordered samples, with repetitions allowed. -/
theorem sum_codeg (G : SimpleGraph V) :
    (∑ xy : V × V, codeg G xy.1 xy.2) = ∑ v : V, (G.degree v)^2 := by
  let R : (V × V) → V → Prop := fun xy v => G.Adj v xy.1 ∧ G.Adj v xy.2
  have above (xy : V × V) : bipartiteAbove R univ xy = common G xy.1 xy.2 := by
    ext v; simp [bipartiteAbove, R, G.adj_comm]
  have below (v : V) : bipartiteBelow R univ v = G.neighborFinset v ×ˢ G.neighborFinset v := by
    ext xy; simp [bipartiteBelow, R]
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    (s := (univ : Finset (V × V))) (t := (univ : Finset V))
  simpa only [above, below, card_product, G.card_neighborFinset_eq_degree, codeg, pow_two] using h

noncomputable def badPairs (G : SimpleGraph V) (t : ℕ) : Finset (V × V) :=
  univ.filter (fun ab => ab.1 ≠ ab.2 ∧ codeg G ab.1 ab.2 < t)
noncomputable def badIn (G : SimpleGraph V) (t : ℕ) (U : Finset V) : Finset (V × V) :=
  (badPairs G t).filter (fun ab => ab.1 ∈ U ∧ ab.2 ∈ U)
@[simp] theorem mem_badIn (G : SimpleGraph V) (t : ℕ) (U : Finset V) (a b : V) :
    (a,b) ∈ badIn G t U ↔ a ≠ b ∧ codeg G a b < t ∧ a ∈ U ∧ b ∈ U := by
  simp [badIn,badPairs,and_assoc]

/-- The exact sum is a low-codegree square sum; its uniform bound pays
for every ordered bad pair in every sampled common neighborhood. -/
theorem sum_badIn_le (G : SimpleGraph V) (t : ℕ) :
    (∑ xy : V × V, (badIn G t (common G xy.1 xy.2)).card) ≤ (t-1)^2 * (Fintype.card V)^2 := by
  let R : (V × V) → (V × V) → Prop := fun xy ab =>
    ab ∈ badPairs G t ∧ ab.1 ∈ common G xy.1 xy.2 ∧ ab.2 ∈ common G xy.1 xy.2
  have above (xy : V × V) : bipartiteAbove R univ xy = badIn G t (common G xy.1 xy.2) := by
    ext ab; simp [bipartiteAbove, R, badIn]
  have below (ab : V × V) : bipartiteBelow R univ ab =
      if ab ∈ badPairs G t then common G ab.1 ab.2 ×ˢ common G ab.1 ab.2 else ∅ := by
    ext xy
    by_cases h : ab ∈ badPairs G t <;>
      simp [bipartiteBelow,R,h,G.adj_comm,and_left_comm,and_comm,and_assoc]
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    (s := (univ : Finset (V × V))) (t := (univ : Finset (V × V)))
  rw [show (∑ xy : V × V, (badIn G t (common G xy.1 xy.2)).card) =
      ∑ ab : V × V, (bipartiteBelow R univ ab).card by simpa only [above] using h]
  calc
    _ ≤ ∑ _ab : V × V, (t-1)^2 := by
      apply sum_le_sum
      intro ab _
      rw [below]
      by_cases hb : ab ∈ badPairs G t
      · rw [if_pos hb, card_product]
        have hl : codeg G ab.1 ab.2 ≤ t-1 := by
          have hlt := (mem_filter.1 hb).2.2
          omega
        simpa only [codeg,pow_two] using Nat.mul_le_mul hl hl
      · simp [hb]
    _ = _ := by simp [Fintype.card_prod]; ring

/-- Genuine finite DRC endpoint. No preselected rich set is a hypothesis. -/
theorem exists_good_set (G : SimpleGraph V) (t k : ℕ)
    (hdense : (((t-1 : ℕ) : ℝ)^2 + k) * (Fintype.card V : ℝ)^3 < (2 * (G.edgeFinset.card : ℝ))^2) :
    ∃ A : Finset V, k ≤ A.card ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → t ≤ codeg G a b := by
  have hsample : ∃ xy : V × V,
      (badIn G t (common G xy.1 xy.2)).card + k ≤ codeg G xy.1 xy.2 := by
    by_contra! hn
    have hcN : (∑ xy : V × V, codeg G xy.1 xy.2) ≤
        (t-1)^2 * Fintype.card V ^ 2 + k * Fintype.card V ^ 2 := by
      calc
        _ ≤ ∑ xy : V × V, ((badIn G t (common G xy.1 xy.2)).card + k) :=
          sum_le_sum fun xy _ => (hn xy).le
        _ = (∑ xy : V × V, (badIn G t (common G xy.1 xy.2)).card) +
            k * Fintype.card V ^ 2 := by simp [sum_add_distrib,Fintype.card_prod]; ring
        _ ≤ _ := Nat.add_le_add_right (sum_badIn_le G t) _
    have hc : (∑ xy : V × V, (codeg G xy.1 xy.2 : ℝ)) ≤
        ((t-1 : ℕ):ℝ)^2 * (Fintype.card V : ℝ)^2 + k*(Fintype.card V : ℝ)^2 := by exact_mod_cast hcN
    have hsq := @sq_sum_le_card_mul_sum_sq V ℝ _ _ _ _ univ (fun v => (G.degree v : ℝ))
    have hdegree : (∑ v : V, (G.degree v : ℝ)) = 2 * G.edgeFinset.card := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsum : (∑ xy : V × V, (codeg G xy.1 xy.2 : ℝ)) = ∑ v : V, (G.degree v : ℝ)^2 := by
      exact_mod_cast sum_codeg G
    rw [hdegree, card_univ] at hsq
    rw [hsum] at hc
    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Fintype.card V) : (0:ℝ) ≤ Fintype.card V)
    nlinarith [hdense]
  obtain ⟨xy,hxy⟩ := hsample
  let U := common G xy.1 xy.2
  let D := (badIn G t U).image Prod.fst
  have hDU : D ⊆ U := by
    intro a ha
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.1 ha
    exact ((mem_badIn G t U a b).1 hab).2.2.1
  have hcardD : D.card ≤ (badIn G t U).card := card_image_le
  have hpart := card_sdiff_add_card_eq_card hDU
  refine ⟨U \ D, ?_, ?_⟩
  · change (badIn G t U).card + k ≤ U.card at hxy
    omega
  · intro a ha b hb hab
    by_contra! hlow
    have hp : (a,b) ∈ badIn G t U := (mem_badIn G t U a b).2
      ⟨hab,hlow,(mem_sdiff.1 ha).1,(mem_sdiff.1 hb).1⟩
    exact (mem_sdiff.1 ha).2 (mem_image_of_mem Prod.fst hp)

/-- An ordinary arbitrary-host two-choice DRC bound. -/
theorem good_eight_of_dense (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (he : 12 * Fintype.card V * Real.sqrt (Fintype.card V) < (G.edgeFinset.card : ℝ)) :
    ∃ A : Finset V, 8 ≤ A.card ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 24 ≤ codeg G a b := by
  apply exists_good_set G 24 8
  let n : ℝ := Fintype.card V
  have hn0 : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hs : (Real.sqrt n)^2 = n := Real.sq_sqrt hn0.le
  have hp : 0 ≤ 12*n*Real.sqrt n := by positivity
  have he' : 12*n*Real.sqrt n < (G.edgeFinset.card : ℝ) := he
  have hsq : (12*n*Real.sqrt n)^2 < (G.edgeFinset.card : ℝ)^2 := by nlinarith
  change ((23:ℝ)^2 + 8) * n^3 < (2*(G.edgeFinset.card : ℝ))^2
  have hid : (12*n*Real.sqrt n)^2 = 144*n^3 := by nlinarith [sq_nonneg (n * Real.sqrt n)]
  nlinarith [pow_pos hn0 3]
end F160.Upper
