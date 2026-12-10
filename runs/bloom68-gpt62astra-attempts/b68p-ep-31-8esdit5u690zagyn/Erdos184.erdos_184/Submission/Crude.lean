import Submission.Posa
import Submission.Fits
import Submission.GlobalGraph

/-!
# A crude unconditional bound for cycle and edge decompositions

For a graph of order at most `N`, scale the summable degree credits of
`Global` by `4 * N ^ ε`. Each cycle supplied by Pósa's lemma then releases
at least one unit of budget. A vertex of degree at most one pays for its
incident edges from its own credit.
-/

open SimpleGraph Finset

namespace EG184

universe u

namespace Crude

open Global

open Classical in
/-- The terminals alone pay for the cycle. Bound the two factors in
`(d+1)^(1+ε)` separately, by `4 * R.card` and `N^ε` respectively. -/
private lemma terminals_pay {ε : ℝ} (hε : 0 ≤ ε) {V : Type*} [Fintype V]
    (G : SimpleGraph V) {N : ℕ} (hV : Fintype.card V ≤ N) {R : Finset V}
    (hR : R.Nonempty) (hext : (R.biUnion (fun x => G.neighborFinset x) \ R).card ≤ 2 * R.card) :
    1 ≤ (4 * (N : ℝ) ^ ε) * ∑ x ∈ R, weight ε (G.degree x) := by
  classical
  let Y := R.biUnion fun x => G.neighborFinset x
  have hsize : (R ∪ Y).card ≤ 3 * R.card := calc
    _ = (R ∪ (Y \ R)).card := by rw [union_sdiff_self_eq_union]
    _ ≤ R.card + (Y \ R).card := card_union_le _ _
    _ ≤ _ := by change (Y \ R).card ≤ 2 * R.card at hext; omega
  have hr : 0 < (R.card : ℝ) := by exact_mod_cast hR.card_pos
  have hterm (x : V) (hx : x ∈ R) :
      1 / (R.card : ℝ) ≤ (4 * (N : ℝ) ^ ε) * weight ε (G.degree x) := by
    have hd : G.degree x ≤ (R ∪ Y).card :=
      card_le_card fun y hy => mem_union_right _ (mem_biUnion.mpr ⟨x, hx, hy⟩)
    have hdR : (G.degree x : ℝ) + 1 ≤ 4 * R.card := by
      exact_mod_cast (show G.degree x + 1 ≤ 4 * R.card by have := hR.card_pos; omega)
    have hdN : (G.degree x : ℝ) + 1 ≤ N := by
      exact_mod_cast (G.degree_lt_card_verts x).trans_le hV
    rw [weight, ← div_eq_mul_inv, div_le_div_iff₀ hr (by positivity), one_mul,
      Real.rpow_add (by positivity), Real.rpow_one]
    calc
      _ ≤ (4 * (R.card : ℝ)) * (N : ℝ) ^ ε :=
        mul_le_mul hdR (Real.rpow_le_rpow (by positivity) hdN hε) (by positivity) (by positivity)
      _ = _ := by ring
  calc
    1 = ∑ _x ∈ R, 1 / (R.card : ℝ) := by simp [hr.ne']
    _ ≤ ∑ x ∈ R, (4 * (N : ℝ) ^ ε) * weight ε (G.degree x) := sum_le_sum hterm
    _ = _ := (mul_sum ..).symm

open Classical in
/-- Removing even an isolated vertex releases its initial unit of credit. -/
private lemma singleton_releases {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) (ε : ℝ) :
    potential ε (G.induce (↑(({x} : Finset V)ᶜ) : Set V)) + 1 ≤ potential ε G := by
  classical
  have hone : 1 ≤ credit ε (G.degree x) := calc
    1 = credit ε 0 := by simp [credit, weight]
    _ ≤ _ := credit_mono ε (Nat.zero_le _)
  calc
    _ ≤ (∑ y ∈ ({x} : Finset V)ᶜ, credit ε (G.degree y)) + credit ε (G.degree x) :=
      add_le_add (potential_induce_le G ε _) hone
    _ = _ := by simpa only [sum_singleton, potential] using
        sum_compl_add_sum ({x} : Finset V) (fun y => credit ε (G.degree y))

/-- Keep the scale `N` fixed throughout deletions. The lexicographic measure
allows vertex deletions (including isolates) and cycle-edge deletions. -/
private theorem fits_budget {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hV : Fintype.card V ≤ N) :
    Fits G ((4 * (N : ℝ) ^ ε) * potential ε G) := by
  classical
  rcases isEmpty_or_nonempty V with hempty | hne
  · have hG : G = ⊥ := Subsingleton.elim _ _
    simpa [hG, potential] using (fits_bot (V := V))
  let A := 4 * (N : ℝ) ^ ε
  have hA : 0 ≤ A := by dsimp [A]; positivity
  rcases posa G with ⟨x, hx⟩ | ⟨R, v, p, hR, hext, hp, hcover⟩
  · let U := ({x} : Finset V)ᶜ
    let H := G.induce (U : Set V)
    have hsm : Fintype.card U < Fintype.card V := (Fintype.card_coe U).trans_lt
      ((card_compl_lt_iff_nonempty _).mpr (singleton_nonempty x))
    have hf := fits_glue_vertices (fits_touch_singleton G x) (fits_budget hε H (hsm.le.trans hV))
    have hN : 1 ≤ (N : ℝ) := by exact_mod_cast Fintype.card_pos.trans_le hV
    have hxA : (G.degree x : ℝ) ≤ A := by
      have hdeg : (G.degree x : ℝ) ≤ 1 := by exact_mod_cast hx
      dsimp [A]; linarith [Real.one_le_rpow hN hε]
    apply fits_mono hf
    calc
      _ ≤ A * (potential ε H + 1) := by rw [mul_add, mul_one]; linarith only [hxA]
      _ ≤ _ := mul_le_mul_of_nonneg_left (singleton_releases G x ε) hA
  · let H := G \ p.toSubgraph.spanningCoe
    have hpay : 1 ≤ A * ∑ x ∈ p.support.toFinset, weight ε (G.degree x) :=
      (terminals_pay hε G hV hR hext).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => weight_nonneg ε (G.degree x))) hA)
    have hdrop : A * potential ε H + 1 ≤ A * potential ε G := calc
      _ ≤ A * (potential ε H + ∑ x ∈ p.support.toFinset, weight ε (G.degree x)) := by
        rw [mul_add]; exact add_le_add le_rfl hpay
      _ ≤ _ := mul_le_mul_of_nonneg_left (cycle_releases hp ε) hA
    have hproper : H < G := lt_of_le_of_ne sdiff_le (fun he => by rw [he] at hdrop; linarith)
    have hf := fits_sup disjoint_sdiff_self_left (fits_budget hε H hV) (fits_cycle hp)
    rw [show H ⊔ p.toSubgraph.spanningCoe = G from sdiff_sup_cancel p.toSubgraph.spanningCoe_le] at hf
    exact fits_mono hf hdrop
termination_by (Fintype.card V, G.edgeSet.ncard)
decreasing_by
  · exact Prod.Lex.left _ _ hsm
  · exact Prod.Lex.right _ (Set.ncard_lt_ncard (edgeSet_strict_mono hproper))

end Crude

open Global in
/-- For every positive exponent increment, the p-series gives a uniform
constant, independent of the vertex type and graph. -/
theorem fits_crude_of_pos {ε : ℝ} (hε : 0 < ε) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fits G ((4 * ∑' i, weight ε i) * (Fintype.card V : ℝ) ^ (1 + ε)) := by
  apply fits_mono (Crude.fits_budget hε.le G le_rfl)
  calc
    _ ≤ (4 * (Fintype.card V : ℝ) ^ ε) * ((∑' i, weight ε i) * Fintype.card V) :=
      mul_le_mul_of_nonneg_left (potential_bound hε G) (by positivity)
    _ = _ := by
      rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one hε.le, Real.rpow_one]; ring

/-- An unconditional `O(n^1.005)` decomposition into cycles and single edges. -/
theorem crude_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    Fits G (C * (Fintype.card V : ℝ) ^ (1.005 : ℝ)) := by
  refine ⟨4 * ∑' i, Global.weight 0.005 i, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (tsum_nonneg (Global.weight_nonneg _))
  · intro V _ G
    simpa only [show 1 + (0.005 : ℝ) = 1.005 by norm_num] using
      fits_crude_of_pos (by norm_num : (0 : ℝ) < 0.005) G

/-- A graph supported on at most `6 * n^0.99` vertices has a linear budget
at scale `n`, regardless of how many isolated vertices it has. -/
theorem crude_small_support : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
    (n : ℕ), (G.support.ncard : ℝ) ≤ 6 * (n : ℝ) ^ (0.99 : ℝ) → Fits G (C * n) := by
  classical
  obtain ⟨K, hK, hfits⟩ := crude_bound.{u}
  refine ⟨K * (6 : ℝ) ^ (1.005 : ℝ), by positivity, ?_⟩
  intro V _ G n hs
  apply fits_induce_support_iff.mp
  apply fits_mono (hfits (G.induce G.support))
  rw [Set.fintypeCard_eq_ncard]
  have hpow : ((n : ℝ) ^ (0.99 : ℝ)) ^ (1.005 : ℝ) ≤ n := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · norm_num
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
  calc
    _ ≤ K * (6 * (n : ℝ) ^ (0.99 : ℝ)) ^ (1.005 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hs (by norm_num)) hK
    _ = (K * (6 : ℝ) ^ (1.005 : ℝ)) * (((n : ℝ) ^ (0.99 : ℝ)) ^ (1.005 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by positivity), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end EG184
