import Submission.NonFano.StarRichBiclique
import Submission.NonFano.StarRichSlice

/-! # A graph-independent positive probability of global red–blue richness

Write `n = Fintype.card V`. The uniform `K_{r,r}` test succeeds with probability
at least `β^(r*r)`. A matched red/blue pair in a star has joint law `codeg/Z`,
so on the successful test each matched pair gains a factor at least `n²/Z`
relative to the uniform law. Finally, conditioning **jointly** on the centers
and reds and applying the power-mean inequality gives the `b`-th power bound.

This event does not require separation: the star law is with replacement. A
bound on the probability of separation failures can be used separately, via
`exists_good_of_prob_lt`.
-/
namespace NonFano.StarTest
open Finset
universe u
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All ordered rich pairs; the density hypothesis may include the diagonal. -/
def globalRichPairs (k : ℕ) : Finset (V × V) := univ.filter fun p => k ≤ ThickUI.codeg G p.1 p.2

omit [DecidableEq V] in
/-- Positive total weight implies that uniform vertex sampling is defined. -/
theorem card_pos_of_Z_pos (hZ : 0 < Z G) : 0 < Fintype.card V := by
  rcases isEmpty_or_nonempty V with h | h
  · simp [Z] at hZ
  · exact Fintype.card_pos

/-- Likelihood comparison for the first-blue rectangular event. A pair with
codegree at least `k ≥ 1` costs at least `1/Z` rather than the uniform `1/n²`.
The comparison is only made on good columns, where this inequality holds. -/
theorem firstBlue_dominates_uniform (r k : ℕ) (hk : 1 ≤ k) (hZ : 0 < Z G) :
    ((Fintype.card V : ℝ)^2 / Z G)^r *
        (∑ x : Fin r → V, (∏ i, uniformWt V (x i)) * mass (uniformWt V) (goodBlue G k x)^r) ≤
      ∑ x : Fin r → V, ∏ i, mass (fun v => (ThickUI.codeg G (x i) v : ℝ) / Z G) (goodBlue G k x) := by
  classical
  let L := (Fintype.card V : ℝ)^2 / Z G
  have hL : 0 ≤ L := div_nonneg (sq_nonneg _) hZ.le
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (card_pos_of_Z_pos G hZ).ne'
  have col (x : Fin r → V) (i : Fin r) :
      L * uniformWt V (x i) * mass (uniformWt V) (goodBlue G k x) ≤
        mass (fun v => (ThickUI.codeg G (x i) v : ℝ) / Z G) (goodBlue G k x) := by
    simp only [mass, mul_sum]; apply sum_le_sum; intro v hv
    have h : goodBlue G k x v := (mem_filter.mp hv).2
    calc
      _ = 1 / Z G := by dsimp [L, uniformWt]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hk.trans (h i)) hZ.le
  rw [mul_sum]; apply sum_le_sum; intro x _
  calc
    _ = ∏ i, L * uniformWt V (x i) * mass (uniformWt V) (goodBlue G k x) := by
      simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, L, mul_assoc]
    _ ≤ _ := prod_le_prod (fun i _ => mul_nonneg (mul_nonneg hL (uniformWt_nonneg _))
      (mass_nonneg _ uniformWt_nonneg _)) (fun i _ => col x i)

/-- The version retaining the actual improvement `n²/Z`. -/
theorem rich_prob_lower_ratio (r b : ℕ) {β : ℝ} {k : ℕ} (hβ : 0 ≤ β) (hk : 1 ≤ k)
    (hZ : 0 < Z G) (hdense : β * (Fintype.card V : ℝ)^2 ≤ ((globalRichPairs G k).card : ℝ)) :
    (((Fintype.card V : ℝ)^2 / Z G)^r * β^(r*r))^b ≤ prob G (fun a : Sample r b V => Rich G a k) := by
  have hu := uniform_biclique_lower r r (fun x y => k ≤ ThickUI.codeg G x y) (card_pos_of_Z_pos G hZ) hβ hdense
  have hL : 0 ≤ ((Fintype.card V : ℝ)^2 / Z G)^r := pow_nonneg (div_nonneg (sq_nonneg _) hZ.le) _
  apply le_trans _ (pow_firstBlue_le_prob_rich G r b k hZ)
  apply pow_le_pow_left₀ (mul_nonneg hL (pow_nonneg hβ _)) _ b
  exact (mul_le_mul_of_nonneg_left hu hL).trans (firstBlue_dominates_uniform G r k hk hZ)

/-- Uniform over graphs, orders, and thresholds. The `max` makes it positive
for *every* real cap parameter, even if the upper-bound hypothesis is vacuous. -/
noncomputable def richBound (r b : ℕ) (β K : ℝ) : ℝ := (((max 1 K)⁻¹)^r * β^(r*r))^b

theorem richBound_pos (r b : ℕ) {β K : ℝ} (hβ : 0 < β) : 0 < richBound r b β K := by
  have hK : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  unfold richBound; positivity

/-- Main fixed-threshold bound. No large-order assumption, and no dependence
on `k`, the host, or its maximum degree in `richBound`. -/
theorem richBound_le_prob (r b : ℕ) {β K : ℝ} {k : ℕ} (hβ : 0 ≤ β) (hk : 1 ≤ k) (hZ : 0 < Z G)
    (hcap : Z G ≤ K * (Fintype.card V : ℝ)^2)
    (hdense : β * (Fintype.card V : ℝ)^2 ≤ ((globalRichPairs G k).card : ℝ)) :
    richBound r b β K ≤ prob G (fun a : Sample r b V => Rich G a k) := by
  have hK : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  have hcap' := hcap.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (sq_nonneg _))
  have hc : (max 1 K)⁻¹ ≤ (Fintype.card V : ℝ)^2 / Z G := by
    apply (le_div_iff₀ hZ).mpr
    calc
      _ ≤ (max 1 K)⁻¹ * (max 1 K * (Fintype.card V : ℝ)^2) := mul_le_mul_of_nonneg_left hcap' (inv_nonneg.mpr hK.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
  apply le_trans _ (rich_prob_lower_ratio G r b hβ hk hZ hdense)
  unfold richBound
  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (inv_nonneg.mpr hK.le) _) (pow_nonneg hβ _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hK.le) hc r) (pow_nonneg hβ _)) b

/-- The same bound if the given density counts only *off-diagonal* rich pairs. -/
theorem richBound_le_prob_of_offDiag (r b : ℕ) {β K : ℝ} {k : ℕ} (hβ : 0 ≤ β) (hk : 1 ≤ k)
    (hZ : 0 < Z G) (hcap : Z G ≤ K * (Fintype.card V : ℝ)^2)
    (hdense : β * (Fintype.card V : ℝ)^2 ≤ ((ThickUI.richPairs G univ k).card : ℝ)) :
    richBound r b β K ≤ prob G (fun a : Sample r b V => Rich G a k) := by
  apply richBound_le_prob G r b hβ hk hZ hcap (hdense.trans _)
  exact_mod_cast card_le_card (show ThickUI.richPairs G univ k ⊆ globalRichPairs G k from
    fun _ hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2⟩)

/-- Quantifier order for an application selecting a constant before seeing the graph. -/
theorem exists_rich_probability_bound (r b : ℕ) (β K : ℝ) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (k : ℕ), 1 ≤ k → 0 < Z G → Z G ≤ K * (Fintype.card V : ℝ)^2 →
        β * (Fintype.card V : ℝ)^2 ≤ ((globalRichPairs G k).card : ℝ) →
        c ≤ prob G (fun a : Sample r b V => Rich G a k) := by
  refine ⟨richBound r b β K, richBound_pos r b hβ, ?_⟩
  intro V _ _ G _ k hk hZ hcap hdense
  exact richBound_le_prob G r b hβ.le hk hZ hcap hdense

end NonFano.StarTest
