import Submission.HamGeneric104

/-! # A polynomial wall of prescribed capacity in the real plane -/

namespace Erdos104.Ham.Geometry

open Erdos104.Ham.Partition Polynomial Finset
open scoped Classical

/-- The inner variable is coordinate `0`; the outer variable is coordinate `1`. -/
theorem eval_equivMvPolynomial_val₂ (p : BP) (a : Fin 2 → ℝ) :
    MvPolynomial.eval a (Bivariate.equivMvPolynomial ℝ p) = val₂ p (finTwoArrowEquiv ℝ a) := by
  have he : (MvPolynomial.eval a).comp (Bivariate.equivMvPolynomial ℝ).toRingHom =
      eval₂RingHom (evalRingHom (a 0)) (a 1) := by ext <;> simp
  exact DFunLike.congr_fun he p

/-- A preconnected set avoiding the product lies in a single strict sign region.
The region itself need not be connected. The empty set is allowed. -/
theorem subset_region_of_preconnected {t : ℕ} (P : Fin t → BP) {Y : Set Point}
    (hY : IsPreconnected Y) (h₀ : ∀ z ∈ Y, val₂ (compound P) z ≠ 0) :
    ∃ b, Y ⊆ region P b := by
  classical
  have hn (z : Point) (hz : z ∈ Y) : ∀ j, val₂ (P j) z ≠ 0 := by
    simpa [val₂, compound, eval₂_finsetProd, Finset.prod_ne_zero_iff] using h₀ z hz
  let b (j : Fin t) := decide (∃ z ∈ Y, 0 < val₂ (P j) z)
  refine ⟨b, fun z hz j => ?_⟩
  by_cases h : ∃ y ∈ Y, 0 < val₂ (P j) y
  · rw [show b j = true from decide_eq_true h]
    change 0 < val₂ (P j) z
    by_contra! hz'
    obtain ⟨y, hy, hy'⟩ := h
    obtain ⟨w, hw, he⟩ := hY.intermediate_value hz hy (continuous_val₂ _).continuousOn ⟨hz', hy'.le⟩
    exact hn w hw j he
  · have hle : val₂ (P j) z ≤ 0 := le_of_not_gt fun hpos => h ⟨z, hz, hpos⟩
    rw [show b j = false from decide_eq_false h]
    exact lt_of_le_of_ne hle (hn z hz j)

/-- Unconditional wall, with the stronger squared-degree bound `144 * (|S|/(k+1))`.
The positive denominator allows `k = 0`; then the wall contains all the data. -/
theorem polynomial_partition_wall (S : Finset (Fin 2 → ℝ)) (k : ℕ) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ p.totalDegree ^ 2 ≤ 144 * (S.card / (k+1)) ∧
      ∀ X : Set (Fin 2 → ℝ), IsPreconnected X → (∀ x ∈ X, MvPolynomial.eval x p ≠ 0) →
        (S.filter fun a => a ∈ X).card ≤ k := by
  let e := finTwoArrowEquiv ℝ
  let A := S.map e.toEmbedding
  obtain ⟨t, P, hP⟩ := polynomial_partition A k
  let p := Bivariate.equivMvPolynomial ℝ (compound P)
  refine ⟨p, ?_, ?_, fun X hX hne => ?_⟩
  · exact fun h => hP.nonzero ((Bivariate.equivMvPolynomial ℝ).injective (h.trans (map_zero _).symm))
  · have hd := hP.degree.mv_totalDegree
    rw [show A.card = S.card from card_map _] at hd
    apply (Nat.pow_le_pow_left hd 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  · have hc : Continuous e := (continuous_apply 0).prodMk (continuous_apply 1)
    have hy : ∀ z ∈ e '' X, val₂ (compound P) z ≠ 0 := by
      rintro _ ⟨a, ha, rfl⟩
      exact (eval_equivMvPolynomial_val₂ _ a) ▸ hne a ha
    obtain ⟨b, hb⟩ := subset_region_of_preconnected P (hX.image e hc.continuousOn) hy
    refine (card_le_card_of_injOn e ?_ e.injective.injOn).trans (hP.small b)
    intro a ha
    obtain ⟨haS, haX⟩ := mem_filter.mp ha
    exact mem_cell.mpr ⟨mem_map.mpr ⟨a, haS, rfl⟩, hb ⟨a, haX, rfl⟩⟩

/-- Positive-capacity interface with the conventional constant `256`.
There is no lower bound on the sample size. -/
theorem polynomial_partition_capacity (S : Finset (Fin 2 → ℝ)) (k : ℕ) (hk : 0 < k) :
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ p.totalDegree ^ 2 ≤ 256 * (S.card / k) ∧
      ∀ X : Set (Fin 2 → ℝ), IsPreconnected X → (∀ x ∈ X, MvPolynomial.eval x p ≠ 0) →
        (S.filter fun a => a ∈ X).card ≤ k := by
  obtain ⟨p, hp, hd, hpart⟩ := polynomial_partition_wall S k
  exact ⟨p, hp, hd.trans (Nat.mul_le_mul (by decide) (Nat.div_le_div_left (by omega) hk)), hpart⟩

end Erdos104.Ham.Geometry
