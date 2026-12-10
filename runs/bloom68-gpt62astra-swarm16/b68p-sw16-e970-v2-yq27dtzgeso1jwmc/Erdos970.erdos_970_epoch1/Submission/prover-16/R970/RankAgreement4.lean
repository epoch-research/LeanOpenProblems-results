import Submission.R970.GridGram4
import Submission.R970.Description4

/-!
# One rank that predicts many true digits

At the chosen grid, a large double mean forces the true digit to be in the
large-mean list on many rows. Every such row belongs to at least one rank's
agreement set. The Gram bound controls the number of ranks, not the size of
the digit alphabet, which may vary with the row.
-/

namespace Erdos970.Grid4

open Finset
open scoped BigOperators

variable {R V : Type*} [Fintype R] [Fintype V] {T : R → Type*}
    [∀ r, Fintype (T r)] [∀ r, Inhabited (T r)]

/-- The `j`-th listed trial at row `r`, padded by `default`. The predictor uses
only the trial kernels and the threshold, not the true digit of any row. -/
noncomputable def rankPrediction (K : (r : R) → T r → V → ℂ) (τ : ℝ) (j : ℕ) (r : R) : T r :=
  descriptionRankAt (largeMeanTrials (K r) τ) j

variable [Nonempty R] [Nonempty V]

/-- With row means bounded by one, a signal of size `2 * τ` puts at least a
`τ` fraction of the rows above the (inclusive) threshold `τ`. -/
private theorem many_large_row_means (F : R → V → ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hF : ∀ r x, ‖F r x‖ ≤ 1) (hsig : 2 * τ ≤ ‖𝔼 x, 𝔼 r, F r x‖) :
    τ * Fintype.card R ≤ ((univ.filter fun r ↦ τ ≤ ‖𝔼 x, F r x‖).card : ℝ) := by
  let M (r : R) := ‖𝔼 x, F r x‖
  let p (r : R) := τ ≤ M r
  have hm : 2 * τ ≤ 𝔼 r, M r := by
    rw [expect_comm] at hsig
    exact hsig.trans (RCLike.norm_expect_le (K := ℂ))
  have hrow (r : R) : M r ≤ τ + (if p r then 1 else 0) := by
    split_ifs with hr
    · have h1 : M r ≤ 1 := (RCLike.norm_expect_le (K := ℂ)).trans
        (expect_le univ_nonempty fun x _ ↦ hF r x)
      exact h1.trans (le_add_of_nonneg_left hτ)
    · rw [add_zero]; exact le_of_not_ge hr
  have h : 2 * τ ≤ τ + ((univ.filter p).card : ℝ) / Fintype.card R := calc
    _ ≤ 𝔼 r, M r := hm
    _ ≤ 𝔼 r, (τ + if p r then 1 else 0) := expect_le_expect fun r _ ↦ hrow r
    _ = _ := by rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card, sum_boole]
  exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card R)).mp (by linarith)

open scoped Classical in
/-- On a grid with small off-diagonal trial Grams and the indicated true signal,
one rank predicts the true digit on at least `δ ^ 3 / 1000` of all rows. -/
theorem exists_agreeing_rank (K : (r : R) → T r → V → ℂ) (t : (r : R) → T r)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : ∀ r u x, ‖K r u x‖ ≤ 1)
    (hpair : ∀ r u w, u ≠ w → ‖𝔼 x, K r u x * star (K r w x)‖ ≤ δ ^ 2 / 10000)
    (hsig : δ / 4 ≤ ‖𝔼 x, 𝔼 r, K r (t r) x‖) :
    ∃ j : Fin ⌊1 / ((δ / 8) ^ 2 - δ ^ 2 / 10000)⌋₊,
      (δ ^ 3 / 1000) * Fintype.card R ≤
        ((univ.filter fun r ↦ rankPrediction K (δ / 8) j.val r = t r).card : ℝ) := by
  let gap := (δ / 8) ^ 2 - δ ^ 2 / 10000
  let B := ⌊1 / gap⌋₊
  let S := univ.filter fun r ↦ δ / 8 ≤ ‖𝔼 x, K r (t r) x‖
  let hit (j : Fin B) := univ.filter fun r ↦ rankPrediction K (δ / 8) j.val r = t r
  have hdense : δ / 8 * Fintype.card R ≤ (S.card : ℝ) :=
    many_large_row_means (fun r x ↦ K r (t r) x) (by positivity) (fun r ↦ hK r (t r))
      (by linarith only [hsig])
  have hgap : 0 < gap := by dsimp [gap]; nlinarith only [sq_pos_of_pos hδ]
  have hcap (r : R) : (largeMeanTrials (K r) (δ / 8)).card ≤ B :=
    largeMeanTrials_card_le_floor (K r) (by positivity) (by positivity) (hK r) (hpair r) hgap
  have hcov : S ⊆ univ.biUnion hit := by
    intro r hr
    obtain ⟨j, hj⟩ := exists_descriptionRankAt_eq (hcap r) (mem_largeMeanTrials.mpr (mem_filter.mp hr).2)
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hBpos : 1 ≤ B := by
    apply Nat.le_floor
    apply (le_div_iff₀ hgap).mpr
    dsimp [gap]
    nlinarith only [mul_self_le_mul_self hδ.le hδ₁, sq_nonneg δ]
  obtain ⟨j, _, hmax⟩ := univ.exists_max_image (fun j : Fin B ↦ (hit j).card)
    ⟨⟨0, hBpos⟩, mem_univ _⟩
  have hc : S.card ≤ B * (hit j).card := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_le_card hcov).trans (card_biUnion_le_card_mul univ hit _ hmax)
  have ha : δ / 8 * Fintype.card R ≤ (B : ℝ) * (hit j).card := hdense.trans (by exact_mod_cast hc)
  have hB : (B : ℝ) * gap ≤ 1 := (le_div_iff₀ hgap).mp (Nat.floor_le (by positivity))
  have hfac : δ ^ 3 / 1000 ≤ (δ / 8) * gap := by
    dsimp [gap]; nlinarith only [pow_nonneg hδ.le 3]
  refine ⟨j, ?_⟩
  calc
    _ ≤ ((δ / 8) * gap) * Fintype.card R := mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)
    _ = (δ / 8 * Fintype.card R) * gap := by ring
    _ ≤ ((B : ℝ) * (hit j).card) * gap := mul_le_mul_of_nonneg_right ha hgap.le
    _ = ((B : ℝ) * gap) * (hit j).card := by ring
    _ ≤ 1 * (hit j).card := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
    _ = _ := one_mul _

end Erdos970.Grid4
