import Mathlib
import Submission.E101.Extract.CuspSmallLedger

/-!
# Finite cusp exclusion at small arity

Entry point: `E101.CuspSmall.Board.card_le_of_density`. For any positive
real lower density `δ ≤ #rows/N²`, a board in a linearly ordered field with
`N²*u*v < 1` has at most `rowBound δ` rows. There is no tree, balance,
separation, or information hypothesis in this theorem. Explicitly, with
`a = δ/8`, the log bound is `2048/a⁴ * (1 + 2 log(1/a)) * log(1/δ)`.

The result is for the small-arity regime (sections 1–4 of the ordered-cuts
notes); it does not use or assert a planar cutting/arity reduction.
-/
namespace E101.CuspSmall

noncomputable section
open Finset Real E101.CuspInfo

/-- Explicit log bound as a function of a positive lower density, not of `N`. -/
def logBound (δ : ℝ) : ℝ := 4*pathRate (δ/8)*log (1/δ)

lemma logBound_eq (δ : ℝ) : logBound δ =
    2048/(δ/8)^4 * (1+2*log (8/δ)) * log (1/δ) := by
  unfold logBound pathRate logFactor
  rw [one_div_div]; ring

/-- A uniform natural-number cutoff for the number of actual vertices. -/
def rowBound (δ : ℝ) : ℕ := ⌊exp (logBound δ)⌋₊

variable {ρ K : Type*} {N : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma rows_nonempty {s : Finset ρ} (hp : 0 < density s N) : s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp [density] at hp
  · exact hn

/-- Quantitative (7) for actual geometric rows. No lower bound on either
branch probability is supplied by the caller. -/
theorem Board.log_card_le_of_density (D : Board ρ K N) (small : (N:K)^2*D.u*D.v < 1)
    {δ : ℝ} (hp : 0 < δ) (dense : δ ≤ density D.rows N) : log D.rows.card ≤ logBound δ := by
  have hn := rows_nonempty (hp.trans_le dense)
  obtain ⟨r,_⟩ := hn
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (D.H.name false r).isLt)
  have hcap : (D.rows.card:ℝ) ≤ (N:ℝ)^2 := by
    let C : Frame N := fun _ => univ
    have h : C.Covers D.rows D.roles := fun _ _ _ _ => mem_univ _
    simpa [C] using h.capacity .fst D.injH
  have hd := (le_div_iff₀ (sq_pos_of_pos hN)).mp dense
  have hd1 : δ ≤ 1 := by
    apply le_of_mul_le_mul_right (a := (N:ℝ)^2) _ (sq_pos_of_pos hN)
    simpa only [one_mul] using hd.trans hcap
  have ha : 0 < δ/8 := by positivity
  have h1 : δ/8 ≤ 1 := by linarith
  have harea : δ/8*(N:ℝ)^2 ≤ D.rows.card/2 := by linarith only [hd, Nat.cast_nonneg (α := ℝ) D.rows.card]
  obtain ⟨t,cert⟩ := D.tree small
  have inj (j : Sender) : Set.InjOn (joint (D.roles j false) (D.roles j true)) D.rows := by
    cases j with
    | fst => exact D.injH
    | snd => exact D.injV
  have hh := cert.path_bound (rows_nonempty (hp.trans_le dense)) inj (fun i => D.cross i i) ha h1 harea
  exact hh.trans (mul_le_mul_of_nonneg_left
    (log_le_log (one_div_pos.mpr (hp.trans_le dense)) (one_div_le_one_div_of_le hp dense))
    (mul_nonneg (by norm_num) (pathRate_nonneg ha h1)))

/-- **Small-arity finite cusp exclusion.** Uniform in the board, widths,
arity, and even coordinate field: only the positive lower density enters
the upper bound on the number of rows. -/
theorem Board.card_le_of_density (D : Board ρ K N) (small : (N:K)^2*D.u*D.v < 1)
    {δ : ℝ} (hp : 0 < δ) (dense : δ ≤ density D.rows N) : D.rows.card ≤ rowBound δ := by
  apply Nat.le_floor
  simpa only [exp_log (Nat.cast_pos.mpr (rows_nonempty (hp.trans_le dense)).card_pos)] using
    exp_le_exp_of_le (D.log_card_le_of_density small hp dense)

theorem Board.density_lt_of_large (D : Board ρ K N) (small : (N:K)^2*D.u*D.v < 1)
    {δ : ℝ} (hp : 0 < δ) (large : rowBound δ < D.rows.card) : density D.rows N < δ := by
  by_contra! h; exact large.not_ge (D.card_le_of_density small hp h)

end
end E101.CuspSmall
