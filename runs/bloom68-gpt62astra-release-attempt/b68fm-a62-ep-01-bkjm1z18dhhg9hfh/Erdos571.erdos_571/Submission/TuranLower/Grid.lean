import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A fixed polynomial relation on all *distinct* tuples from a projection
bounds its size uniformly under nonexceptional specializations. -/

namespace TuranLower
open MvPolynomial Finset Fintype

/-- The ordered-pair version of the diagonal factor. Its precise degree is
unimportant; it is nonzero and vanishes at every tuple with a repetition. -/
noncomputable def diagonals (R : Type*) [CommRing R] (t : ℕ) : MvPolynomial (Fin t) R :=
  ∏ i, ∏ j ∈ univ.erase i, (X i - X j)

theorem diagonals_ne_zero (R : Type*) [CommRing R] [IsDomain R] (t : ℕ) :
    diagonals R t ≠ 0 := by
  classical
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h ↦ ne_of_mem_erase hj (MvPolynomial.X_injective h).symm)

theorem diagonals_zero {R K : Type*} [CommRing R] [Field K] {t : ℕ} (φ : R →+* K)
    {z : Fin t → K} (hz : ¬ Function.Injective z) : eval₂ φ z (diagonals R t) = 0 := by
  classical
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hz
  simp only [diagonals, eval₂_prod, eval₂_sub, eval₂_X]
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩)
    (sub_eq_zero.mpr heq))

/-- A nonzero polynomial vanishing on the whole grid has degree at least the
side length. This (total-degree) version follows from Schwartz–Zippel. -/
theorem grid_card_le {K : Type*} [Field K] {t : ℕ} {P : MvPolynomial (Fin t) K}
    (hP : P ≠ 0) (S : Finset K) (h : ∀ z : Fin t → K, (∀ i, z i ∈ S) → eval z P = 0) :
    S.card ≤ P.totalDegree := by
  classical
  obtain hS | hS := Nat.eq_zero_or_pos S.card
  · simp [hS]
  have hsz := schwartz_zippel_totalDegree hP S
  rw [filter_eq_self.mpr (fun z hz ↦ h z (mem_piFinset.mp hz))] at hsz
  simp only [card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow] at hsz
  have hp : 0 < (S.card : ℚ≥0) := by exact_mod_cast hS
  rw [div_self (pow_pos hp t).ne'] at hsz
  have hle := (le_div_iff₀ hp).mp hsz
  simpa using hle

/-- A nonzero relation over a coefficient ring yields a *single* exception
`g` and a bound on the side length. Both are chosen before the field, the
specialization, and the grid. -/
theorem uniform_grid_bound {R : Type*} [CommRing R] [IsDomain R] {t : ℕ}
    {P : MvPolynomial (Fin t) R} (hP : P ≠ 0) :
    ∃ (g : R) (B : ℕ), g ≠ 0 ∧ ∀ {K : Type} [Field K] (φ : R →+* K), φ g ≠ 0 →
      ∀ S : Finset K, (∀ z : Fin t → K, (∀ i, z i ∈ S) → Function.Injective z →
        eval₂ φ z P = 0) → S.card ≤ B := by
  classical
  let W := P * diagonals R t
  have hW : W ≠ 0 := mul_ne_zero hP (diagonals_ne_zero R t)
  obtain ⟨m, hm⟩ := support_nonempty.mpr hW
  refine ⟨coeff m W, W.totalDegree, mem_support_iff.mp hm, ?_⟩
  intro K _ φ hφ S hz
  have hn : MvPolynomial.map φ W ≠ 0 := by
    intro hc
    exact hφ (by simpa only [coeff_map, coeff_zero] using congrArg (coeff m) hc)
  apply (grid_card_le hn S ?_).trans
  · exact Finset.sup_mono (support_map_subset φ W)
  · intro z hzS
    rw [eval_map]
    by_cases hi : Function.Injective z
    · simp [W, hz z hzS hi]
    · simp [W, diagonals_zero φ hi]

end TuranLower
