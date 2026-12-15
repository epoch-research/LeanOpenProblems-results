import FormalConjecturesUtil

/-!
# Dependent Random Choice, Defect Moments, and Degree Trimming

This module formalizes Choongbum Lee's defect-based Dependent Random Choice lemma
(*Ramsey numbers of degenerate graphs*, Combinatorica 37 (2017), Lemma 2.1 / Lemma 4.1,
`arXiv:1505.04773`), together with bipartite edge-density calculus, rectangle-to-square
subpair density monotonicity, and deterministic Markov / degree trimming on finite sets.

All counting and expectation arguments are carried out purely via finite sums over `ℝ`
(`Finset.sum`), without `MeasureTheory`.

## Main Definitions and Results

1. **Bipartite Edge Count & Density (`bipEdges`, `bipDensityFinset`, `leftDeg`, `rightDeg`)**:
   - Double-counting identities `sum_leftDeg_eq_bipEdges` and `sum_rightDeg_eq_bipEdges`.
   - Complementary color identity `bipDensityFinset_add_compl` and pigeonhole bound
     `half_le_bipDensityFinset_or_compl`.
2. **Lee's Defect Dependent Random Choice (`drc_defect_simple`, `drc_bad_tuples_le`)**:
   - Common neighborhood operators `commonRightNeighbors` and `commonLeftNeighbors`.
   - Lee's `θ`-defect `tupleDefect` and `s`-th moment `tupleDefectPow`.
   - Expectation bounds `drc_avg_card_ge`, `drc_avg_card_pow_ge`, `drc_avg_defect_le`, and
     simultaneous existential guarantee `drc_defect_simple` for all moments `0 ≤ s ≤ t` and
     bad-tuple counts.
3. **Rectangle-to-Square Density Monotonicity (`exists_square_subpair_ge_density`)**:
   - Extraction of `m × m` (and `m₁ × m₂`) subpairs without decreasing `bipDensityFinset`,
     together with exact `powersetCard` edge-sum identity `sum_powersetCard_bipEdges`.
4. **Deterministic Markov / Degree Trimming (`trim_low_moment`, `trim_high_degree`)**:
   - Maximizer-erasure Markov bound `trim_low_moment` and simultaneous two-function trimming
     `trim_low_moment_two`.
   - High-degree and low-degree vertex trimming with explicit `bipDensityFinset` preservation.
-/

namespace Erdos181

open SimpleGraph
open scoped BigOperators

/- Section 1: Bipartite Edge Count & Density on Finsets -/

/-- Number of edges between `U` and `W` under the relation `adj`. -/
def bipEdges {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) : ℕ :=
  ((U ×ˢ W).filter (fun e ↦ adj e.1 e.2)).card

/-- Edge density between `U` and `W` under `adj`, valued in `ℝ`. -/
noncomputable def bipDensityFinset {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) : ℝ :=
  (bipEdges adj U W : ℝ) / ((U.card : ℝ) * (W.card : ℝ))

/-- Degree in `W` of a left vertex `u : γ₁` under `adj`. -/
def leftDeg {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (u : γ₁) : ℕ :=
  (W.filter (fun w ↦ adj u w)).card

/-- Degree in `U` of a right vertex `w : γ₂` under `adj`. -/
def rightDeg {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (w : γ₂) : ℕ :=
  (U.filter (fun u ↦ adj u w)).card

theorem leftDeg_le_card {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (u : γ₁) :
    leftDeg adj W u ≤ W.card :=
  Finset.card_filter_le W _

theorem rightDeg_le_card {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (w : γ₂) :
    rightDeg adj U w ≤ U.card :=
  Finset.card_filter_le U _

theorem bipEdges_le_mul_card {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) :
    bipEdges adj U W ≤ U.card * W.card := by
  unfold bipEdges
  exact (Finset.card_filter_le (U ×ˢ W) _).trans (le_of_eq (Finset.card_product U W))

theorem bipDensityFinset_nonneg {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) :
    0 ≤ bipDensityFinset adj U W := by
  unfold bipDensityFinset
  positivity

theorem bipDensityFinset_le_one {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) :
    bipDensityFinset adj U W ≤ 1 := by
  unfold bipDensityFinset
  by_cases hden : (U.card : ℝ) * (W.card : ℝ) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < (U.card : ℝ) * (W.card : ℝ) :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Ne.symm hden)
    rw [div_le_one hpos]
    exact_mod_cast bipEdges_le_mul_card adj U W

theorem bipEdges_eq_bipDensityFinset_mul {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) (hW : W.Nonempty) :
    (bipEdges adj U W : ℝ) = bipDensityFinset adj U W * ((U.card : ℝ) * (W.card : ℝ)) := by
  unfold bipDensityFinset
  have hU0 : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
  have hW0 : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.card_pos.ne'
  exact (div_mul_cancel₀ _ (mul_ne_zero hU0 hW0)).symm

/-- Double-counting identity summing degrees from the left part `U` into `W`. -/
theorem sum_leftDeg_eq_bipEdges {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) :
    ∑ u ∈ U, leftDeg adj W u = bipEdges adj U W := by
  unfold leftDeg bipEdges
  simp only [Finset.card_filter]
  rw [← Finset.sum_product']

/-- Double-counting identity summing degrees from the right part `W` into `U`. -/
theorem sum_rightDeg_eq_bipEdges {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) :
    ∑ w ∈ W, rightDeg adj U w = bipEdges adj U W := by
  unfold rightDeg bipEdges
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, ← Finset.sum_product']

/-- Swapping `U` and `W` with the transposed relation preserves `bipEdges`. -/
theorem bipEdges_swap {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) :
    bipEdges (fun w u ↦ adj u w) W U = bipEdges adj U W := by
  rw [← sum_leftDeg_eq_bipEdges, ← sum_rightDeg_eq_bipEdges]
  rfl

/-- Swapping `U` and `W` with the transposed relation preserves `bipDensityFinset`. -/
theorem bipDensityFinset_swap {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) :
    bipDensityFinset (fun w u ↦ adj u w) W U = bipDensityFinset adj U W := by
  unfold bipDensityFinset
  rw [bipEdges_swap, mul_comm]

theorem bipEdges_symm {γ : Type*} (C : SimpleGraph γ) [DecidableRel C.Adj]
    (U W : Finset γ) :
    bipEdges C.Adj W U = bipEdges C.Adj U W := by
  rw [← bipEdges_swap C.Adj U W]
  unfold bipEdges
  congr 1
  refine Finset.filter_congr ?_
  intro e _
  exact C.adj_comm e.1 e.2

theorem bipDensityFinset_symm {γ : Type*} (C : SimpleGraph γ) [DecidableRel C.Adj]
    (U W : Finset γ) :
    bipDensityFinset C.Adj W U = bipDensityFinset C.Adj U W := by
  unfold bipDensityFinset
  rw [bipEdges_symm, mul_comm]

/-- Between disjoint vertex sets `U` and `W`, every pair `(u, w) ∈ U ×ˢ W` has `u ≠ w`, so
edges of `C` and `Cᶜ` partition `U ×ˢ W`. -/
theorem bipEdges_add_compl {γ : Type*} (C : SimpleGraph γ)
    [DecidableRel C.Adj] [DecidableRel Cᶜ.Adj]
    {U W : Finset γ} (hdisj : Disjoint U W) :
    bipEdges C.Adj U W + bipEdges Cᶜ.Adj U W = U.card * W.card := by
  unfold bipEdges
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hsum :
      ∑ e ∈ U ×ˢ W, ((if C.Adj e.1 e.2 then 1 else 0) + (if Cᶜ.Adj e.1 e.2 then 1 else 0)) =
        ∑ _e ∈ U ×ˢ W, 1 := by
    refine Finset.sum_congr rfl ?_
    intro e he
    rcases Finset.mem_product.mp he with ⟨he1, he2⟩
    have hne : e.1 ≠ e.2 := by
      intro hEq
      exact Finset.disjoint_left.mp hdisj he1 (hEq ▸ he2)
    by_cases hadj : C.Adj e.1 e.2
    · have hnot : ¬ Cᶜ.Adj e.1 e.2 := by
        rw [SimpleGraph.compl_adj]
        intro hc
        exact hc.2 hadj
      simp [hadj, hnot]
    · have hc : Cᶜ.Adj e.1 e.2 := (SimpleGraph.compl_adj C e.1 e.2).mpr ⟨hne, hadj⟩
      simp [hadj, hc]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product]

/-- Complementary color density identity: for disjoint nonempty `U, W`, the edge densities
of `C` and `Cᶜ` between `U` and `W` sum to `1`. -/
theorem bipDensityFinset_add_compl {γ : Type*} (C : SimpleGraph γ)
    [DecidableRel C.Adj] [DecidableRel Cᶜ.Adj]
    {U W : Finset γ} (hU : U.Nonempty) (hW : W.Nonempty) (hdisj : Disjoint U W) :
    bipDensityFinset C.Adj U W + bipDensityFinset Cᶜ.Adj U W = 1 := by
  unfold bipDensityFinset
  rw [← add_div]
  have hU0 : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.card_pos.ne'
  have hW0 : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.card_pos.ne'
  have hnum : (bipEdges C.Adj U W : ℝ) + (bipEdges Cᶜ.Adj U W : ℝ) =
      (U.card : ℝ) * (W.card : ℝ) := by
    exact_mod_cast bipEdges_add_compl C hdisj
  rw [hnum]
  exact div_self (mul_ne_zero hU0 hW0)

/-- By pigeonhole, for disjoint nonempty `U, W`, either `C` or `Cᶜ` has bipartite edge density
at least `1 / 2` between `U` and `W`. -/
theorem half_le_bipDensityFinset_or_compl {γ : Type*} (C : SimpleGraph γ)
    [DecidableRel C.Adj] [DecidableRel Cᶜ.Adj]
    {U W : Finset γ} (hU : U.Nonempty) (hW : W.Nonempty) (hdisj : Disjoint U W) :
    1 / 2 ≤ bipDensityFinset C.Adj U W ∨ 1 / 2 ≤ bipDensityFinset Cᶜ.Adj U W := by
  have hsum := bipDensityFinset_add_compl C hU hW hdisj
  by_contra h
  have h1 : bipDensityFinset C.Adj U W < 1 / 2 := not_le.mp fun hle ↦ h (Or.inl hle)
  have h2 : bipDensityFinset Cᶜ.Adj U W < 1 / 2 := not_le.mp fun hle ↦ h (Or.inr hle)
  linarith

/- Section 2: Lee's Defect Dependent Random Choice (`1505.04773` Lemma 2.1 & Lemma 4.1) -/

/-- Finite power-mean / Jensen inequality over a nonempty `Finset` for `x ↦ x ^ n` on `[0, ∞)`. -/
theorem pow_sum_div_card_le_sum_pow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) :
    ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ n ≤ (∑ i ∈ s, f i ^ n) / (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hw_nonneg : ∀ _i ∈ s, 0 ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hpm := Real.pow_arith_mean_le_arith_mean_pow s (fun _ ↦ (s.card : ℝ)⁻¹) f hw_nonneg hw_sum hf n
  have hlhs : (∑ i ∈ s, (s.card : ℝ)⁻¹ * f i) = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  have hrhs : (∑ i ∈ s, (s.card : ℝ)⁻¹ * f i ^ n) = (∑ i ∈ s, f i ^ n) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hpm

/-- Common right neighbors in `W` of a `d`-tuple `Q : Fin d → γ₁`. -/
def commonRightNeighbors {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (Q : Fin d → γ₁) : Finset γ₂ :=
  W.filter (fun w ↦ ∀ i : Fin d, adj (Q i) w)

/-- Common left neighbors in `U` of a `t`-tuple `T : Fin t → γ₂`. -/
def commonLeftNeighbors {γ₁ γ₂ : Type*} {t : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (T : Fin t → γ₂) : Finset γ₁ :=
  U.filter (fun u ↦ ∀ j : Fin t, adj u (T j))

/-- Lee's `θ`-defect `ω_θ(Q; W)` (`1505.04773` Definition 2.1 / 3.1): `0` when
`|N_W(Q)| ≥ θ`, and `θ / |N_W(Q)|` otherwise. -/
noncomputable def tupleDefect {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (θ : ℝ) (Q : Fin d → γ₁) : ℝ :=
  if θ ≤ ((commonRightNeighbors adj W Q).card : ℝ) then 0
  else θ / ((commonRightNeighbors adj W Q).card : ℝ)

/-- Lee's `s`-th moment `ω_θ(Q; W)^s` (`1505.04773` Definition 3.2), including the `s = 0`
bad-tuple indicator convention (`0` when `|N_W(Q)| ≥ θ` and `1` when `|N_W(Q)| < θ`). -/
noncomputable def tupleDefectPow {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (s : ℕ) (θ : ℝ) (Q : Fin d → γ₁) : ℝ :=
  if θ ≤ ((commonRightNeighbors adj W Q).card : ℝ) then 0
  else (θ / ((commonRightNeighbors adj W Q).card : ℝ)) ^ s

theorem tupleDefect_nonneg {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (θ : ℝ) (Q : Fin d → γ₁) :
    0 ≤ tupleDefect adj W θ Q := by
  unfold tupleDefect
  split_ifs with h
  · exact le_refl 0
  · have hlt : ((commonRightNeighbors adj W Q).card : ℝ) < θ := not_le.mp h
    have hθ : 0 ≤ θ := (Nat.cast_nonneg _).trans hlt.le
    exact div_nonneg hθ (Nat.cast_nonneg _)

theorem tupleDefectPow_nonneg {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (s : ℕ) (θ : ℝ) (Q : Fin d → γ₁) :
    0 ≤ tupleDefectPow adj W s θ Q := by
  unfold tupleDefectPow
  split_ifs with h
  · exact le_refl 0
  · have hlt : ((commonRightNeighbors adj W Q).card : ℝ) < θ := not_le.mp h
    have hθ : 0 ≤ θ := (Nat.cast_nonneg _).trans hlt.le
    exact pow_nonneg (div_nonneg hθ (Nat.cast_nonneg _)) s

/-- At `s = 0`, `tupleDefectPow` is the `{0, 1}` indicator of `|N_W(Q)| < θ`. -/
theorem tupleDefectPow_zero {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (θ : ℝ) (Q : Fin d → γ₁) :
    tupleDefectPow adj W 0 θ Q =
      if ((commonRightNeighbors adj W Q).card : ℝ) < θ then 1 else 0 := by
  unfold tupleDefectPow
  by_cases h : θ ≤ ((commonRightNeighbors adj W Q).card : ℝ)
  · have hnot : ¬ ((commonRightNeighbors adj W Q).card : ℝ) < θ := not_lt.mpr h
    simp [h, hnot]
  · have hlt : ((commonRightNeighbors adj W Q).card : ℝ) < θ := not_le.mp h
    simp [h, hlt]

/-- For `1 ≤ s`, `tupleDefectPow adj W s θ Q = (tupleDefect adj W θ Q) ^ s`. -/
theorem tupleDefectPow_eq_pow {γ₁ γ₂ : Type*} {d s : ℕ} (hs : 1 ≤ s)
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (θ : ℝ) (Q : Fin d → γ₁) :
    tupleDefectPow adj W s θ Q = (tupleDefect adj W θ Q) ^ s := by
  unfold tupleDefectPow tupleDefect
  split_ifs with h
  · exact (zero_pow (by omega)).symm
  · rfl

/-- Summing `tupleDefectPow` at `s = 0` over any finset `S` of `d`-tuples counts `θ`-bad tuples. -/
theorem sum_tupleDefectPow_zero_eq_card_bad {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (θ : ℝ) (S : Finset (Fin d → γ₁)) :
    ∑ Q ∈ S, tupleDefectPow adj W 0 θ Q =
      ((S.filter (fun Q ↦ ((commonRightNeighbors adj W Q).card : ℝ) < θ)).card : ℝ) := by
  classical
  simp_rw [tupleDefectPow_zero]
  rw [Finset.sum_boole]

/-- `tupleDefectPow` is monotone nondecreasing in the threshold `θ`. -/
theorem tupleDefectPow_mono_theta {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (s : ℕ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (Q : Fin d → γ₁) :
    tupleDefectPow adj W s θ₁ Q ≤ tupleDefectPow adj W s θ₂ Q := by
  unfold tupleDefectPow
  set c : ℝ := ((commonRightNeighbors adj W Q).card : ℝ)
  have hc_nonneg : 0 ≤ c := Nat.cast_nonneg _
  split_ifs with h1 h2
  · exact le_refl 0
  · have hlt2 : c < θ₂ := not_le.mp h2
    exact pow_nonneg (div_nonneg (hc_nonneg.trans hlt2.le) hc_nonneg) s
  · exfalso
    linarith
  · have hlt1 : c < θ₁ := not_le.mp h1
    have hθ1_nonneg : 0 ≤ θ₁ := hc_nonneg.trans hlt1.le
    exact pow_le_pow_left₀ (div_nonneg hθ1_nonneg hc_nonneg)
      (div_le_div_of_nonneg_right hθ hc_nonneg) s

/-- When `Q` has at least one common neighbor in `W`, `tupleDefectPow` is monotone nondecreasing
in the moment exponent `s`. -/
theorem tupleDefectPow_mono_exp {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (θ : ℝ) {Q : Fin d → γ₁}
    (hQ : 1 ≤ (commonRightNeighbors adj W Q).card) :
    tupleDefectPow adj W s₁ θ Q ≤ tupleDefectPow adj W s₂ θ Q := by
  unfold tupleDefectPow
  split_ifs with h
  · exact le_refl 0
  · have hlt : ((commonRightNeighbors adj W Q).card : ℝ) < θ := not_le.mp h
    have hc1 : (1 : ℝ) ≤ ((commonRightNeighbors adj W Q).card : ℝ) := by exact_mod_cast hQ
    have hc_pos : (0 : ℝ) < ((commonRightNeighbors adj W Q).card : ℝ) := by linarith
    have hge1 : 1 ≤ θ / ((commonRightNeighbors adj W Q).card : ℝ) :=
      (one_le_div hc_pos).mpr hlt.le
    exact pow_le_pow_right₀ hge1 hs

/-- Duality between `u ∈ commonLeftNeighbors adj U T` and `T ∈ (W.filter (adj u))^t`. -/
private theorem card_tuples_mem_commonLeftNeighbors {γ₁ γ₂ : Type*} [DecidableEq γ₁] {t : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} (W : Finset γ₂) {u : γ₁} (hu : u ∈ U) :
    ((Fintype.piFinset (fun _ : Fin t ↦ W)).filter
      (fun T ↦ u ∈ commonLeftNeighbors adj U T)).card = (leftDeg adj W u) ^ t := by
  have hEq :
      (Fintype.piFinset (fun _ : Fin t ↦ W)).filter
        (fun T ↦ u ∈ commonLeftNeighbors adj U T) =
      Fintype.piFinset (fun _ : Fin t ↦ W.filter (fun w ↦ adj u w)) := by
    ext T
    simp only [Finset.mem_filter, Fintype.mem_piFinset, commonLeftNeighbors, hu, true_and]
    exact ⟨fun ⟨hW, hadj⟩ j ↦ ⟨hW j, hadj j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  rw [hEq, Fintype.card_piFinset_const, leftDeg]

/-- Duality between `Q ∈ (commonLeftNeighbors adj U T)^d` and `T ∈ (commonRightNeighbors adj W Q)^t`. -/
private theorem card_tuples_sub_commonLeftNeighbors {γ₁ γ₂ : Type*} [DecidableEq γ₁] {t d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} (W : Finset γ₂) {Q : Fin d → γ₁}
    (hQ : Q ∈ Fintype.piFinset (fun _ : Fin d ↦ U)) :
    ((Fintype.piFinset (fun _ : Fin t ↦ W)).filter
      (fun T ↦ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T))).card =
      (commonRightNeighbors adj W Q).card ^ t := by
  have hQU : ∀ i : Fin d, Q i ∈ U := Fintype.mem_piFinset.mp hQ
  have hEq :
      (Fintype.piFinset (fun _ : Fin t ↦ W)).filter
        (fun T ↦ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T)) =
      Fintype.piFinset (fun _ : Fin t ↦ commonRightNeighbors adj W Q) := by
    ext T
    simp only [Finset.mem_filter, Fintype.mem_piFinset, commonLeftNeighbors, commonRightNeighbors]
    constructor
    · rintro ⟨hTW, hQA⟩ j
      exact ⟨hTW j, fun i ↦ (hQA i).2 j⟩
    · intro h
      refine ⟨fun j ↦ (h j).1, fun i ↦ ⟨hQU i, fun j ↦ (h j).2 i⟩⟩
  rw [hEq, Fintype.card_piFinset_const]

/-- Expected size of `commonLeftNeighbors adj U T` for uniform `T ∈ W^t`:
`𝔼_T[|A(T)|] ≥ α^t |U|`. -/
theorem drc_avg_card_ge {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) (hW : W.Nonempty)
    (t : ℕ) {α : ℝ} (hα_nonneg : 0 ≤ α) (hdens : α ≤ bipDensityFinset adj U W) :
    α ^ t * (U.card : ℝ) ≤
      (∑ T ∈ Fintype.piFinset (fun _ : Fin t ↦ W),
        ((commonLeftNeighbors adj U T).card : ℝ)) / ((W.card : ℝ) ^ t) := by
  classical
  set Ω := Fintype.piFinset (fun _ : Fin t ↦ W)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hsum_card :
      (∑ T ∈ Ω, ((commonLeftNeighbors adj U T).card : ℝ)) =
        ∑ u ∈ U, ((leftDeg adj W u : ℝ) ^ t) := by
    have h1 :
        ∀ T ∈ Ω, ((commonLeftNeighbors adj U T).card : ℝ) =
          ∑ u ∈ U, (if u ∈ commonLeftNeighbors adj U T then (1 : ℝ) else 0) := by
      intro T _
      rw [Finset.sum_boole]
      congr 2
      ext u
      simp only [Finset.mem_filter, commonLeftNeighbors]
      exact ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro u hu
    rw [Finset.sum_boole]
    exact_mod_cast card_tuples_mem_commonLeftNeighbors adj W hu
  rw [hsum_card]
  have hf_rew :
      (∑ u ∈ U, ((leftDeg adj W u : ℝ) ^ t)) / ((W.card : ℝ) ^ t) =
        ∑ u ∈ U, ((leftDeg adj W u : ℝ) / (W.card : ℝ)) ^ t := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [div_pow]
  rw [hf_rew]
  have hf_nonneg : ∀ u ∈ U, 0 ≤ (leftDeg adj W u : ℝ) / (W.card : ℝ) :=
    fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hW_pos.le
  have hjensen := pow_sum_div_card_le_sum_pow hU
    (fun u ↦ (leftDeg adj W u : ℝ) / (W.card : ℝ)) hf_nonneg t
  have hmean :
      (∑ u ∈ U, (leftDeg adj W u : ℝ) / (W.card : ℝ)) / (U.card : ℝ) =
        bipDensityFinset adj U W := by
    rw [← Finset.sum_div, div_div, mul_comm (W.card : ℝ) (U.card : ℝ)]
    unfold bipDensityFinset
    congr 1
    exact_mod_cast sum_leftDeg_eq_bipEdges adj U W
  rw [hmean] at hjensen
  have hpow_mono : α ^ t ≤ (bipDensityFinset adj U W) ^ t :=
    pow_le_pow_left₀ hα_nonneg hdens t
  have hstep : α ^ t ≤ (∑ u ∈ U, ((leftDeg adj W u : ℝ) / (W.card : ℝ)) ^ t) / (U.card : ℝ) :=
    hpow_mono.trans hjensen
  exact (le_div_iff₀ hU_pos).mp hstep

/-- Expected `d`-th power of `|commonLeftNeighbors adj U T|` (`1505.04773` Lemma 4.1(1)):
`𝔼_T[|A(T)|^d] ≥ (α^t |U|)^d`. -/
theorem drc_avg_card_pow_ge {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) (hW : W.Nonempty)
    (t d : ℕ) {α : ℝ} (hα_nonneg : 0 ≤ α) (hdens : α ≤ bipDensityFinset adj U W) :
    (α ^ t * (U.card : ℝ)) ^ d ≤
      (∑ T ∈ Fintype.piFinset (fun _ : Fin t ↦ W),
        ((commonLeftNeighbors adj U T).card : ℝ) ^ d) / ((W.card : ℝ) ^ t) := by
  set Ω := Fintype.piFinset (fun _ : Fin t ↦ W)
  have hΩ_card : (Ω.card : ℝ) = (W.card : ℝ) ^ t := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
  have hΩ_ne : Ω.Nonempty := by
    rcases hW with ⟨w₀, hw₀⟩
    exact ⟨fun _ ↦ w₀, Fintype.mem_piFinset.mpr fun _ ↦ hw₀⟩
  have hjensen := pow_sum_div_card_le_sum_pow hΩ_ne
    (fun T ↦ ((commonLeftNeighbors adj U T).card : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) d
  rw [hΩ_card] at hjensen
  have havg1 := drc_avg_card_ge adj hU hW t hα_nonneg hdens
  have hbase_nonneg : 0 ≤ α ^ t * (U.card : ℝ) :=
    mul_nonneg (pow_nonneg hα_nonneg t) (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ hbase_nonneg havg1 d).trans hjensen

/-- Expected sum of `s`-th moment defects over `A(T)^d` (`1505.04773` Lemma 4.1(2)):
for `s ≤ t`, `1 ≤ t`, and `θ ≤ η * α^d * |W|`,
`𝔼_T[∑_{Q ∈ A(T)^d} ω_θ(Q; W)^s] ≤ |U|^d * η^t * α^(d * t)`. -/
theorem drc_avg_defect_le {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) {W : Finset γ₂} (hW : W.Nonempty)
    {t d s : ℕ} (ht : 1 ≤ t) (hst : s ≤ t)
    {η α θ : ℝ} (hη : 0 ≤ η) (hα : 0 ≤ α) (hθ : θ ≤ η * α ^ d * (W.card : ℝ)) :
    (∑ T ∈ Fintype.piFinset (fun _ : Fin t ↦ W),
      ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
        tupleDefectPow adj W s θ Q) / ((W.card : ℝ) ^ t) ≤
      (U.card : ℝ) ^ d * η ^ t * α ^ (d * t) := by
  classical
  set Ω := Fintype.piFinset (fun _ : Fin t ↦ W)
  set QU := Fintype.piFinset (fun _ : Fin d ↦ U)
  set θ₀ : ℝ := η * α ^ d * (W.card : ℝ)
  have hθ₀_nonneg : 0 ≤ θ₀ := by positivity
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hWt_pos : (0 : ℝ) < (W.card : ℝ) ^ t := pow_pos hW_pos t
  -- Monotonicity in θ reduces to θ₀ = η * α^d * |W|
  have hmono_θ :
      (∑ T ∈ Ω, ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
        tupleDefectPow adj W s θ Q) ≤
      ∑ T ∈ Ω, ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
        tupleDefectPow adj W s θ₀ Q :=
    Finset.sum_le_sum fun T _ ↦
      Finset.sum_le_sum fun Q _ ↦ tupleDefectPow_mono_theta adj W s hθ Q
  -- Swap sums over T ∈ Ω and Q ∈ U^d
  have hswap :
      (∑ T ∈ Ω, ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
        tupleDefectPow adj W s θ₀ Q) =
      ∑ Q ∈ QU, tupleDefectPow adj W s θ₀ Q * ((commonRightNeighbors adj W Q).card : ℝ) ^ t := by
    have hsub :
        ∀ T ∈ Ω,
          ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
            tupleDefectPow adj W s θ₀ Q =
          ∑ Q ∈ QU,
            if Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T)
            then tupleDefectPow adj W s θ₀ Q else 0 := by
      intro T _
      rw [← Finset.sum_filter]
      congr 1
      ext Q
      simp only [Finset.mem_filter, Fintype.mem_piFinset, commonLeftNeighbors, QU]
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro Q hQ
    have hfactor :
        (∑ T ∈ Ω,
          if Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T)
          then tupleDefectPow adj W s θ₀ Q else 0) =
        tupleDefectPow adj W s θ₀ Q *
          ∑ T ∈ Ω,
            if Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T)
            then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro T _
      split_ifs <;> ring
    rw [hfactor, Finset.sum_boole]
    congr 1
    exact_mod_cast card_tuples_sub_commonLeftNeighbors adj W hQ
  -- Bound each summand Q ∈ U^d by θ₀^t
  have hterm :
      ∀ Q ∈ QU,
        tupleDefectPow adj W s θ₀ Q * ((commonRightNeighbors adj W Q).card : ℝ) ^ t ≤ θ₀ ^ t := by
    intro Q _
    unfold tupleDefectPow
    set cNat := (commonRightNeighbors adj W Q).card
    set c : ℝ := (cNat : ℝ)
    split_ifs with hge
    · rw [zero_mul]
      exact pow_nonneg hθ₀_nonneg t
    · by_cases hc0 : cNat = 0
      · have hcz : c = 0 := by simp [c, hc0]
        rw [hcz, zero_pow (by omega), mul_zero]
        exact pow_nonneg hθ₀_nonneg t
      · have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have hc_lt : c < θ₀ := not_le.mp hge
        have ht_split : t = s + (t - s) := (Nat.add_sub_of_le hst).symm
        calc
          (θ₀ / c) ^ s * c ^ t
              = (θ₀ / c) ^ s * (c ^ s * c ^ (t - s)) := by rw [← pow_add, ← ht_split]
          _ = ((θ₀ / c) * c) ^ s * c ^ (t - s) := by rw [← mul_assoc, ← mul_pow]
          _ = θ₀ ^ s * c ^ (t - s) := by rw [div_mul_cancel₀ _ hc_ne]
          _ ≤ θ₀ ^ s * θ₀ ^ (t - s) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hc_pos.le hc_lt.le (t - s))
                  (pow_nonneg hθ₀_nonneg s)
          _ = θ₀ ^ t := by rw [← pow_add, ← ht_split]
  have hsum_le :
      (∑ Q ∈ QU, tupleDefectPow adj W s θ₀ Q * ((commonRightNeighbors adj W Q).card : ℝ) ^ t) ≤
        (U.card : ℝ) ^ d * θ₀ ^ t := by
    calc
      (∑ Q ∈ QU, tupleDefectPow adj W s θ₀ Q * ((commonRightNeighbors adj W Q).card : ℝ) ^ t)
          ≤ ∑ _Q ∈ QU, θ₀ ^ t := Finset.sum_le_sum hterm
      _ = (QU.card : ℝ) * θ₀ ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (U.card : ℝ) ^ d * θ₀ ^ t := by rw [Fintype.card_piFinset_const, Nat.cast_pow]
  rw [div_le_iff₀ hWt_pos]
  calc
    (∑ T ∈ Ω, ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
        tupleDefectPow adj W s θ Q)
        ≤ (U.card : ℝ) ^ d * θ₀ ^ t := (hmono_θ.trans (le_of_eq hswap)).trans hsum_le
    _ = ((U.card : ℝ) ^ d * η ^ t * α ^ (d * t)) * (W.card : ℝ) ^ t := by
          dsimp only [θ₀]
          rw [mul_pow, mul_pow, ← pow_mul]
          ring

/-- **Lee's Defect Dependent Random Choice (`1505.04773` Lemma 2.1)**.
Given nonempty `U : Finset γ₁`, `W : Finset γ₂` with `α ≤ bipDensityFinset adj U W` (`0 < α`),
parameters `1 ≤ t`, `1 ≤ d`, `0 < ε < 1`, `0 ≤ η`, there exists `A ⊆ U` (obtained as
`commonLeftNeighbors adj U T` for some `T ∈ W^t`) such that:
1. `ε * (α ^ t * U.card) ^ d ≤ A.card ^ d`,
2. `A.Nonempty`,
3. All vertices of `A` share at least one common neighbor `w₀ ∈ W` (so every `Q ∈ A^d` has
   `1 ≤ (commonRightNeighbors adj W Q).card`),
4. For every `s ≤ t` and every `θ ≤ η * α ^ d * W.card`,
   `∑ Q ∈ A^d, tupleDefectPow adj W s θ Q ≤ (η ^ t / (1 - ε)) * A.card ^ d`, and
5. In particular (`s = 0`), for every `θ ≤ η * α ^ d * W.card`, the number of `d`-tuples
   `Q ∈ A^d` with `(commonRightNeighbors adj W Q).card < θ` is at most
   `(η ^ t / (1 - ε)) * A.card ^ d`. -/
theorem drc_defect_simple {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) (hW : W.Nonempty)
    {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    {ε η α : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) (hη : 0 ≤ η) (hα : 0 < α)
    (hdens : α ≤ bipDensityFinset adj U W) :
    ∃ A ⊆ U,
      ε * (α ^ t * (U.card : ℝ)) ^ d ≤ (A.card : ℝ) ^ d ∧
      A.Nonempty ∧
      (∃ w₀ ∈ W, ∀ a ∈ A, adj a w₀) ∧
      (∀ s ≤ t, ∀ θ : ℝ, θ ≤ η * α ^ d * (W.card : ℝ) →
        ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ A), tupleDefectPow adj W s θ Q ≤
          (η ^ t / (1 - ε)) * ((A.card : ℝ) ^ d)) ∧
      (∀ θ : ℝ, θ ≤ η * α ^ d * (W.card : ℝ) →
        (((Fintype.piFinset (fun _ : Fin d ↦ A)).filter
          (fun Q ↦ ((commonRightNeighbors adj W Q).card : ℝ) < θ)).card : ℝ) ≤
          (η ^ t / (1 - ε)) * ((A.card : ℝ) ^ d)) := by
  classical
  set Ω := Fintype.piFinset (fun _ : Fin t ↦ W)
  have hΩ_ne : Ω.Nonempty := by
    rcases hW with ⟨w₀, hw₀⟩
    exact ⟨fun _ ↦ w₀, Fintype.mem_piFinset.mpr fun _ ↦ hw₀⟩
  have hΩ_card : (Ω.card : ℝ) = (W.card : ℝ) ^ t := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
  have hWt_pos : (0 : ℝ) < (W.card : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hW.card_pos) t
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  set θ₀ : ℝ := η * α ^ d * (W.card : ℝ)
  -- Helper deriving A.Nonempty and common neighbor w₀ ∈ W for A = commonLeftNeighbors adj U T
  have hA_basic :
      ∀ T ∈ Ω,
        ε * (α ^ t * (U.card : ℝ)) ^ d ≤ ((commonLeftNeighbors adj U T).card : ℝ) ^ d →
        (commonLeftNeighbors adj U T) ⊆ U ∧
          (commonLeftNeighbors adj U T).Nonempty ∧
          (∃ w₀ ∈ W, ∀ a ∈ commonLeftNeighbors adj U T, adj a w₀) ∧
          (∀ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
            1 ≤ (commonRightNeighbors adj W Q).card) := by
    intro T hT hcard_ge
    have hsub : commonLeftNeighbors adj U T ⊆ U := Finset.filter_subset _ U
    have hpos_rhs : 0 < ((commonLeftNeighbors adj U T).card : ℝ) ^ d :=
      lt_of_lt_of_le (by positivity) hcard_ge
    have hne : (commonLeftNeighbors adj U T).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_pow (by omega)] at hpos_rhs
      exact lt_irrefl 0 hpos_rhs
    let j₀ : Fin t := ⟨0, by omega⟩
    have hw₀_mem : T j₀ ∈ W := Fintype.mem_piFinset.mp hT j₀
    have hw₀_adj : ∀ a ∈ commonLeftNeighbors adj U T, adj a (T j₀) :=
      fun a ha ↦ (Finset.mem_filter.mp ha).2 j₀
    have hQ_pos :
        ∀ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
          1 ≤ (commonRightNeighbors adj W Q).card := by
      intro Q hQ
      have hT0_in : T j₀ ∈ commonRightNeighbors adj W Q :=
        Finset.mem_filter.mpr ⟨hw₀_mem, fun i ↦ hw₀_adj (Q i) (Fintype.mem_piFinset.mp hQ i)⟩
      exact Finset.card_pos.mpr ⟨T j₀, hT0_in⟩
    exact ⟨hsub, hne, ⟨T j₀, hw₀_mem, hw₀_adj⟩, hQ_pos⟩
  by_cases hη0 : η = 0
  · -- Degenerate case η = 0: θ₀ = 0, so every defect for θ ≤ 0 vanishes identically
    have havg1 := drc_avg_card_pow_ge adj hU hW t d hα.le hdens
    have hsum_ge :
        ∑ _T ∈ Ω, (α ^ t * (U.card : ℝ)) ^ d ≤
          ∑ T ∈ Ω, ((commonLeftNeighbors adj U T).card : ℝ) ^ d := by
      rw [Finset.sum_const, nsmul_eq_mul, hΩ_card, mul_comm]
      exact (le_div_iff₀ hWt_pos).mp havg1
    rcases Finset.exists_le_of_sum_le hΩ_ne hsum_ge with ⟨T, hT, hT_ge⟩
    have hε_ge : ε * (α ^ t * (U.card : ℝ)) ^ d ≤ ((commonLeftNeighbors adj U T).card : ℝ) ^ d := by
      have hbase_nonneg : 0 ≤ (α ^ t * (U.card : ℝ)) ^ d := by positivity
      calc
        ε * (α ^ t * (U.card : ℝ)) ^ d
            ≤ 1 * (α ^ t * (U.card : ℝ)) ^ d :=
              mul_le_mul_of_nonneg_right hε_lt.le hbase_nonneg
        _ = (α ^ t * (U.card : ℝ)) ^ d := one_mul _
        _ ≤ ((commonLeftNeighbors adj U T).card : ℝ) ^ d := hT_ge
    rcases hA_basic T hT hε_ge with ⟨hsub, hne, hw₀, _⟩
    refine ⟨commonLeftNeighbors adj U T, hsub, hε_ge, hne, hw₀, ?_, ?_⟩
    · intro s _ θ hθ
      have hθ_le0 : θ ≤ 0 := by simpa [θ₀, hη0] using hθ
      have hzero :
          ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
            tupleDefectPow adj W s θ Q = 0 := by
        refine Finset.sum_eq_zero ?_
        intro Q _
        unfold tupleDefectPow
        have hle : θ ≤ ((commonRightNeighbors adj W Q).card : ℝ) :=
          hθ_le0.trans (Nat.cast_nonneg _)
        simp [hle]
      rw [hzero, hη0, zero_pow (by omega), zero_div, zero_mul]
    · intro θ hθ
      have hθ_le0 : θ ≤ 0 := by simpa [θ₀, hη0] using hθ
      have hempty :
          (Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T)).filter
            (fun Q ↦ ((commonRightNeighbors adj W Q).card : ℝ) < θ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro Q _ hlt
        have hnn : (0 : ℝ) ≤ ((commonRightNeighbors adj W Q).card : ℝ) := Nat.cast_nonneg _
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero, hη0, zero_pow (by omega), zero_div, zero_mul]
  · -- Main case η > 0: Lee's linear combination at moment exponent s = t
    have hη_pos : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
    have hηt_pos : 0 < η ^ t := pow_pos hη_pos t
    have havg_card := drc_avg_card_pow_ge adj hU hW t d hα.le hdens
    have havg_def := drc_avg_defect_le adj U hW ht (le_refl t) hη hα.le (le_refl θ₀)
    let Z : (Fin t → γ₂) → ℝ := fun T ↦
      ((commonLeftNeighbors adj U T).card : ℝ) ^ d -
        ((1 - ε) / η ^ t) *
          ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
            tupleDefectPow adj W t θ₀ Q
    have hZ_avg : ε * (α ^ t * (U.card : ℝ)) ^ d ≤ (∑ T ∈ Ω, Z T) / ((W.card : ℝ) ^ t) := by
      have hsplit :
          (∑ T ∈ Ω, Z T) / ((W.card : ℝ) ^ t) =
            (∑ T ∈ Ω, ((commonLeftNeighbors adj U T).card : ℝ) ^ d) / ((W.card : ℝ) ^ t) -
              ((1 - ε) / η ^ t) *
                ((∑ T ∈ Ω,
                  ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
                    tupleDefectPow adj W t θ₀ Q) / ((W.card : ℝ) ^ t)) := by
        dsimp only [Z]
        rw [Finset.sum_sub_distrib, sub_div, ← Finset.mul_sum, mul_div_assoc]
      rw [hsplit]
      have hcoeff_pos : 0 ≤ (1 - ε) / η ^ t := div_nonneg h1mε_pos.le hηt_pos.le
      have hmul_def :
          ((1 - ε) / η ^ t) *
              ((∑ T ∈ Ω,
                ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
                  tupleDefectPow adj W t θ₀ Q) / ((W.card : ℝ) ^ t)) ≤
            (1 - ε) * (α ^ t * (U.card : ℝ)) ^ d := by
        calc
          ((1 - ε) / η ^ t) *
              ((∑ T ∈ Ω,
                ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ commonLeftNeighbors adj U T),
                  tupleDefectPow adj W t θ₀ Q) / ((W.card : ℝ) ^ t))
              ≤ ((1 - ε) / η ^ t) * ((U.card : ℝ) ^ d * η ^ t * α ^ (d * t)) :=
                mul_le_mul_of_nonneg_left havg_def hcoeff_pos
          _ = (1 - ε) * ((η ^ t / η ^ t) * ((α ^ t) ^ d * (U.card : ℝ) ^ d)) := by
                rw [← pow_mul, mul_comm t d]
                ring
          _ = (1 - ε) * (α ^ t * (U.card : ℝ)) ^ d := by
                rw [div_self hηt_pos.ne', one_mul, mul_pow]
      linarith
    have hsum_Z :
        ∑ _T ∈ Ω, ε * (α ^ t * (U.card : ℝ)) ^ d ≤ ∑ T ∈ Ω, Z T := by
      rw [Finset.sum_const, nsmul_eq_mul, hΩ_card, mul_comm]
      exact (le_div_iff₀ hWt_pos).mp hZ_avg
    rcases Finset.exists_le_of_sum_le hΩ_ne hsum_Z with ⟨T, hT, hZT⟩
    set A := commonLeftNeighbors adj U T
    have hdef_nonneg :
        0 ≤ ((1 - ε) / η ^ t) *
          ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ A), tupleDefectPow adj W t θ₀ Q :=
      mul_nonneg (div_nonneg h1mε_pos.le hηt_pos.le)
        (Finset.sum_nonneg fun Q _ ↦ tupleDefectPow_nonneg adj W t θ₀ Q)
    have hcard_ge : ε * (α ^ t * (U.card : ℝ)) ^ d ≤ (A.card : ℝ) ^ d := by
      dsimp only [Z, A] at hZT
      linarith
    have hZ_nonneg : 0 ≤ Z T := le_trans (by positivity) hZT
    have hdef_top :
        ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ A), tupleDefectPow adj W t θ₀ Q ≤
          (η ^ t / (1 - ε)) * ((A.card : ℝ) ^ d) := by
      have h1 :
          ((1 - ε) / η ^ t) *
            ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ A), tupleDefectPow adj W t θ₀ Q ≤
            (A.card : ℝ) ^ d := by
        dsimp only [Z, A] at hZ_nonneg
        linarith
      calc
        ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ A), tupleDefectPow adj W t θ₀ Q
            = (η ^ t / (1 - ε)) *
                (((1 - ε) / η ^ t) *
                  ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ A), tupleDefectPow adj W t θ₀ Q) := by
                rw [← mul_assoc, div_mul_div_cancel₀ h1mε_pos.ne', div_self hηt_pos.ne', one_mul]
        _ ≤ (η ^ t / (1 - ε)) * ((A.card : ℝ) ^ d) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hηt_pos.le h1mε_pos.le)
    rcases hA_basic T hT hcard_ge with ⟨hsub, hne, hw₀, hQ_pos⟩
    have hmoment_all :
        ∀ s ≤ t, ∀ θ : ℝ, θ ≤ θ₀ →
          ∑ Q ∈ Fintype.piFinset (fun _ : Fin d ↦ A), tupleDefectPow adj W s θ Q ≤
            (η ^ t / (1 - ε)) * ((A.card : ℝ) ^ d) := by
      intro s hst θ hθ
      refine (Finset.sum_le_sum ?_).trans hdef_top
      intro Q hQ
      exact (tupleDefectPow_mono_theta adj W s hθ Q).trans
        (tupleDefectPow_mono_exp adj W hst θ₀ (hQ_pos Q hQ))
    refine ⟨A, hsub, hcard_ge, hne, hw₀, hmoment_all, ?_⟩
    intro θ hθ
    rw [← sum_tupleDefectPow_zero_eq_card_bad]
    exact hmoment_all 0 (Nat.zero_le t) θ hθ

/-- Bad-tuple counting specialization of `drc_defect_simple` with factorized threshold `η * μ₀`
for all `μ₀ ≤ α ^ d * W.card`. -/
theorem drc_bad_tuples_le {γ₁ γ₂ : Type*} (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) (hW : W.Nonempty)
    {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    {ε η α : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) (hη : 0 ≤ η) (hα : 0 < α)
    (hdens : α ≤ bipDensityFinset adj U W) :
    ∃ A ⊆ U,
      ε * (α ^ t * (U.card : ℝ)) ^ d ≤ (A.card : ℝ) ^ d ∧
      A.Nonempty ∧
      (∀ μ₀ : ℝ, μ₀ ≤ α ^ d * (W.card : ℝ) →
        (((Fintype.piFinset (fun _ : Fin d ↦ A)).filter
          (fun Q ↦ ((commonRightNeighbors adj W Q).card : ℝ) < η * μ₀)).card : ℝ) ≤
          (η ^ t / (1 - ε)) * ((A.card : ℝ) ^ d)) := by
  rcases drc_defect_simple adj hU hW ht hd hε_pos hε_lt hη hα hdens with
    ⟨A, hsub, hcard, hne, _hw₀, _hmom, hbad⟩
  refine ⟨A, hsub, hcard, hne, ?_⟩
  intro μ₀ hμ₀
  have hθ : η * μ₀ ≤ η * α ^ d * (W.card : ℝ) := by
    calc
      η * μ₀ ≤ η * (α ^ d * (W.card : ℝ)) := mul_le_mul_of_nonneg_left hμ₀ hη
      _ = η * α ^ d * (W.card : ℝ) := by ring
  exact hbad (η * μ₀) hθ

/-- Markov tail bound from an `s`-th moment defect sum (`1505.04773` Proposition 3.4):
if every `Q ∈ S` has at least one common neighbor in `W` and `0 < m ≤ θ`, then each `Q ∈ S`
with `|N_W(Q)| < m` contributes strictly more than `(θ / m) ^ s` (for `1 ≤ s`) or at least
`(θ / m) ^ s` (for all `s : ℕ`) to `∑ Q ∈ S, tupleDefectPow adj W s θ Q`. -/
theorem card_bad_tuples_le_of_defect_sum {γ₁ γ₂ : Type*} {d : ℕ}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (W : Finset γ₂) (S : Finset (Fin d → γ₁))
    (hpos : ∀ Q ∈ S, 1 ≤ (commonRightNeighbors adj W Q).card)
    (s : ℕ) {m θ : ℝ} (hm_pos : 0 < m) (hmθ : m ≤ θ) :
    ((S.filter (fun Q ↦ ((commonRightNeighbors adj W Q).card : ℝ) < m)).card : ℝ) *
        (θ / m) ^ s ≤
      ∑ Q ∈ S, tupleDefectPow adj W s θ Q := by
  classical
  set B := S.filter (fun Q ↦ ((commonRightNeighbors adj W Q).card : ℝ) < m)
  have hB_sub : B ⊆ S := Finset.filter_subset _ S
  have hterm : ∀ Q ∈ B, (θ / m) ^ s ≤ tupleDefectPow adj W s θ Q := by
    intro Q hQB
    rcases Finset.mem_filter.mp hQB with ⟨hQS, hlt_m⟩
    have hc_pos : (0 : ℝ) < ((commonRightNeighbors adj W Q).card : ℝ) :=
      Nat.cast_pos.mpr (hpos Q hQS)
    have hlt_θ : ((commonRightNeighbors adj W Q).card : ℝ) < θ := hlt_m.trans_le hmθ
    have hnot_le : ¬ θ ≤ ((commonRightNeighbors adj W Q).card : ℝ) := not_le.mpr hlt_θ
    unfold tupleDefectPow
    rw [if_neg hnot_le]
    have hθ_pos : 0 < θ := hm_pos.trans_le hmθ
    have hdiv : θ / m ≤ θ / ((commonRightNeighbors adj W Q).card : ℝ) :=
      div_le_div_of_nonneg_left hθ_pos.le hc_pos hlt_m.le
    exact pow_le_pow_left₀ (div_nonneg hθ_pos.le hm_pos.le) hdiv s
  calc
    (B.card : ℝ) * (θ / m) ^ s
        = ∑ _Q ∈ B, (θ / m) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ Q ∈ B, tupleDefectPow adj W s θ Q := Finset.sum_le_sum hterm
    _ ≤ ∑ Q ∈ S, tupleDefectPow adj W s θ Q :=
          Finset.sum_le_sum_of_subset_of_nonneg hB_sub
            (fun Q _ _ ↦ tupleDefectPow_nonneg adj W s θ Q)

/- Section 3: Rectangle-to-Square Density Monotonicity -/

/-- Exact double-counting identity for summing `f u` over all `m`-element subsets of `U`:
`U.card * ∑ U' ∈ U.powersetCard m, ∑ u ∈ U', f u = m * U.card.choose m * ∑ u ∈ U, f u`. -/
private theorem mul_sum_powersetCard_eq {γ : Type*} [DecidableEq γ]
    (U : Finset γ) (f : γ → ℕ) {m : ℕ} (hm : 1 ≤ m) (hU : m ≤ U.card) :
    U.card * ∑ U' ∈ U.powersetCard m, ∑ u ∈ U', f u =
      m * U.card.choose m * ∑ u ∈ U, f u := by
  have hcount :
      ∀ u ∈ U, ((U.powersetCard m).filter (fun U' ↦ u ∈ U')).card =
        (U.card - 1).choose (m - 1) := by
    intro u hu
    have hbij :
        ((U.erase u).powersetCard (m - 1)).card =
          ((U.powersetCard m).filter (fun U' ↦ u ∈ U')).card := by
      refine Finset.card_bij (fun S _ ↦ insert u S) ?_ ?_ ?_
      · intro S hS
        rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
        have hu_notin : u ∉ S := fun huS ↦ (Finset.mem_erase.mp (hSsub huS)).1 rfl
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self u S⟩
        · exact Finset.insert_subset hu (hSsub.trans (Finset.erase_subset u U))
        · rw [Finset.card_insert_of_notMem hu_notin, hScard]
          omega
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hu₁ : u ∉ S₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₁).1 h)).1 rfl
        have hu₂ : u ∉ S₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS₂).1 h)).1 rfl
        have herase : (insert u S₁).erase u = (insert u S₂).erase u := congrArg (fun T ↦ T.erase u) hEq
        rwa [Finset.erase_insert hu₁, Finset.erase_insert hu₂] at herase
      · intro U' hU'
        rcases Finset.mem_filter.mp hU' with ⟨hU'_pow, huU'⟩
        rcases Finset.mem_powersetCard.mp hU'_pow with ⟨hU'sub, hU'card⟩
        refine ⟨U'.erase u, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase huU'⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hx_ne, hxU'⟩
          exact Finset.mem_erase.mpr ⟨hx_ne, hU'sub hxU'⟩
        · rw [Finset.card_erase_of_mem huU', hU'card]
    rw [← hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hu]
  have hswap :
      ∑ U' ∈ U.powersetCard m, ∑ u ∈ U', f u =
        (U.card - 1).choose (m - 1) * ∑ u ∈ U, f u := by
    have h1 :
        ∀ U' ∈ U.powersetCard m,
          ∑ u ∈ U', f u = ∑ u ∈ U, if u ∈ U' then f u else 0 := by
      intro U' hU'
      rw [← Finset.sum_filter]
      congr 1
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun hu ↦ ⟨(Finset.mem_powersetCard.mp hU').1 hu, hu⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro u hu
    have hfactor :
        (∑ U' ∈ U.powersetCard m, if u ∈ U' then f u else 0) =
          ((U.powersetCard m).filter (fun U' ↦ u ∈ U')).card * f u := by
      rw [Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro U' _
      split_ifs <;> simp
    rw [hfactor, hcount u hu, Nat.mul_comm]
  rw [hswap, ← Nat.mul_assoc]
  congr 1
  have hU_pos : 1 ≤ U.card := hm.trans hU
  have hchoose := Nat.add_one_mul_choose_eq (U.card - 1) (m - 1)
  have hU_eq : U.card - 1 + 1 = U.card := by omega
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hU_eq, hm_eq, Nat.mul_comm (U.card.choose m) m] at hchoose
  exact hchoose

/-- Exact double-counting identity for `bipEdges` summed over `U' ∈ U.powersetCard m₁` and
`W' ∈ W.powersetCard m₂`. -/
theorem sum_powersetCard_bipEdges {γ₁ γ₂ : Type*} [DecidableEq γ₁] [DecidableEq γ₂]
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hU : m₁ ≤ U.card) (hW : m₂ ≤ W.card) :
    (U.card * W.card) *
        ∑ U' ∈ U.powersetCard m₁, ∑ W' ∈ W.powersetCard m₂, bipEdges adj U' W' =
      (m₁ * m₂) * (U.card.choose m₁ * W.card.choose m₂) * bipEdges adj U W := by
  have hinner :
      ∀ U' ∈ U.powersetCard m₁,
        W.card * ∑ W' ∈ W.powersetCard m₂, bipEdges adj U' W' =
          m₂ * W.card.choose m₂ * bipEdges adj U' W := by
    intro U' _
    have hstep := mul_sum_powersetCard_eq W (fun w ↦ rightDeg adj U' w) hm₂ hW
    simp_rw [sum_rightDeg_eq_bipEdges] at hstep
    exact hstep
  have houter := mul_sum_powersetCard_eq U (fun u ↦ leftDeg adj W u) hm₁ hU
  simp_rw [sum_leftDeg_eq_bipEdges] at houter
  calc
    (U.card * W.card) *
        ∑ U' ∈ U.powersetCard m₁, ∑ W' ∈ W.powersetCard m₂, bipEdges adj U' W'
        = U.card * ∑ U' ∈ U.powersetCard m₁,
            (W.card * ∑ W' ∈ W.powersetCard m₂, bipEdges adj U' W') := by
          rw [Nat.mul_assoc, Finset.mul_sum]
    _ = U.card * ∑ U' ∈ U.powersetCard m₁,
            (m₂ * W.card.choose m₂ * bipEdges adj U' W) := by
          rw [Finset.sum_congr rfl hinner]
    _ = (m₂ * W.card.choose m₂) *
          (U.card * ∑ U' ∈ U.powersetCard m₁, bipEdges adj U' W) := by
          rw [← Finset.mul_sum, ← Nat.mul_assoc, Nat.mul_comm U.card (m₂ * W.card.choose m₂),
            Nat.mul_assoc]
    _ = (m₂ * W.card.choose m₂) * (m₁ * U.card.choose m₁ * bipEdges adj U W) := by
          rw [houter]
    _ = (m₁ * m₂) * (U.card.choose m₁ * W.card.choose m₂) * bipEdges adj U W := by
          ring

/-- Shrinking `U` to an `m₁`-element subset (`1 ≤ m₁ ≤ U.card`) without decreasing
`bipDensityFinset`. -/
theorem exists_left_subset_ge_density {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) {m₁ : ℕ}
    (hm₁ : 1 ≤ m₁) (hU : m₁ ≤ U.card) :
    ∃ U' ⊆ U, U'.card = m₁ ∧ bipDensityFinset adj U W ≤ bipDensityFinset adj U' W := by
  classical
  have hpow_ne : (U.powersetCard m₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hU
  by_cases hW0 : W.card = 0
  · rcases hpow_ne with ⟨U', hU'⟩
    rcases Finset.mem_powersetCard.mp hU' with ⟨hsub, hcard⟩
    refine ⟨U', hsub, hcard, ?_⟩
    unfold bipDensityFinset
    simp [hW0]
  · have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (hm₁.trans hU)
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
    have hident := mul_sum_powersetCard_eq U (fun u ↦ leftDeg adj W u) hm₁ hU
    simp_rw [sum_leftDeg_eq_bipEdges] at hident
    have hsum_ge :
        ∑ _U' ∈ U.powersetCard m₁, (m₁ * bipEdges adj U W) ≤
          ∑ U' ∈ U.powersetCard m₁, (U.card * bipEdges adj U' W) := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, ← Finset.mul_sum, hident]
      exact le_of_eq (by ring)
    rcases Finset.exists_le_of_sum_le hpow_ne hsum_ge with ⟨U', hU'_mem, hU'_ineq⟩
    rcases Finset.mem_powersetCard.mp hU'_mem with ⟨hsub, hcard⟩
    refine ⟨U', hsub, hcard, ?_⟩
    unfold bipDensityFinset
    rw [hcard]
    have hreal : (m₁ : ℝ) * (bipEdges adj U W : ℝ) ≤
        (U.card : ℝ) * (bipEdges adj U' W : ℝ) := by
      exact_mod_cast hU'_ineq
    rw [div_le_div_iff₀ (mul_pos hU_pos hW_pos) (mul_pos hm₁_pos hW_pos)]
    calc
      (bipEdges adj U W : ℝ) * ((m₁ : ℝ) * (W.card : ℝ))
          = ((m₁ : ℝ) * (bipEdges adj U W : ℝ)) * (W.card : ℝ) := by ring
      _ ≤ ((U.card : ℝ) * (bipEdges adj U' W : ℝ)) * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hreal hW_pos.le
      _ = (bipEdges adj U' W : ℝ) * ((U.card : ℝ) * (W.card : ℝ)) := by ring

/-- Shrinking `W` to an `m₂`-element subset (`1 ≤ m₂ ≤ W.card`) without decreasing
`bipDensityFinset`. -/
theorem exists_right_subset_ge_density {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) {m₂ : ℕ}
    (hm₂ : 1 ≤ m₂) (hW : m₂ ≤ W.card) :
    ∃ W' ⊆ W, W'.card = m₂ ∧ bipDensityFinset adj U W ≤ bipDensityFinset adj U W' := by
  rcases exists_left_subset_ge_density (fun w u ↦ adj u w) W U hm₂ hW with
    ⟨W', hsub, hcard, hdens⟩
  rw [bipDensityFinset_swap adj U W, bipDensityFinset_swap adj U W'] at hdens
  exact ⟨W', hsub, hcard, hdens⟩

/-- General rectangle-to-subrectangle density monotonicity: for `1 ≤ m₁ ≤ U.card` and
`1 ≤ m₂ ≤ W.card`, there exist `U' ⊆ U` (`|U'| = m₁`) and `W' ⊆ W` (`|W'| = m₂`) with
`bipDensityFinset adj U W ≤ bipDensityFinset adj U' W'`. -/
theorem exists_subpair_ge_density {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hU : m₁ ≤ U.card) (hW : m₂ ≤ W.card) :
    ∃ U' ⊆ U, ∃ W' ⊆ W,
      U'.card = m₁ ∧ W'.card = m₂ ∧
      bipDensityFinset adj U W ≤ bipDensityFinset adj U' W' := by
  rcases exists_left_subset_ge_density adj U W hm₁ hU with ⟨U', hU'sub, hU'card, hdens1⟩
  rcases exists_right_subset_ge_density adj U' W hm₂ hW with ⟨W', hW'sub, hW'card, hdens2⟩
  exact ⟨U', hU'sub, W', hW'sub, hU'card, hW'card, hdens1.trans hdens2⟩

/-- **Rectangle-to-Square Density Monotonicity**: given `1 ≤ m`, `m ≤ U.card`, `m ≤ W.card`,
there exist `U' ⊆ U` and `W' ⊆ W` with `U'.card = m`, `W'.card = m`, and
`bipDensityFinset adj U W ≤ bipDensityFinset adj U' W'`. -/
theorem exists_square_subpair_ge_density {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) (W : Finset γ₂) {m : ℕ}
    (hm : 1 ≤ m) (hU : m ≤ U.card) (hW : m ≤ W.card) :
    ∃ U' ⊆ U, ∃ W' ⊆ W,
      U'.card = m ∧ W'.card = m ∧
      bipDensityFinset adj U W ≤ bipDensityFinset adj U' W' :=
  exists_subpair_ge_density adj U W hm hm hU hW

/- Section 4: Deterministic Markov / High-Degree & Low-Degree Trimming -/

/-- Repeated maximizer erasure: for any `f : γ → ℝ` and `k ≤ W.card`, erasing `k` successive
maximizers produces `W' ⊆ W` of cardinality `W.card - k` dominated on `W'` by every erased
element `x ∈ W \ W'`. -/
private theorem exists_erase_max_subset {γ : Type*} [DecidableEq γ]
    (f : γ → ℝ) :
    ∀ (k : ℕ) (W : Finset γ), k ≤ W.card →
      ∃ W' ⊆ W, W'.card = W.card - k ∧ ∀ x ∈ W \ W', ∀ w ∈ W', f w ≤ f x := by
  intro k
  induction k with
  | zero =>
    intro W _
    refine ⟨W, Finset.Subset.refl W, by simp, ?_⟩
    intro x hx
    simp at hx
  | succ k ih =>
    intro W hk
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_max_image W f hW_ne with ⟨m, hmW, hm_max⟩
    set W₁ := W.erase m
    have hW₁_card : W₁.card = W.card - 1 := Finset.card_erase_of_mem hmW
    have hk₁ : k ≤ W₁.card := by omega
    rcases ih W₁ hk₁ with ⟨W', hW'sub₁, hW'card, hdom⟩
    have hW'sub : W' ⊆ W := hW'sub₁.trans (Finset.erase_subset m W)
    refine ⟨W', hW'sub, ?_, ?_⟩
    · omega
    · intro x hx w hw
      rcases Finset.mem_sdiff.mp hx with ⟨hxW, hx_not⟩
      by_cases hxm : x = m
      · rw [hxm]
        exact hm_max w (hW'sub hw)
      · have hxW₁ : x ∈ W₁ \ W' :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxm, hxW⟩, hx_not⟩
        exact hdom x hxW₁ w hw

/-- **Deterministic Markov / Low-Moment Trimming (`trim_low_moment`)**:
given `W : Finset γ`, a function `f : γ → ℝ` nonnegative on `W`, and `k < W.card`, erasing `k`
maximizers yields a nonempty subset `W' ⊆ W` of cardinality `W.card - k` such that every
`w ∈ W'` satisfies `f w * (k + 1) ≤ ∑ x ∈ W, f x`. -/
theorem trim_low_moment {γ : Type*} (W : Finset γ) (f : γ → ℝ)
    (hf : ∀ x ∈ W, 0 ≤ f x) {k : ℕ} (hk : k < W.card) :
    ∃ W' ⊆ W,
      W'.card = W.card - k ∧
      W'.Nonempty ∧
      ∀ w ∈ W', f w * (k + 1 : ℝ) ≤ ∑ x ∈ W, f x := by
  classical
  rcases exists_erase_max_subset f k W hk.le with ⟨W', hW'sub, hW'card, hdom⟩
  have hW'_ne : W'.Nonempty := Finset.card_pos.mp (by omega)
  have hsdiff_card : (W \ W').card = k := by
    have hadd := Finset.card_sdiff_add_card_eq_card hW'sub
    omega
  refine ⟨W', hW'sub, hW'card, hW'_ne, ?_⟩
  intro w hw
  set T := insert w (W \ W')
  have hw_notin : w ∉ W \ W' := fun h ↦ (Finset.mem_sdiff.mp h).2 hw
  have hT_card : T.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hw_notin, hsdiff_card]
  have hT_sub : T ⊆ W := Finset.insert_subset (hW'sub hw) Finset.sdiff_subset
  have hT_ge : ∀ y ∈ T, f w ≤ f y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy_sdiff
    · exact le_refl _
    · exact hdom y hy_sdiff w hw
  calc
    f w * (k + 1 : ℝ)
        = (T.card : ℝ) * f w := by rw [hT_card, Nat.cast_add, Nat.cast_one, mul_comm]
    _ = ∑ _y ∈ T, f w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ T, f y := Finset.sum_le_sum hT_ge
    _ ≤ ∑ x ∈ W, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun x hxW _ ↦ hf x hxW)

/-- Simultaneous two-function trimming with general budgets `k₁ + k₂ < W.card`: erasing `k₁`
maximizers of `f` and then `k₂` maximizers of `g` yields `W' ⊆ W` of cardinality
`W.card - (k₁ + k₂)` bounding both `f w * (k₁ + 1)` and `g w * (k₂ + 1)` on `W'`. -/
theorem trim_low_moment_pair {γ : Type*} (W : Finset γ) (f g : γ → ℝ)
    (hf : ∀ x ∈ W, 0 ≤ f x) (hg : ∀ x ∈ W, 0 ≤ g x)
    {k₁ k₂ : ℕ} (hk : k₁ + k₂ < W.card) :
    ∃ W' ⊆ W,
      W'.card = W.card - (k₁ + k₂) ∧
      W'.Nonempty ∧
      (∀ w ∈ W', f w * (k₁ + 1 : ℝ) ≤ ∑ x ∈ W, f x) ∧
      (∀ w ∈ W', g w * (k₂ + 1 : ℝ) ≤ ∑ x ∈ W, g x) := by
  have hk₁ : k₁ < W.card := by omega
  rcases trim_low_moment W f hf hk₁ with ⟨W₁, hW₁sub, hW₁card, _hW₁ne, hf_bound⟩
  have hk₂ : k₂ < W₁.card := by omega
  have hg₁ : ∀ x ∈ W₁, 0 ≤ g x := fun x hx ↦ hg x (hW₁sub hx)
  rcases trim_low_moment W₁ g hg₁ hk₂ with ⟨W', hW'sub₁, hW'card, hW'ne, hg_bound₁⟩
  have hW'sub : W' ⊆ W := hW'sub₁.trans hW₁sub
  have hg_sum : ∑ x ∈ W₁, g x ≤ ∑ x ∈ W, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg hW₁sub (fun x hxW _ ↦ hg x hxW)
  refine ⟨W', hW'sub, ?_, hW'ne, ?_, ?_⟩
  · omega
  · exact fun w hw ↦ hf_bound w (hW'sub₁ hw)
  · exact fun w hw ↦ (hg_bound₁ w hw).trans hg_sum

/-- **Simultaneous Two-Function Trimming (`trim_low_moment_two`)**: when `2 * k < W.card`,
erasing `k` maximizers of `f` and `k` maximizers of `g` yields `W' ⊆ W` with
`W'.card = W.card - 2 * k` such that both `f w * (k + 1) ≤ ∑ x ∈ W, f x` and
`g w * (k + 1) ≤ ∑ x ∈ W, g x` hold for every `w ∈ W'`. -/
theorem trim_low_moment_two {γ : Type*} (W : Finset γ) (f g : γ → ℝ)
    (hf : ∀ x ∈ W, 0 ≤ f x) (hg : ∀ x ∈ W, 0 ≤ g x)
    {k : ℕ} (hk : 2 * k < W.card) :
    ∃ W' ⊆ W,
      W'.card = W.card - 2 * k ∧
      W'.Nonempty ∧
      (∀ w ∈ W', f w * (k + 1 : ℝ) ≤ ∑ x ∈ W, f x) ∧
      (∀ w ∈ W', g w * (k + 1 : ℝ) ≤ ∑ x ∈ W, g x) := by
  have hk' : k + k < W.card := by omega
  rcases trim_low_moment_pair W f g hf hg hk' with ⟨W', hsub, hcard, hne, hf', hg'⟩
  have h2k : k + k = 2 * k := by omega
  rw [h2k] at hcard
  exact ⟨W', hsub, hcard, hne, hf', hg'⟩

/-- Edge-count lower bound when passing to a subset `U' ⊆ U` on the left: at most
`(U.card - U'.card) * W.card` edges are lost. -/
theorem bipEdges_left_subset_ge {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U U' : Finset γ₁} (hU' : U' ⊆ U) (W : Finset γ₂) :
    bipEdges adj U W ≤ bipEdges adj U' W + (U.card - U'.card) * W.card := by
  classical
  rw [← sum_leftDeg_eq_bipEdges adj U W, ← sum_leftDeg_eq_bipEdges adj U' W]
  have hsplit :
      ∑ u ∈ U, leftDeg adj W u =
        ∑ u ∈ U', leftDeg adj W u + ∑ u ∈ U \ U', leftDeg adj W u := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU']
  rw [hsplit]
  refine Nat.add_le_add_left ?_ _
  have hsdiff : (U \ U').card = U.card - U'.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hU'
    omega
  calc
    ∑ u ∈ U \ U', leftDeg adj W u
        ≤ ∑ _u ∈ U \ U', W.card := Finset.sum_le_sum fun u _ ↦ leftDeg_le_card adj W u
    _ = (U \ U').card * W.card := by rw [Finset.sum_const, smul_eq_mul]
    _ = (U.card - U'.card) * W.card := by rw [hsdiff]

/-- Edge-count lower bound when passing to a subset `W' ⊆ W` on the right: at most
`U.card * (W.card - W'.card)` edges are lost. -/
theorem bipEdges_right_subset_ge {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    (U : Finset γ₁) {W W' : Finset γ₂} (hW' : W' ⊆ W) :
    bipEdges adj U W ≤ bipEdges adj U W' + U.card * (W.card - W'.card) := by
  have h := bipEdges_left_subset_ge (fun w u ↦ adj u w) hW' U
  rw [bipEdges_swap adj U W, bipEdges_swap adj U W', Nat.mul_comm] at h
  exact h

/-- Edge-density preservation when passing to any nonempty subset `U' ⊆ U`:
`bipDensityFinset adj U W - (U.card - U'.card) / U.card ≤ bipDensityFinset adj U' W`. -/
theorem bipDensityFinset_left_subset_ge {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U U' : Finset γ₁} {W : Finset γ₂}
    (hU' : U' ⊆ U) (hU'_ne : U'.Nonempty) (hW_ne : W.Nonempty) :
    bipDensityFinset adj U W - ((U.card - U'.card : ℕ) : ℝ) / (U.card : ℝ) ≤
      bipDensityFinset adj U' W := by
  have hU_ne : U.Nonempty := hU'_ne.mono hU'
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hU'_pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'_ne.card_pos
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_ne.card_pos
  have hU'_le_U : (U'.card : ℝ) ≤ (U.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hU')
  have hedges : (bipEdges adj U W : ℝ) - ((U.card - U'.card : ℕ) : ℝ) * (W.card : ℝ) ≤
      (bipEdges adj U' W : ℝ) := by
    have hnat : (bipEdges adj U W : ℝ) ≤
        (bipEdges adj U' W : ℝ) + ((U.card - U'.card : ℕ) : ℝ) * (W.card : ℝ) := by
      exact_mod_cast bipEdges_left_subset_ge adj hU' W
    linarith
  have hlhs_eq :
      bipDensityFinset adj U W - ((U.card - U'.card : ℕ) : ℝ) / (U.card : ℝ) =
        ((bipEdges adj U W : ℝ) - ((U.card - U'.card : ℕ) : ℝ) * (W.card : ℝ)) /
          ((U.card : ℝ) * (W.card : ℝ)) := by
    unfold bipDensityFinset
    have hW_ne0 : (W.card : ℝ) ≠ 0 := hW_pos.ne'
    rw [sub_div, mul_div_mul_right _ _ hW_ne0]
  rw [hlhs_eq]
  unfold bipDensityFinset
  by_cases hnum : (bipEdges adj U W : ℝ) - ((U.card - U'.card : ℕ) : ℝ) * (W.card : ℝ) ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hnum (by positivity)).trans (by positivity)
  · have hnum_pos : 0 < (bipEdges adj U W : ℝ) - ((U.card - U'.card : ℕ) : ℝ) * (W.card : ℝ) :=
      not_le.mp hnum
    have hden_le : (U'.card : ℝ) * (W.card : ℝ) ≤ (U.card : ℝ) * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_right hU'_le_U hW_pos.le
    calc
      ((bipEdges adj U W : ℝ) - ((U.card - U'.card : ℕ) : ℝ) * (W.card : ℝ)) /
          ((U.card : ℝ) * (W.card : ℝ))
          ≤ ((bipEdges adj U W : ℝ) - ((U.card - U'.card : ℕ) : ℝ) * (W.card : ℝ)) /
              ((U'.card : ℝ) * (W.card : ℝ)) :=
            div_le_div_of_nonneg_left hnum_pos.le (mul_pos hU'_pos hW_pos) hden_le
      _ ≤ (bipEdges adj U' W : ℝ) / ((U'.card : ℝ) * (W.card : ℝ)) :=
            div_le_div_of_nonneg_right hedges (by positivity)

/-- Edge-density preservation when passing to any nonempty subset `W' ⊆ W`:
`bipDensityFinset adj U W - (W.card - W'.card) / W.card ≤ bipDensityFinset adj U W'`. -/
theorem bipDensityFinset_right_subset_ge {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W W' : Finset γ₂}
    (hU_ne : U.Nonempty) (hW' : W' ⊆ W) (hW'_ne : W'.Nonempty) :
    bipDensityFinset adj U W - ((W.card - W'.card : ℕ) : ℝ) / (W.card : ℝ) ≤
      bipDensityFinset adj U W' := by
  have h := bipDensityFinset_left_subset_ge (fun w u ↦ adj u w) hW' hW'_ne hU_ne
  rwa [bipDensityFinset_swap adj U W, bipDensityFinset_swap adj U W'] at h

/-- Two-sided edge-density preservation under arbitrary vertex trimming `U' ⊆ U`, `W' ⊆ W`. -/
theorem bipDensityFinset_subpair_ge {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U U' : Finset γ₁} {W W' : Finset γ₂}
    (hU' : U' ⊆ U) (hW' : W' ⊆ W) (hU'_ne : U'.Nonempty) (hW'_ne : W'.Nonempty) :
    bipDensityFinset adj U W -
        ((U.card - U'.card : ℕ) : ℝ) / (U.card : ℝ) -
        ((W.card - W'.card : ℕ) : ℝ) / (W.card : ℝ) ≤
      bipDensityFinset adj U' W' := by
  have hW_ne : W.Nonempty := hW'_ne.mono hW'
  have h1 := bipDensityFinset_left_subset_ge adj hU' hU'_ne hW_ne
  have h2 := bipDensityFinset_right_subset_ge adj hU'_ne hW' hW'_ne
  linarith

/-- **High-Degree Trimming on the Right (`trim_high_degree`)**:
given nonempty `U`, `W` and `k < W.card`, erasing `k` vertices of maximum `rightDeg` in `W`
produces `W' ⊆ W` with `W'.card = W.card - k` such that every `w ∈ W'` satisfies
`rightDeg adj U w * (k + 1) ≤ bipEdges adj U W` and the edge density drops by at most
`k / W.card`. -/
theorem trim_high_degree {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) {k : ℕ} (hk : k < W.card) :
    ∃ W' ⊆ W,
      W'.card = W.card - k ∧
      W'.Nonempty ∧
      (∀ w ∈ W', rightDeg adj U w * (k + 1) ≤ bipEdges adj U W) ∧
      bipDensityFinset adj U W - (k : ℝ) / (W.card : ℝ) ≤ bipDensityFinset adj U W' := by
  rcases trim_low_moment W (fun w ↦ (rightDeg adj U w : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hk with ⟨W', hW'sub, hW'card, hW'ne, hbound⟩
  have hsum_deg : ∑ x ∈ W, (rightDeg adj U x : ℝ) = (bipEdges adj U W : ℝ) := by
    exact_mod_cast sum_rightDeg_eq_bipEdges adj U W
  have hdens := bipDensityFinset_right_subset_ge adj hU hW'sub hW'ne
  have hk_diff : W.card - W'.card = k := by omega
  rw [hk_diff] at hdens
  refine ⟨W', hW'sub, hW'card, hW'ne, ?_, hdens⟩
  intro w hw
  have hw_real : (rightDeg adj U w : ℝ) * (k + 1 : ℝ) ≤ (bipEdges adj U W : ℝ) := by
    rw [← hsum_deg]
    exact hbound w hw
  exact_mod_cast hw_real

/-- Symmetric high-degree trimming on the left part `U`: erasing `k < U.card` vertices of
maximum `leftDeg` yields `U' ⊆ U` (`|U'| = |U| - k`) with
`leftDeg adj W u * (k + 1) ≤ bipEdges adj U W` and density loss at most `k / U.card`. -/
theorem trim_high_leftDeg {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hW : W.Nonempty) {k : ℕ} (hk : k < U.card) :
    ∃ U' ⊆ U,
      U'.card = U.card - k ∧
      U'.Nonempty ∧
      (∀ u ∈ U', leftDeg adj W u * (k + 1) ≤ bipEdges adj U W) ∧
      bipDensityFinset adj U W - (k : ℝ) / (U.card : ℝ) ≤ bipDensityFinset adj U' W := by
  rcases trim_high_degree (fun w u ↦ adj u w) hW hk with
    ⟨U', hU'sub, hU'card, hU'ne, hdeg, hdens⟩
  rw [bipDensityFinset_swap adj U W, bipDensityFinset_swap adj U' W] at hdens
  refine ⟨U', hU'sub, hU'card, hU'ne, ?_, hdens⟩
  intro u hu
  rw [← bipEdges_swap adj U W]
  exact hdeg u hu

/-- Removing below-average-degree vertices from `U` never decreases `bipDensityFinset`. -/
theorem bipDensityFinset_ge_of_trim_low_leftDeg {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U U' : Finset γ₁} {W : Finset γ₂}
    (hU' : U' ⊆ U) (hU'_ne : U'.Nonempty) (hW_ne : W.Nonempty)
    (hlow : ∀ u ∈ U, u ∉ U' →
      (leftDeg adj W u : ℝ) ≤ bipDensityFinset adj U W * (W.card : ℝ)) :
    bipDensityFinset adj U W ≤ bipDensityFinset adj U' W := by
  classical
  have hU_ne : U.Nonempty := hU'_ne.mono hU'
  have hU'_pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'_ne.card_pos
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW_ne.card_pos
  have hsplit :
      (bipEdges adj U W : ℝ) =
        (bipEdges adj U' W : ℝ) + ∑ u ∈ U \ U', (leftDeg adj W u : ℝ) := by
    have hnat :
        bipEdges adj U W = bipEdges adj U' W + ∑ u ∈ U \ U', leftDeg adj W u := by
      rw [← sum_leftDeg_eq_bipEdges adj U W, ← sum_leftDeg_eq_bipEdges adj U' W,
        ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU']
    exact_mod_cast hnat
  have hsdiff_card : ((U \ U').card : ℝ) = (U.card : ℝ) - (U'.card : ℝ) := by
    have hadd := Finset.card_sdiff_add_card_eq_card hU'
    have hreal : ((U \ U').card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hadd
    linarith
  have hlow_sum :
      ∑ u ∈ U \ U', (leftDeg adj W u : ℝ) ≤
        ((U.card : ℝ) - (U'.card : ℝ)) * (bipDensityFinset adj U W * (W.card : ℝ)) := by
    calc
      ∑ u ∈ U \ U', (leftDeg adj W u : ℝ)
          ≤ ∑ _u ∈ U \ U', (bipDensityFinset adj U W * (W.card : ℝ)) := by
            refine Finset.sum_le_sum ?_
            intro u hu
            rcases Finset.mem_sdiff.mp hu with ⟨huU, hu_not⟩
            exact hlow u huU hu_not
      _ = ((U \ U').card : ℝ) * (bipDensityFinset adj U W * (W.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((U.card : ℝ) - (U'.card : ℝ)) * (bipDensityFinset adj U W * (W.card : ℝ)) := by
            rw [hsdiff_card]
  have htotal := bipEdges_eq_bipDensityFinset_mul adj hU_ne hW_ne
  have hedges_ge :
      bipDensityFinset adj U W * ((U'.card : ℝ) * (W.card : ℝ)) ≤
        (bipEdges adj U' W : ℝ) := by
    linarith
  unfold bipDensityFinset at hedges_ge ⊢
  exact (le_div_iff₀ (mul_pos hU'_pos hW_pos)).mpr hedges_ge

/-- Removing below-average-degree vertices from `W` never decreases `bipDensityFinset`. -/
theorem bipDensityFinset_ge_of_trim_low_rightDeg {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W W' : Finset γ₂}
    (hU_ne : U.Nonempty) (hW' : W' ⊆ W) (hW'_ne : W'.Nonempty)
    (hlow : ∀ w ∈ W, w ∉ W' →
      (rightDeg adj U w : ℝ) ≤ bipDensityFinset adj U W * (U.card : ℝ)) :
    bipDensityFinset adj U W ≤ bipDensityFinset adj U W' := by
  have h := bipDensityFinset_ge_of_trim_low_leftDeg (fun w u ↦ adj u w) hW' hW'_ne hU_ne
    (fun w hw hnot ↦ by
      rw [bipDensityFinset_swap adj U W]
      exact hlow w hw hnot)
  rwa [bipDensityFinset_swap adj U W, bipDensityFinset_swap adj U W'] at h

/-- **Low-Degree Trimming on the Left (`trim_low_leftDeg`)**:
filtering `U` to vertices of degree at least `β * W.card` (where `0 ≤ β < α ≤ bipDensityFinset adj U W`)
produces a nonempty subset `U' ⊆ U` of size at least `(α - β) * U.card` in which every vertex
has minimum degree `≥ β * W.card` and `bipDensityFinset adj U W ≤ bipDensityFinset adj U' W`. -/
theorem trim_low_leftDeg {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) (hW : W.Nonempty)
    {α β : ℝ} (hβ_nonneg : 0 ≤ β) (hβα : β < α) (hdens : α ≤ bipDensityFinset adj U W) :
    ∃ U' ⊆ U,
      U'.Nonempty ∧
      (α - β) * (U.card : ℝ) ≤ (U'.card : ℝ) ∧
      (∀ u ∈ U', β * (W.card : ℝ) ≤ (leftDeg adj W u : ℝ)) ∧
      bipDensityFinset adj U W ≤ bipDensityFinset adj U' W := by
  classical
  set U' := U.filter (fun u ↦ β * (W.card : ℝ) ≤ (leftDeg adj W u : ℝ))
  have hU'sub : U' ⊆ U := Finset.filter_subset _ U
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hsplit :
      (bipEdges adj U W : ℝ) =
        ∑ u ∈ U', (leftDeg adj W u : ℝ) + ∑ u ∈ U \ U', (leftDeg adj W u : ℝ) := by
    have hnat :
        bipEdges adj U W = ∑ u ∈ U', leftDeg adj W u + ∑ u ∈ U \ U', leftDeg adj W u := by
      rw [← sum_leftDeg_eq_bipEdges adj U W,
        ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU'sub]
    exact_mod_cast hnat
  have hhigh_ub : ∑ u ∈ U', (leftDeg adj W u : ℝ) ≤ (U'.card : ℝ) * (W.card : ℝ) := by
    calc
      ∑ u ∈ U', (leftDeg adj W u : ℝ)
          ≤ ∑ _u ∈ U', (W.card : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (leftDeg_le_card adj W u)
      _ = (U'.card : ℝ) * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsdiff_card : ((U \ U').card : ℝ) = (U.card : ℝ) - (U'.card : ℝ) := by
    have hadd := Finset.card_sdiff_add_card_eq_card hU'sub
    have hreal : ((U \ U').card : ℝ) + (U'.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hadd
    linarith
  have hlow_ub :
      ∑ u ∈ U \ U', (leftDeg adj W u : ℝ) ≤
        ((U.card : ℝ) - (U'.card : ℝ)) * (β * (W.card : ℝ)) := by
    calc
      ∑ u ∈ U \ U', (leftDeg adj W u : ℝ)
          ≤ ∑ _u ∈ U \ U', (β * (W.card : ℝ)) := by
            refine Finset.sum_le_sum ?_
            intro u hu
            rcases Finset.mem_sdiff.mp hu with ⟨huU, hu_not⟩
            have hnot : ¬ β * (W.card : ℝ) ≤ (leftDeg adj W u : ℝ) := by
              intro hge
              exact hu_not (Finset.mem_filter.mpr ⟨huU, hge⟩)
            exact (not_le.mp hnot).le
      _ = ((U \ U').card : ℝ) * (β * (W.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((U.card : ℝ) - (U'.card : ℝ)) * (β * (W.card : ℝ)) := by rw [hsdiff_card]
  have hedges_lb : α * ((U.card : ℝ) * (W.card : ℝ)) ≤ (bipEdges adj U W : ℝ) := by
    rw [bipEdges_eq_bipDensityFinset_mul adj hU hW]
    exact mul_le_mul_of_nonneg_right hdens (by positivity)
  have hcard_ineq : (α - β) * (U.card : ℝ) ≤ (1 - β) * (U'.card : ℝ) := by
    have hmulW :
        ((α - β) * (U.card : ℝ)) * (W.card : ℝ) ≤
          ((1 - β) * (U'.card : ℝ)) * (W.card : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hmulW hW_pos
  have hcard_ge : (α - β) * (U.card : ℝ) ≤ (U'.card : ℝ) := by
    have h1mβ : (1 - β) * (U'.card : ℝ) ≤ 1 * (U'.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hU'_ne : U'.Nonempty := by
    have hpos : 0 < (U'.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (sub_pos.mpr hβα) hU_pos) hcard_ge
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨U', hU'sub, hU'_ne, hcard_ge, ?_, ?_⟩
  · intro u hu
    exact (Finset.mem_filter.mp hu).2
  · refine bipDensityFinset_ge_of_trim_low_leftDeg adj hU'sub hU'_ne hW ?_
    intro u huU hu_not
    have hnot : ¬ β * (W.card : ℝ) ≤ (leftDeg adj W u : ℝ) :=
      fun hge ↦ hu_not (Finset.mem_filter.mpr ⟨huU, hge⟩)
    calc
      (leftDeg adj W u : ℝ) ≤ β * (W.card : ℝ) := (not_le.mp hnot).le
      _ ≤ α * (W.card : ℝ) := mul_le_mul_of_nonneg_right hβα.le hW_pos.le
      _ ≤ bipDensityFinset adj U W * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_right hdens hW_pos.le

/-- Symmetric low-degree trimming on the right part `W`. -/
theorem trim_low_rightDeg {γ₁ γ₂ : Type*}
    (adj : γ₁ → γ₂ → Prop) [DecidableRel adj]
    {U : Finset γ₁} {W : Finset γ₂} (hU : U.Nonempty) (hW : W.Nonempty)
    {α β : ℝ} (hβ_nonneg : 0 ≤ β) (hβα : β < α) (hdens : α ≤ bipDensityFinset adj U W) :
    ∃ W' ⊆ W,
      W'.Nonempty ∧
      (α - β) * (W.card : ℝ) ≤ (W'.card : ℝ) ∧
      (∀ w ∈ W', β * (U.card : ℝ) ≤ (rightDeg adj U w : ℝ)) ∧
      bipDensityFinset adj U W ≤ bipDensityFinset adj U W' := by
  have hdens_swap : α ≤ bipDensityFinset (fun w u ↦ adj u w) W U := by
    rwa [bipDensityFinset_swap]
  rcases trim_low_leftDeg (fun w u ↦ adj u w) hW hU hβ_nonneg hβα hdens_swap with
    ⟨W', hW'sub, hW'ne, hcard, hdeg, hdens'⟩
  rw [bipDensityFinset_swap adj U W, bipDensityFinset_swap adj U W'] at hdens'
  exact ⟨W', hW'sub, hW'ne, hcard, hdeg, hdens'⟩

end Erdos181
