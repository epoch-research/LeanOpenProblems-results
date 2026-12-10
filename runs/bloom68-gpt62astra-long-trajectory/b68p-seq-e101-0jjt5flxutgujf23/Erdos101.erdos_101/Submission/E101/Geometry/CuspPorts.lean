import Submission.E101.Geometry.Mobius
import Submission.E101.Geometry.CuspPortsBoard

/-!
# Uniform exclusion of dense real cusp ports

`FourDiagram.exists_cusp_cutoffs` chooses the crop size from the lower
density alone, then chooses the port threshold. `exists_gauge_cusp_cutoffs`
has the same uniformity even when the chart is chosen separately for each
diagram. Neither theorem asks for small widths at the original arity.
-/

namespace E101.FourDiagram

open CuspSmall
universe u v

/-- Quantitative bridge: at crop scale `k` the strict small-board test is
implied by the speed threshold `T > 5*k`, irrespective of the full arity. -/
theorem cusp_crop_bound {W R : Type*} [Fintype W] (D : FourDiagram W R) (A : Finset R)
    {T : ℝ} (hT : 1 < T) (f : R → Equiv.Perm (Fin 4)) (roles : D.CuspRoles A T f)
    {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ Fintype.card W) (hscale : 5 * (k : ℝ) < T)
    {δ : ℝ} (hδ : 0 < δ) (dense : δ ≤ (A.card : ℝ) / (Fintype.card W : ℝ)^2) :
    δ * (k : ℝ)^2 / 9 ≤ (rowBound (δ / 225) : ℝ) := by
  let B := D.cuspBoard A hT f roles
  obtain ⟨hH, hV⟩ := D.cuspBoard_usesSlots A hT f roles
  have ht := zero_lt_one.trans hT
  have narrow : (5 * (k : ℝ))^2 * B.u * B.v < 1 := by
    change (5 * (k : ℝ))^2 * (1 / T) * (1 / T) < 1
    rw [mul_one_div, mul_one_div, div_lt_iff₀ ht, div_lt_iff₀ ht, one_mul, ← sq]
    exact (sq_lt_sq₀ (by positivity) ht.le).mpr hscale
  exact B.large_to_small D (Fintype.equivFin W) (Fintype.equivFin W) hH hV hk hkn hδ dense narrow

/-- A fixed crop arity whose minimum retained mass already exceeds the
small-board cutoff at density `δ/225`. -/
private theorem exists_cusp_scale {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 4 ≤ k ∧ (rowBound (δ / 225) : ℝ) < δ * (k : ℝ)^2 / 9 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (4 : ℝ) (9 * (rowBound (δ / 225) : ℝ) / δ))
  have four : (4 : ℝ) ≤ k := (le_max_left ..).trans hk.le
  have lower := (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hk)
  have sq : (k : ℝ) ≤ (k : ℝ)^2 := le_self_pow₀ (by linarith only [four]) (by decide)
  refine ⟨k, by exact_mod_cast four, ?_⟩
  linarith only [lower, mul_le_mul_of_nonneg_left sq hδ.le]

/-- For fixed positive lower density there are uniform speed and arity
cutoffs. There is no dense family of selected rows with two witnesses in
each port; the role permutation need not be common across rows. -/
theorem exists_cusp_cutoffs {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ≥ (2 : ℝ), ∃ N : ℕ, ∀ {W : Type u} {R : Type v} [Fintype W] (D : FourDiagram W R),
      N ≤ Fintype.card W → ∀ (A : Finset R) (f : R → Equiv.Perm (Fin 4)), D.CuspRoles A T f →
        ¬ δ ≤ (A.card : ℝ) / (Fintype.card W : ℝ)^2 := by
  obtain ⟨k, hk, large⟩ := exists_cusp_scale hδ
  have four : (4 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨5 * (k : ℝ) + 1, by linarith only [four], k, ?_⟩
  intro W R _ D hn A f roles dense
  exact large.not_ge (D.cusp_crop_bound A (by linarith only [four]) f roles hk hn
    (by linarith) hδ dense)

/-- The same cutoff works for *every* common real gauge of a diagram.
`hpole` is the domain test for that chart on the diagram's wire alphabet.
Only the selected rows must pass the four port tests, now on `G.act` speeds. -/
theorem exists_gauge_cusp_cutoffs {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ≥ (2 : ℝ), ∃ N : ℕ, ∀ {W : Type u} {R : Type v} [Fintype W] (D : FourDiagram W R),
      N ≤ Fintype.card W → ∀ (G : Gauge) (hpole : ∀ w, G.den (D.vel w) ≠ 0)
        (A : Finset R) (f : R → Equiv.Perm (Fin 4)), (D.gauge G hpole).CuspRoles A T f →
        ¬ δ ≤ (A.card : ℝ) / (Fintype.card W : ℝ)^2 := by
  obtain ⟨T, hT, N, cut⟩ := exists_cusp_cutoffs.{u,v} hδ
  refine ⟨T, hT, N, ?_⟩
  intro W R _ D hn G hpole
  exact cut (D.gauge G hpole) hn

end E101.FourDiagram
