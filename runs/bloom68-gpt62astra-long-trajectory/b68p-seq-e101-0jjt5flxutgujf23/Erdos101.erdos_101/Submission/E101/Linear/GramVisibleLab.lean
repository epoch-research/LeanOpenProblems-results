import Mathlib
import Submission.E101.Linear.GramVisible

/-!
# The visible core bound in physical lab coordinates

`visible_lab_nullity` only uses a peeled crop of actual incidences, with the
geometric bounds of §4 of `notes/finite-gauge-audit-rank.md`. Normalizing time
is an invertible change in the profile columns. Along a wire, squared site
distance is `(1+v²)` times squared time separation. Two transverse wires
cannot share two such sites. Neither normalized spacing nor a Gram estimate
is an additional input to this theorem.
-/

namespace E101.Gram

open Finset Matrix

noncomputable section

variable {σ ι : Type*}

/-- `(k,a) ↦ (k+t₀ a, R a)` on every wire. -/
def profileChange (ι : Type*) (t₀ R : ℝ) (hR : R ≠ 0) :
    (ι × Fin 2 → ℝ) ≃ₗ[ℝ] (ι × Fin 2 → ℝ) where
  toFun x it := ![x (it.1,0) + t₀ * x (it.1,1), R * x (it.1,1)] it.2
  invFun y it := ![y (it.1,0) - t₀ * (y (it.1,1) / R), y (it.1,1) / R] it.2
  left_inv x := by funext ⟨i,j⟩; fin_cases j <;> simp [hR]
  right_inv y := by funext ⟨i,j⟩; fin_cases j <;> simp [mul_div_cancel₀ _ hR]
  map_add' x y := by funext ⟨i,j⟩; fin_cases j <;> simp <;> ring
  map_smul' r x := by funext ⟨i,j⟩; fin_cases j <;> simp <;> ring

/-- Recenter and rescale *all* row times simultaneously without changing nullity. -/
theorem nullity_recenter [Fintype ι] (w : Matrix σ ι ℝ) (t : σ → ℝ) (t₀ R : ℝ) (hR : R ≠ 0) :
    nullity (affineRows w t) = nullity (affineRows w (fun s => (t s - t₀) / R)) := by
  let e := profileChange ι t₀ R hR
  let u s := (t s - t₀) / R
  have h (x) : affineRows w u *ᵥ (e x) = affineRows w t *ᵥ x := by
    funext s; rw [affineRows_mulVec, affineRows_mulVec]
    apply sum_congr rfl
    intro i _
    congr 1
    change (x (i,0) + t₀ * x (i,1)) + (t s - t₀) / R * (R * x (i,1)) = _
    field_simp; ring
  apply (e.ofSubmodules _ _ ?_).finrank_eq
  ext x
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  change affineRows w t *ᵥ e.symm x = 0 ↔ affineRows w u *ᵥ x = 0
  rw [← h, e.apply_symm_apply]

/-- Euclidean separation along a line of bounded speed supplies the time gap. -/
theorem normalized_gap_of_site_separation {t₁ t₂ y₁ y₂ v V s₀ t₀ R : ℝ}
    (hs : 0 ≤ s₀) (hR : 0 < R) (hv : |v| ≤ V) (hwire : y₂ - y₁ = v * (t₂ - t₁))
    (hsep : s₀ ^ 2 ≤ (t₂ - t₁) ^ 2 + (y₂ - y₁) ^ 2) :
    s₀ / Real.sqrt (1 + V ^ 2) / R ≤ |(t₂ - t₀) / R - (t₁ - t₀) / R| := by
  have hsq : v ^ 2 ≤ V ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h : s₀ ≤ |t₂ - t₁| * Real.sqrt (1 + V ^ 2) := by
    apply (sq_le_sq₀ hs (by positivity)).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (t₂ - t₁) ^ 2 + (y₂ - y₁) ^ 2 := hsep
      _ = (t₂ - t₁) ^ 2 * (1 + v ^ 2) := by rw [hwire]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hsq 1) (sq_nonneg _)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) hR.le

/-- **Physical-coordinate core pass.** Times lie within `R` of `t₀`, distinct
sites have squared Euclidean distance at least `s₀²`, and each of the four
*witnessing* wires actually passes through the reported site. Cross-role
velocity gaps are only tested within marked rows. The output is for the
ordinary, unscaled lab Jacobian on the whole peeled parent. -/
theorem visible_lab_nullity [Fintype σ] [Fintype ι] (L : σ → Fin 4 ↪ ι)
    (v h : ι → ℝ) (t y : σ → ℝ) {B θ R s₀ Δ V t₀ : ℝ}
    (hR : 0 < R) (h8 : 8 ≤ θ * R) (hs₀ : 0 < s₀) (hΔ : 0 < Δ) (hV : 0 ≤ V)
    (hn : (Fintype.card ι : ℝ) ≤ B * R) (ht : ∀ s, |t s - t₀| ≤ R) (hv : ∀ i, |v i| ≤ V)
    (hinc : ∀ s a, y s = h (L s a) + v (L s a) * t s)
    (hport : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (hdeg : ∀ i, θ * R ≤ ((marks L i).card : ℝ))
    (hsites : ∀ p q, p ≠ q → s₀ ^ 2 ≤ (t q - t p) ^ 2 + (y q - y p) ^ 2) :
    (nullity (fourJacobian L v t) : ℝ) ≤
      (2 * B * (2 * (2 * V) ^ 2) / (Δ ^ 2 * θ ^ 3 * (s₀ / Real.sqrt (1 + V ^ 2)) ^ 2 / 512)) ^ 2 := by
  classical
  let u s := (t s - t₀) / R
  let g := s₀ / Real.sqrt (1 + V ^ 2)
  have hg : 0 < g := by dsimp [g]; positivity
  have hline (i s) (hs : s ∈ marks L i) : y s = h i + v i * t s := by
    obtain ⟨a, rfl⟩ := (mem_marks L).mp hs
    exact hinc s a
  have hwire (i p q) (hp : p ∈ marks L i) (hq : q ∈ marks L i) :
      y q - y p = v i * (t q - t p) := by rw [hline i q hq, hline i p hp]; ring
  have hsep (i p) (hp : p ∈ marks L i) (q) (hq : q ∈ marks L i) (hne : p ≠ q) :
      g / R ≤ |u q - u p| :=
    normalized_gap_of_site_separation hs₀.le hR (hv i) (hwire i p q hp hq) (hsites p q hne)
  have hpair (i j : ι) (hij : i ≠ j) : (marks L i ∩ marks L j).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpi, hpj⟩ := mem_inter.mp hp
    obtain ⟨hqi, hqj⟩ := mem_inter.mp hq
    by_contra hpq
    have htne : t q - t p ≠ 0 := by
      intro htp
      have hs := hsep i p hpi q hqi hpq
      simp [u, sub_eq_zero.mp htp] at hs
      exact (div_pos hg hR).not_ge hs
    have heq : (v i - v j) * (t q - t p) = 0 := by
      rw [sub_mul, ← hwire i p q hpi hqi, ← hwire j p q hpj hqj, sub_self]
    have hvij := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right htne)
    obtain ⟨a, rfl⟩ := (mem_marks L).mp hpi
    obtain ⟨b, rfl⟩ := (mem_marks L).mp hpj
    have hab : a ≠ b := fun e => hij (congrArg (L p) e)
    have hbad := hport p a b hab
    rw [hvij, sub_self, abs_zero] at hbad
    exact hΔ.not_ge hbad
  have hchange : nullity (fourJacobian L v t) = nullity (fourJacobian L v u) :=
    nullity_recenter (siteWeights L v) (fun r => t r.1) t₀ R hR.ne'
  rw [hchange]
  apply visible_core_nullity L v u hR h8 hg hΔ hV hn _ hv hport hdeg hsep hpair
  intro s
  dsimp only [u]
  rw [abs_div, abs_of_pos hR]
  exact (div_le_one hR).mpr (ht s)

end

end E101.Gram
