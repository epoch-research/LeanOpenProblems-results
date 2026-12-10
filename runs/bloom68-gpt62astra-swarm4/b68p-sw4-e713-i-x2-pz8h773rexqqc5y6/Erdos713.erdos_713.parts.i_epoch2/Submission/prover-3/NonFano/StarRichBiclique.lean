import Submission.NonFano.StarLawBase

/-! # Finite biclique inequality, with replacement

Two applications of the finite power-mean inequality. The red and blue seed
laws can be different and the relation need not be symmetric. There are no
injectivity, minimum-degree, or large-order assumptions.
-/
namespace NonFano.StarTest
open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem mass_nonneg (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (P : X → Prop) : 0 ≤ mass w P :=
  sum_nonneg fun x _ => hw x

/-- Given the red tuple, a single successful column is adjacent in `R` to every red. -/
def commonColumn {r : ℕ} (R : X → Y → Prop) (x : Fin r → X) (v : Y) := ∀ i, R (x i) v

theorem mean_commonColumn (r : ℕ) (w : X → ℝ) (v : Y → ℝ) (R : X → Y → Prop) :
    (∑ x : Fin r → X, (∏ i, w (x i)) * mass v (commonColumn R x)) =
      ∑ y, v y * mass w (fun a => R a y) ^ r := by
  classical
  have col (y : Y) : mass (fun x : Fin r → X => ∏ i, w (x i)) (fun x => commonColumn R x y) =
      mass w (fun a => R a y)^r := by
    rw [show (fun x : Fin r → X => commonColumn R x y) = (fun x => ∀ i, R (x i) y) from rfl,
        mass_pi (fun _ => w) (fun _ a => R a y)]
    simp
  simp_rw [← col, mass, sum_filter, mul_sum, mul_ite, mul_zero]; rw [sum_comm]
  apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _; rw [mul_comm]

/-- Weighted finite `K_{r,s}` (homomorphism) density is at least the `r*s`-th
power of edge density. The RHS has already integrated out the `s` iid columns. -/
theorem biclique_lower (r s : ℕ) (w : X → ℝ) (v : Y → ℝ) (R : X → Y → Prop)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y) (hws : ∑ x, w x = 1) (hvs : ∑ y, v y = 1)
    {β : ℝ} (hβ : 0 ≤ β) (hdens : β ≤ ∑ y, v y * mass w (fun a => R a y)) :
    β^(r*s) ≤ ∑ x : Fin r → X, (∏ i, w (x i)) * mass v (commonColumn R x)^s := by
  classical
  have h1 : β^r ≤ ∑ y, v y * mass w (fun a => R a y)^r :=
    (pow_le_pow_left₀ hβ hdens r).trans <| Real.pow_arith_mean_le_arith_mean_pow univ v _
      (fun y _ => hv y) hvs (fun _ _ => mass_nonneg _ hw _) r
  rw [← mean_commonColumn] at h1
  rw [pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg hβ r) h1 s).trans
  apply Real.pow_arith_mean_le_arith_mean_pow
  · exact fun x _ => prod_nonneg fun _ _ => hw _
  · simp only [← Fintype.prod_sum, hws, prod_const_one]
  · exact fun x _ => mass_nonneg _ hv _

/-- The finite uniform weight; no default element and no `Nonempty` instance. -/
noncomputable def uniformWt (X : Type*) [Fintype X] (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹

theorem uniformWt_nonneg (x : X) : 0 ≤ uniformWt X x := by unfold uniformWt; positivity

theorem sum_uniformWt (hn : 0 < Fintype.card X) : ∑ x, uniformWt X x = 1 := by
  have hn' : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [uniformWt, hn']

theorem uniform_edge_density (R : X → Y → Prop) [DecidableRel R] :
    (∑ y, uniformWt Y y * mass (uniformWt X) (fun a => R a y)) =
      ((univ.filter fun p : X × Y => R p.1 p.2).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  classical
  let c : ℝ := ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹
  calc
    _ = ∑ y, ∑ x, if R x y then c else 0 := by
      simp only [mass, sum_filter, uniformWt, c, mul_sum, mul_ite, mul_zero, mul_inv_rev]
    _ = ∑ p : X × Y, if R p.1 p.2 then c else 0 := by rw [sum_comm, Fintype.sum_prod_type]
    _ = _ := by simp [← sum_filter, c, div_eq_mul_inv]

/-- Uniform independent red seeds and blue seeds, in the same finite host.
This is the form used by the star-law transfer. -/
theorem uniform_biclique_lower (r s : ℕ) (R : X → X → Prop) [DecidableRel R]
    (hn : 0 < Fintype.card X) {β : ℝ} (hβ : 0 ≤ β)
    (hdens : β * (Fintype.card X : ℝ)^2 ≤ ((univ.filter fun p : X × X => R p.1 p.2).card : ℝ)) :
    β^(r*s) ≤ ∑ x : Fin r → X, (∏ i, uniformWt X (x i)) * mass (uniformWt X) (commonColumn R x)^s := by
  apply biclique_lower r s _ _ R uniformWt_nonneg uniformWt_nonneg (sum_uniformWt hn) (sum_uniformWt hn) hβ
  rw [uniform_edge_density, ← sq]
  have hn' : 0 < (Fintype.card X : ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ (sq_pos_of_pos hn')).mpr hdens

end NonFano.StarTest
