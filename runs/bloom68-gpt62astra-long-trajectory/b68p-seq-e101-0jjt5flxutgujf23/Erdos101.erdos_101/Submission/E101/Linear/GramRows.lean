import Mathlib
import Submission.E101.Linear.GramBasic

/-!
# Assembly of affine-profile rows

A scalar coefficient `w r i` on wire `i` acts on the affine profile by
`w r i * (pᵢ + uᵣ qᵢ)`. Diagonal energy and absolute coefficient overlap
are enough; neither the Gram splitting nor its matrix estimates are inputs.
-/

namespace E101.Gram

open Finset Matrix

noncomputable section

variable {ρ ι : Type*}

/-- Expand each wire into its two scalar profile coordinates. -/
def affineRows (w : Matrix ρ ι ℝ) (u : ρ → ℝ) : Matrix ρ (ι × Fin 2) ℝ :=
  fun r it => w r it.1 * ![1, u r] it.2

theorem affineRows_mulVec [Fintype ι] (w : Matrix ρ ι ℝ) (u : ρ → ℝ)
    (x : ι × Fin 2 → ℝ) (r : ρ) :
    (affineRows w u *ᵥ x) r = ∑ i, w r i * (x (i,0) + u r * x (i,1)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, affineRows, Matrix.cons_val]
  exact sum_congr rfl fun i _ => by ring

/-- The diagonal blocks pay the lower energy and the other blocks are bounded by
pair overlap. The latter counts scalar rows, not the number of Jacobian columns. -/
theorem nullity_affineRows [Fintype ρ] [Fintype ι] (w : Matrix ρ ι ℝ) (u : ρ → ℝ)
    {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hu : ∀ r, |u r| ≤ 1)
    (hdiag : ∀ i p q, c * (p ^ 2 + q ^ 2) ≤ ∑ r, (w r i * (p + u r * q)) ^ 2)
    (hpair : ∀ i j, i ≠ j → (∑ r, |w r i * w r j|) ≤ M) :
    (nullity (affineRows w u) : ℝ) * c ^ 2 ≤ (2 * Fintype.card ι : ℝ) ^ 2 * M ^ 2 := by
  classical
  let J := affineRows w u
  let A (i : ι) : Matrix ρ (Fin 2) ℝ := fun r t => J r (i,t)
  let D : Matrix (ι × Fin 2) (ι × Fin 2) ℝ := fun it js =>
    if js.1 = it.1 then ((A it.1)ᵀ * A it.1) it.2 js.2 else 0
  let E := Jᵀ * J - D
  have hs : Jᵀ * J = D + E := by dsimp [E]; abel
  have hD (x : ι × Fin 2 → ℝ) : c * (∑ j, x j ^ 2) ≤ x ⬝ᵥ (D *ᵥ x) := by
    let z (i : ι) (s : Fin 2) := x (i,s)
    have hcoord (i t) : (D *ᵥ x) (i,t) = (((A i)ᵀ * A i) *ᵥ z i) t := by
      change (∑ js, D (i,t) js * x js) = _
      rw [Fintype.sum_prod_type, sum_eq_single i]
      · simp [D, z, mulVec, dotProduct]
      · intro j _ hj; simp [D, hj]
      · simp
    have hblock (i) : z i ⬝ᵥ (((A i)ᵀ * A i) *ᵥ z i) =
        ∑ r, (w r i * (z i 0 + u r * z i 1)) ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      apply sum_congr rfl
      intro r _
      simp [mulVec, dotProduct, Fin.sum_univ_two, A, J, affineRows]; ring
    calc
      _ = ∑ i, c * (z i 0 ^ 2 + z i 1 ^ 2) := by
        rw [Fintype.sum_prod_type, mul_sum]; simp only [Fin.sum_univ_two, z]
      _ ≤ ∑ i, ∑ r, (w r i * (z i 0 + u r * z i 1)) ^ 2 :=
        sum_le_sum fun i _ => hdiag i _ _
      _ = ∑ i, z i ⬝ᵥ (((A i)ᵀ * A i) *ᵥ z i) := by simp_rw [hblock]
      _ = _ := by simp only [dotProduct, Fintype.sum_prod_type, hcoord, z]
  have hE (it js : ι × Fin 2) : |E it js| ≤ M := by
    obtain ⟨i,t⟩ := it
    obtain ⟨j,s⟩ := js
    change |(Jᵀ * J) (i,t) (j,s) - D (i,t) (j,s)| ≤ M
    by_cases hji : j = i
    · subst j
      have h : (Jᵀ * J) (i,t) (i,s) = ((A i)ᵀ * A i) t s := rfl
      simpa [D, h] using hM
    · simp only [D, hji, if_false, sub_zero, mul_apply, transpose_apply]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (hpair i j (Ne.symm hji))
      apply sum_le_sum
      intro r _
      have hb (a : Fin 2) : |![1, u r] a| ≤ 1 := by fin_cases a <;> simp [hu r]
      have he (l a) : |J r (l,a)| ≤ |w r l| := by
        simpa [J, affineRows, abs_mul] using
          mul_le_mul_of_nonneg_left (hb a) (abs_nonneg (w r l))
      simp only [abs_mul]
      exact mul_le_mul (he i t) (he j s) (abs_nonneg _) (abs_nonneg _)
  simpa [Fintype.card_prod, mul_comm (Fintype.card ι : ℝ) 2] using
    nullity_mul_sq_le_entries J D E hc hs (coercive_of_quadratic D hD) hE

end

end E101.Gram
