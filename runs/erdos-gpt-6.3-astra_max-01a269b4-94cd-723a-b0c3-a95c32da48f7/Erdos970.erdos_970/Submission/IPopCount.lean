import Submission.IPopDet

/-!
# Counting triple collisions

For a label `e` let its degree be the number of points that hit `e`.
The first moment of the degrees counts point-label incidences. Their
third moment counts ordered triples of points together with a common
label, including triples with repetitions.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Inc.PopAux
open Zip Finset

/-- Cubic Jensen at degree `N/H²`, scaled to avoid divisions. We use
`x³ - (3N²x - 2N³) = (x-N)²(x+2N)` at `x = H² * t e`. This works even
with just an upper bound for the number of labels. -/
private lemma cubic_lower {ι : Type*} {D : Finset ι} {t : ι → ℝ} {N P H : ℝ}
    (hN : 0 ≤ N) (hH : 0 < H) (hD : (D.card:ℝ) ≤ P*H)
    (ht : ∀ e ∈ D, 0 ≤ t e) (hsum : N*P ≤ H * ∑ e ∈ D, t e) :
    N^3 * P ≤ H^5 * ∑ e ∈ D, t e ^ 3 := by
  have tangent (x : ℝ) (hx : 0 ≤ x) : 3*N^2*x - 2*N^3 ≤ x^3 := by
    linarith only [mul_nonneg (sq_nonneg (x-N)) (show 0 ≤ x + 2*N by positivity)]
  apply (mul_le_mul_iff_right₀ hH).mp
  calc
    H * (N^3 * P) = 3*N^2*H * (N*P) - 2*N^3 * (P*H) := by ring
    _ ≤ 3*N^2*H * (H * ∑ e ∈ D, t e) - 2*N^3 * D.card :=
      sub_le_sub (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left hD (by positivity))
    _ = ∑ e ∈ D, (3*N^2 * (H^2 * t e) - 2*N^3) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ e ∈ D, (H^2 * t e)^3 :=
      sum_le_sum fun e he ↦ tangent _ (mul_nonneg (sq_nonneg H) (ht e he))
    _ = H * (H^5 * ∑ e ∈ D, t e ^ 3) := by
      simp only [mul_pow, ← mul_sum]
      ring

variable {P H : ℝ} {a : ℤ} {B : Finset ℕ} {D : Finset (ℕ × ℕ)}

/-- Each prime counted by `certHits` supplies its own label in `D`. -/
private lemma row_count (P : ℝ) (a : ℤ) (D : Finset (ℕ × ℕ)) (d : ℕ) :
    (certHits P D (shift a d)).card ≤ (D.filter (hit P a d)).card := by
  refine card_le_card_of_injOn (fun p ↦ (p, (shift a d % (p:ℤ)).toNat)) ?_ ?_
  · intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨he, hp', ?_⟩
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _
      (Int.natCast_ne_zero.mpr (mem_pr.mp hp').1.ne_zero))).symm
  · intro p _ q _ he
    exact congrArg Prod.fst he

private def degree (P : ℝ) (a : ℤ) (B : Finset ℕ) (e : ℕ × ℕ) : ℝ :=
  ((B.filter fun i ↦ hit P a i e).card : ℝ)

private lemma incidence_lower (hH : 0 < H)
    (hHits : ∀ d ∈ B, P/H ≤ ((certHits P D (shift a d)).card:ℝ)) :
    (B.card:ℝ) * P ≤ H * ∑ e ∈ D, degree P a B e := by
  -- Sum first over the points to use the individual lower bounds.
  simp only [degree, ← sum_boole]
  rw [sum_comm, mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd ↦ ?_
  rw [sum_boole]
  exact (div_le_iff₀' hH).mp ((hHits d hd).trans (Nat.cast_le.mpr (row_count P a D d)))

private lemma cube_degree (P : ℝ) (a : ℤ) (B : Finset ℕ) (e : ℕ × ℕ) :
    degree P a B e ^ 3 = ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B,
      if hit P a i e ∧ hit P a j e ∧ hit P a k e then (1:ℝ) else 0 := by
  rw [degree, ← sum_boole, pow_succ, sq]
  simp only [sum_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  by_cases hi : hit P a i e
  · by_cases hj : hit P a j e <;> simp [hi, hj]
  · simp [hi]

/-- Exchange label and point sums, keeping the multiplicity of each triple. -/
private lemma triple_identity (P : ℝ) (a : ℤ) (B : Finset ℕ) (D : Finset (ℕ × ℕ)) :
    (∑ e ∈ D, degree P a B e ^ 3) =
      ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, common P a D i j k := by
  simp_rw [cube_degree]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_boole _ _

lemma triple_lower (hH : 0 < H) (hD : (D.card:ℝ) ≤ P*H)
    (hHits : ∀ d ∈ B, P/H ≤ ((certHits P D (shift a d)).card:ℝ)) :
    (B.card:ℝ)^3 * P ≤ H^5 * ∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, common P a D i j k := by
  rw [← triple_identity]
  exact cubic_lower (Nat.cast_nonneg _) hH hD (fun _ _ ↦ Nat.cast_nonneg _)
    (incidence_lower hH hHits)

end E970.Inc.PopAux
