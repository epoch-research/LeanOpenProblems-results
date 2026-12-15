import Submission.Balance

/-!
# Centered products of congruence tests

The probability of a collision under the uniform law on the *occupied*
residues modulo `p` is `1 / s`, not `1 / p`. Subtract this quantity
before taking products over primes. The resulting quadratic forms are
nonnegative. This allows us to keep all of them in the expansion of a
Ramanujan sum, rather than just retaining the term at the empty set.
-/

namespace Erdos431
open Finset
noncomputable section

def hit (u v p : ℕ) : ℝ := if (u : ZMod p) = v then 1 else 0

def invOcc (U : Finset ℕ) (p : ℕ) : ℝ := 1 / #(residues U p)

def centered (U : Finset ℕ) (u v p : ℕ) : ℝ := hit u v p - invOcc U p

/-- Products over any chosen subset `D` of the sieving moduli. -/
def corr (U : Finset ℕ) (f : ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, f u * f v * ∏ p ∈ D, centered U u v p

variable {U : Finset ℕ}

@[simp] theorem corr_empty (U : Finset ℕ) (f : ℕ → ℝ) :
    corr U f ∅ = (∑ u ∈ U, f u)^2 := by
  simp only [corr, prod_empty, mul_one, sq, sum_mul, mul_sum]
  exact sum_comm

private def contrast (U : Finset ℕ) {p : ℕ} (x : ZMod p) (u : ℕ) : ℝ :=
  (if (u : ZMod p) = x then 1 else 0) - invOcc U p

private theorem gram {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) (p : ℕ) :
    ∑ x ∈ residues U p, contrast U x u * contrast U x v = centered U u v p := by
  have h1 : (u : ZMod p) ∈ residues U p := mem_image_of_mem (fun n : ℕ ↦ (n : ZMod p)) hu
  have h2 : (v : ZMod p) ∈ residues U p := mem_image_of_mem (fun n : ℕ ↦ (n : ZMod p)) hv
  have hp : (#(residues U p) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (residues_pos ⟨u, hu⟩ p)).ne'
  have h3 : (#(residues U p) : ℝ) * invOcc U p = 1 := by unfold invOcc; field_simp
  simp only [contrast, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, sum_const,
    nsmul_eq_mul, zero_mul, mul_zero, one_mul, mul_one, sum_ite_eq, h1, h2, if_true,
    ← mul_assoc, h3, centered, hit]
  ring

/-- Positive semidefiniteness after centering at the occupied residues. -/
theorem corr_nonneg (U : Finset ℕ) (f : ℕ → ℝ) (D : Finset ℕ) : 0 ≤ corr U f D := by
  induction D using Finset.induction_on generalizing f with
  | empty => rw [corr_empty]; exact sq_nonneg _
  | @insert p D hp ih =>
    let g (x : ZMod p) (u : ℕ) := f u * contrast U x u
    suffices corr U f (insert p D) = ∑ x ∈ residues U p, corr U (g x) D by
      rw [this]; exact sum_nonneg fun x _ ↦ ih _
    unfold corr
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u hu ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun v hv ↦ ?_
    rw [prod_insert hp, ← gram hu hv p, sum_mul, mul_sum]
    exact sum_congr rfl fun x _ ↦ by dsimp [g]; ring

def biasFactor (U : Finset ℕ) (p : ℕ) : ℝ := p * invOcc U p - 1

theorem biasFactor_nonneg (hu : U.Nonempty) {p : ℕ} (hp : p.Prime) :
    0 ≤ biasFactor U p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h : #(residues U p) ≤ p := (card_le_univ _).trans (ZMod.card p).le
  unfold biasFactor invOcc
  rw [sub_nonneg, ← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (residues_pos hu p))]
  exact_mod_cast h

/-- The quadratic form with Ramanujan sums at squarefree denominators. -/
def ramForm (U : Finset ℕ) (f : ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, f u * f v * ∏ p ∈ D, ((p : ℝ) * hit u v p - 1)

/-- Coefficients in the expansion over centered products. -/
def gain (U : Finset ℕ) (D J : Finset ℕ) : ℝ :=
  (∏ p ∈ J, (p : ℝ)) * ∏ p ∈ D \ J, biasFactor U p

theorem gain_nonneg (hu : U.Nonempty) {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (J : Finset ℕ) :
    0 ≤ gain U D J :=
  mul_nonneg (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (prod_nonneg fun _ hp ↦ biasFactor_nonneg hu (hD _ (mem_sdiff.mp hp).1))

theorem ramForm_expand (U : Finset ℕ) (f : ℕ → ℝ) (D : Finset ℕ) :
    ramForm U f D = ∑ J ∈ D.powerset, corr U f J * gain U D J := by
  unfold ramForm corr gain
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  have h (p : ℕ) : (p : ℝ) * hit u v p - 1 =
      (p : ℝ) * centered U u v p + biasFactor U p := by
    unfold biasFactor centered; ring
  simp only [h, prod_add, mul_sum, prod_mul_distrib]
  exact sum_congr rfl fun J _ ↦ by ring

/-- Total gain for a centered product from *all* tested denominators containing it. -/
def totalGain (U : Finset ℕ) (F : Finset (Finset ℕ)) (J : Finset ℕ) : ℝ :=
  ∑ D ∈ F, if J ⊆ D then gain U D J else 0

/-- Amplify many centered products simultaneously. -/
theorem corr_amp (hu : U.Nonempty) (F : Finset (Finset ℕ))
    (hF : ∀ D ∈ F, ∀ p ∈ D, p.Prime) (f : ℕ → ℝ) (W : Finset (Finset ℕ)) :
    ∑ J ∈ W, corr U f J * totalGain U F J ≤ ∑ D ∈ F, ramForm U f D := by
  simp only [totalGain, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun D hD ↦ ?_
  rw [ramForm_expand, ← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun J hJ ↦ mem_powerset.mpr (mem_filter.mp hJ).2) ?_
  exact fun J _ _ ↦ mul_nonneg (corr_nonneg _ _ _) (gain_nonneg hu (hF D hD) J)

end
end Erdos431
