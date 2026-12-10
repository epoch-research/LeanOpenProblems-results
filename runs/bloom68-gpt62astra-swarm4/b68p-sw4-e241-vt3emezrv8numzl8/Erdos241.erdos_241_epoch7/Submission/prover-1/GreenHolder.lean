import FormalConjecturesUtil

/-!
# A fourth-moment lower bound from a cosine minorant

Centering the angles at the midpoint of `[0,N]` puts them on the half-circle
where the minorant applies. At each frequency this only rotates the Fourier
sum, so its norm is unchanged.
-/

namespace Erdos241.Green

/-- Norm of the unnormalized, positive-sign Fourier sum at frequency `j`. -/
noncomputable def packetMass (A : Finset ℕ) (K : ℕ) (j : ℕ) : ℝ :=
  ‖∑ a ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (j : ℂ) / (K : ℂ))‖

private noncomputable def centeredAngle (N K a : ℕ) : ℝ :=
  2 * Real.pi * ((a : ℝ) - (N : ℝ) / 2) / K

private lemma abs_centeredAngle_le {N K a : ℕ} (ha : a ≤ N) (hNK : 2 * N ≤ K) (hK : 0 < K) :
    |centeredAngle N K a| ≤ Real.pi / 2 := by
  have ha' : (a : ℝ) ≤ N := by exact_mod_cast ha
  have hNK' : 2 * (N : ℝ) ≤ K := by exact_mod_cast hNK
  have hmid : |(a : ℝ) - N / 2| ≤ N / 2 :=
    abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a], by linarith⟩
  rw [centeredAngle, abs_div, abs_of_nonneg (Nat.cast_nonneg K : 0 ≤ (K : ℝ)),
    div_le_iff₀ (by exact_mod_cast hK), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ 2 * Real.pi * ((N : ℝ) / 2) := mul_le_mul_of_nonneg_left hmid (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hNK' Real.pi_pos.le]

private lemma abs_sum_cos_le_packetMass (A : Finset ℕ) (N K j : ℕ) :
    |∑ a ∈ A, Real.cos (j * centeredAngle N K a)| ≤ packetMass A K j := by
  let t : ℝ := -(Real.pi * N * j / K)
  let z (a : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (j : ℂ) / (K : ℂ))
  have hrot (a : ℕ) : (Complex.exp ((t : ℂ) * Complex.I) * z a).re =
      Real.cos (j * centeredAngle N K a) := by
    dsimp only [z]
    rw [← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    dsimp only [t, centeredAngle]
    push_cast
    ring
  calc
    _ = |(Complex.exp ((t : ℂ) * Complex.I) * ∑ a ∈ A, z a).re| := by
      simp only [Finset.mul_sum, Complex.re_sum, hrot]
    _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) * ∑ a ∈ A, z a‖ := Complex.abs_re_le_norm _
    _ = packetMass A K j := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl

private lemma card_le_weighted_packetMass {S A : Finset ℕ} {w : ℕ → ℝ} {N K : ℕ}
    (hcos : ∀ θ : ℝ, |θ| ≤ Real.pi / 2 → 1 ≤ ∑ j ∈ S, w j * Real.cos (j * θ))
    (hNK : 2 * N ≤ K) (hK : 0 < K) (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ ∑ j ∈ S, |w j| * packetMass A K j := by
  calc
    (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ A, ∑ j ∈ S, w j * Real.cos (j * centeredAngle N K a) :=
      Finset.sum_le_sum fun a ha ↦ hcos _ (abs_centeredAngle_le (Finset.mem_Icc.mp (hA ha)).2 hNK hK)
    _ = ∑ j ∈ S, w j * ∑ a ∈ A, Real.cos (j * centeredAngle N K a) := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sum_cos_le_packetMass A N K j) (abs_nonneg _))

/-- A cosine minorant on the closed half-circle with cubed `4/3`-power sum
at most `C` gives a lower bound on the packet's fourth moment. -/
theorem packetMass_fourth_lower (S : Finset ℕ) (w : ℕ → ℝ) {C : ℝ}
    (_hS : ∀ j ∈ S, 0 < j)
    (hcos : ∀ θ : ℝ, |θ| ≤ Real.pi / 2 → 1 ≤ ∑ j ∈ S, w j * Real.cos (j * θ))
    (hw : (∑ j ∈ S, |w j| ^ (4 / 3 : ℝ)) ^ 3 ≤ C) (_hC : 0 ≤ C)
    {N K : ℕ} (hNK : 2 * N ≤ K) (hK : 0 < K) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ^ 4 ≤ C * ∑ j ∈ S, packetMass A K j ^ 4 := by
  let W := ∑ j ∈ S, |w j| ^ (4 / 3 : ℝ)
  let M := ∑ j ∈ S, packetMass A K j ^ 4
  have hm (j : ℕ) : 0 ≤ packetMass A K j := norm_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg (w j)) _
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ pow_nonneg (hm j) _
  have hpq : Real.HolderConjugate (4 / 3) 4 := by norm_num [Real.holderConjugate_iff]
  have h : (A.card : ℝ) ≤ W ^ (3 / 4 : ℝ) * M ^ (1 / 4 : ℝ) := by
    apply (card_le_weighted_packetMass hcos hNK hK hA).trans
    simpa only [W, M, show (1 / (4 / 3) : ℝ) = 3 / 4 by norm_num, Real.rpow_ofNat] using
      Real.inner_le_Lp_mul_Lq_of_nonneg S hpq (fun j _ ↦ abs_nonneg (w j)) (fun j _ ↦ hm j)
  calc
    (A.card : ℝ) ^ 4 ≤ (W ^ (3 / 4 : ℝ) * M ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h 4
    _ = W ^ 3 * M := by
      rw [mul_pow, ← Real.rpow_mul_natCast hW, ← Real.rpow_mul_natCast hM]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right hw hM

end Erdos241.Green
