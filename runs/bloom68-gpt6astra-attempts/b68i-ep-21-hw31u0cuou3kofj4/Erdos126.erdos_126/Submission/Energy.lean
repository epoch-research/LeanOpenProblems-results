import Submission.EnergyKernel
import Submission.Valuation

/-! Signed-residue energy and the cardinality bound for a nonself opposite class.

The only prime-support assumption is on sums of *distinct* members. The diagonal
is estimated directly, not by the logarithmic identity for supported sums.
-/

namespace Erdos126

/-- Counting positive prime-power divisors up to any cutoff beyond the valuation. -/
lemma sum_prime_pow_dvd_indicator {p m N : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hv : padicValNat p m ≤ N) :
    (∑ r ∈ Finset.Icc 1 N, if p ^ r ∣ m then (1 : ℝ) else 0) =
      (padicValNat p m : ℝ) := by
  simp_rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hm.ne']
  rw [Finset.sum_boole]
  have hf : {r ∈ Finset.Icc 1 N | r ≤ padicValNat p m} =
      Finset.Icc 1 (padicValNat p m) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hf]
  simp

/-- The natural-log cutoff includes every prime-power divisor of `m ≤ 2H`. -/
lemma padicValNat_le_energy_cutoff {p m H : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmH : m ≤ 2 * H) : padicValNat p m ≤ Nat.log p (2 * H) := by
  apply Nat.le_log_of_pow_le hp.one_lt
  exact (Nat.le_of_dvd hm pow_padicValNat_dvd).trans hmH

/-- A prime cutoff costs at most `log (2H)`. -/
lemma energy_cutoff_log_le {p H : ℕ} (hp : p.Prime) (hH : 0 < H) :
    (Nat.log p (2 * H) : ℝ) * Real.log (p : ℝ) ≤ Real.log ((2 * H : ℕ) : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpow : ((p : ℝ) ^ Nat.log p (2 * H)) ≤ ((2 * H : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (Nat.mul_pos (by decide) hH).ne'
  have h := Real.log_le_log (pow_pos hpR _) hpow
  rwa [Real.log_pow] at h

/-- The weighted signed kernel, summed over the positive prime-power levels. -/
noncomputable def signedEnergyPair (S : Finset ℕ) (H a b : ℕ) : ℝ :=
  ∑ p ∈ S, (∑ r ∈ Finset.Icc 1 (Nat.log p (2 * H)),
    signedResidueKernel (p ^ r) a b) * Real.log (p : ℝ)

/-- Finite signed energy, with the prime and level indices outermost. -/
noncomputable def signedEnergy (C S : Finset ℕ) (H : ℕ) : ℝ :=
  ∑ p ∈ S, (∑ r ∈ Finset.Icc 1 (Nat.log p (2 * H)),
    ∑ a ∈ C, ∑ b ∈ C, signedResidueKernel (p ^ r) a b) * Real.log (p : ℝ)

/-- A finite Fubini identity for the signed energy. -/
lemma signedEnergy_eq_sum_pair (C S : Finset ℕ) (H : ℕ) :
    signedEnergy C S H = ∑ a ∈ C, ∑ b ∈ C, signedEnergyPair S H a b := by
  unfold signedEnergy signedEnergyPair
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.Icc 1 _) (t := C)]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := S)]

/-- For distinct positive bounded integers, the level sum is the difference
of the full (not truncated) valuations of their distance and their sum. -/
lemma signedResidueKernel_sum_eq_valuations {p H a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (haH : a ≤ H) (hbH : b ≤ H) (hab : a ≠ b) :
    (∑ r ∈ Finset.Icc 1 (Nat.log p (2 * H)), signedResidueKernel (p ^ r) a b) =
      (padicValNat p (Nat.dist a b) : ℝ) - (padicValNat p (a + b) : ℝ) := by
  have hd : 0 < Nat.dist a b := Nat.dist_pos_of_ne hab
  have hs : 0 < a + b := by omega
  have hdH : Nat.dist a b ≤ 2 * H := by unfold Nat.dist; omega
  have hsH : a + b ≤ 2 * H := by omega
  simp only [signedResidueKernel, Finset.sum_sub_distrib, modEq_iff_dvd_natDist]
  rw [sum_prime_pow_dvd_indicator hp hd (padicValNat_le_energy_cutoff hp hd hdH),
    sum_prime_pow_dvd_indicator hp hs (padicValNat_le_energy_cutoff hp hs hsH)]

/-- Off-diagonal signed energy is strictly negative after all the primes are
summed. No primewise sign assertion is used. -/
lemma signedEnergyPair_neg {S : Finset ℕ} {H a b : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (ha : 0 < a) (hb : 0 < b)
    (haH : a ≤ H) (hbH : b ≤ H) (hab : a ≠ b) (hs : Supported S (a + b)) :
    signedEnergyPair S H a b < 0 := by
  have hd : 0 < Nat.dist a b := Nat.dist_pos_of_ne hab
  have hspos : 0 < a + b := by omega
  have hdlt : Nat.dist a b < a + b := by unfold Nat.dist; omega
  have hlog : Real.log (Nat.dist a b : ℝ) < Real.log ((a + b : ℕ) : ℝ) := by
    apply Real.log_lt_log (by exact_mod_cast hd)
    exact_mod_cast hdlt
  have hv := sum_padicVal_log_le_log hd hS
  have hslog := log_eq_sum_padicVal hspos hs hS
  have hid : signedEnergyPair S H a b =
      (∑ p ∈ S, (padicValNat p (Nat.dist a b) : ℝ) * Real.log (p : ℝ)) -
      ∑ p ∈ S, (padicValNat p (a + b) : ℝ) * Real.log (p : ℝ) := by
    unfold signedEnergyPair
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [signedResidueKernel_sum_eq_valuations (hS p hp) ha hb haH hbH hab, sub_mul]
  rw [hid]
  linarith

/-- Weak form of the off-diagonal sign estimate, used in the energy upper bound. -/
lemma signedEnergyPair_nonpos {S : Finset ℕ} {H a b : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (ha : 0 < a) (hb : 0 < b)
    (haH : a ≤ H) (hbH : b ≤ H) (hab : a ≠ b) (hs : Supported S (a + b)) :
    signedEnergyPair S H a b ≤ 0 :=
  (signedEnergyPair_neg hS ha hb haH hbH hab hs).le

/-- The diagonal costs at most one logarithm of `2H` per allowed prime. -/
lemma signedEnergyPair_diag_le {S : Finset ℕ} {H : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hH : 0 < H) (a : ℕ) :
    signedEnergyPair S H a a ≤ (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
  unfold signedEnergyPair
  calc
    (∑ p ∈ S, (∑ r ∈ Finset.Icc 1 (Nat.log p (2 * H)),
        signedResidueKernel (p ^ r) a a) * Real.log (p : ℝ)) ≤
        ∑ p ∈ S, (Nat.log p (2 * H) : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      calc
        (∑ r ∈ Finset.Icc 1 (Nat.log p (2 * H)), signedResidueKernel (p ^ r) a a) ≤
            ∑ _r ∈ Finset.Icc 1 (Nat.log p (2 * H)), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => signedResidueKernel_le_one (p ^ r) a a
        _ = (Nat.log p (2 * H) : ℝ) := by simp
    _ ≤ ∑ _p ∈ S, Real.log ((2 * H : ℕ) : ℝ) :=
      Finset.sum_le_sum fun p hp => energy_cutoff_log_le (hS p hp) hH
    _ = (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by simp

/-- The total signed energy of a positive bounded sum-supported set is at most
its cardinality times the diagonal budget. -/
lemma signedEnergy_le {C S : Finset ℕ} {H : ℕ}
    (hpos : ∀ a ∈ C, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported C S) (hH : ∀ a ∈ C, a ≤ H) (hHpos : 0 < H) :
    signedEnergy C S H ≤
      (C.card : ℝ) * (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
  rw [signedEnergy_eq_sum_pair]
  calc
    (∑ a ∈ C, ∑ b ∈ C, signedEnergyPair S H a b) ≤
        ∑ _a ∈ C, (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        (∑ b ∈ C, signedEnergyPair S H a b) ≤
            ∑ b ∈ C, if a = b then
              (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro b hb
          by_cases hab : a = b
          · subst b
            simpa using signedEnergyPair_diag_le hS hHpos a
          · simpa only [if_neg hab] using
              signedEnergyPair_nonpos hS (hpos a ha) (hpos b hb)
                (hH a ha) (hH b hb) hab (hs a ha b hb hab)
        _ = (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by simp [ha]
    _ = (C.card : ℝ) * (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
      simp [mul_assoc]

/-- Isolating the nonnegative prime blocks gives the class lower bound for
total energy. All levels in `(v_p(2*x), e]` are included in the cutoff. -/
lemma signedEnergy_class_lower_bound {C S : Finset ℕ} {H p x e : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hp : p ∈ S) (hx : 0 < x)
    (he : p ^ e ≤ 2 * H) (hclass : ∀ a ∈ C, p ^ e ∣ x + a) :
    (C.card : ℝ) ^ 2 * ((e - padicValNat p (2 * x) : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      signedEnergy C S H := by
  have hlower := signedResidueKernel_levels_lower_bound C (hS p hp) hx
    (Nat.le_log_of_pow_le (hS p hp).one_lt he) hclass
  unfold signedEnergy
  apply (mul_le_mul_of_nonneg_right hlower (Real.log_natCast_nonneg p)).trans
  apply Finset.single_le_sum _ hp
  intro q hq
  apply mul_nonneg _ (Real.log_natCast_nonneg q)
  apply Finset.sum_nonneg
  intro r _
  exact signedResidueKernel_sum_nonneg C (pow_ne_zero _ (hS q hq).ne_zero)

/-- Signed-residue class bound, with natural truncated subtraction. In fact,
no assumption that the class is nonself at level `e` is needed for this form:
when `e ≤ v_p(2*x)` the left-hand side is zero. -/
lemma signed_residue_class_bound_truncated {A C S : Finset ℕ} {H p x e : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hH : ∀ a ∈ A, a ≤ H) (hHpos : 0 < H)
    (hCA : C ⊆ A) (hp : p ∈ S) (hx : 0 < x) (he : p ^ e ≤ 2 * H)
    (hclass : ∀ a ∈ C, p ^ e ∣ x + a) :
    (C.card : ℝ) * ((e - padicValNat p (2 * x) : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
  by_cases hC : C.Nonempty
  · have hcard : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
    have hlo := signedEnergy_class_lower_bound hS hp hx he hclass
    have hup := signedEnergy_le (fun a ha => hpos a (hCA ha)) hS
      (hs.mono hCA) (fun a ha => hH a (hCA ha)) hHpos
    have h := hlo.trans hup
    apply (mul_le_mul_iff_right₀ hcard).mp
    convert h using 1 <;> ring
  · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    rw [hCe]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-- The requested nonself signed-residue class bound. The exact `2*x`
correction handles self-opposite residues at the prime `2`. -/
lemma signed_residue_class_bound {A C S : Finset ℕ} {H p x e : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hH : ∀ a ∈ A, a ≤ H) (hHpos : 0 < H)
    (hCA : C ⊆ A) (hp : p ∈ S) (hx : 0 < x) (he : p ^ e ≤ 2 * H)
    (_hte : padicValNat p (2 * x) < e) (hclass : ∀ a ∈ C, p ^ e ∣ x + a) :
    (C.card : ℝ) * ((e - padicValNat p (2 * x) : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) :=
  signed_residue_class_bound_truncated hpos hS hs hH hHpos hCA hp hx he hclass

/-- The same bound with an explicit valuation variable and subtraction in the
reals, matching the usual mathematical statement. -/
lemma signed_residue_class_bound_real {A C S : Finset ℕ} {H p x e t : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hH : ∀ a ∈ A, a ≤ H) (hHpos : 0 < H)
    (hCA : C ⊆ A) (hp : p ∈ S) (hx : 0 < x) (he : p ^ e ≤ 2 * H)
    (ht : t = padicValNat p (2 * x)) (hte : t < e)
    (hclass : ∀ a ∈ C, p ^ e ∣ x + a) :
    (C.card : ℝ) * ((e : ℝ) - (t : ℝ)) * Real.log (p : ℝ) ≤
      (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
  subst t
  simpa only [Nat.cast_sub hte.le] using
    signed_residue_class_bound hpos hS hs hH hHpos hCA hp hx he hte hclass

end Erdos126
