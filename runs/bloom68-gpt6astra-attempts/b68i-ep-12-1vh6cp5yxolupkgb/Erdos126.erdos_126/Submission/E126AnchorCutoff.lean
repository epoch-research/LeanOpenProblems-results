import Submission.E126AnchorArithmetic

/-! The elementary `2k`-anchor height cutoff. Ordered pairs give the exponent `8k+4`. -/
namespace E126Architecture
open Finset

lemma anchor_lcm_supported {J : Type*} (A : Finset J) (hA : A.Nonempty)
    (c : J → ℕ) (S : Finset ℕ) (hc : ∀ i ∈ A, Interfaces.Supported S (c i)) :
    Interfaces.Supported S (A.lcm c) := by
  have hzero : ∀ i ∈ A, c i ≠ 0 := fun i hi ↦ (hc i hi).1
  have hL : A.lcm c ≠ 0 := Finset.lcm_ne_zero_iff.mpr hzero
  refine ⟨hL, ?_⟩
  intro p hp
  obtain ⟨i, hi, he⟩ := lcm_factorization_attained A hA c hzero p
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hL
    (Nat.dvd_of_mem_primeFactors hp)
  rw [he] at hpos
  exact (hc i hi).2 (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_factorization_pos hpos.ne', hzero i hi⟩)

lemma anchor_prod_le {J : Type*} [DecidableEq J] (A : Finset J) (hA : A.Nonempty)
    (c : J → ℕ) (S : Finset ℕ) (hc : ∀ i ∈ A, Interfaces.Supported S (c i))
    (T D : ℕ) (hT : 1 ≤ T) (hD : 1 ≤ D)
    (hbound : ∀ i ∈ A, c i ≤ T)
    (hgcd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Nat.gcd (c i) (c j) ≤ D) :
    (∏ i ∈ A, c i) ≤ T ^ S.card * D ^ (A.card * A.card) := by
  have hzero : ∀ i ∈ A, c i ≠ 0 := fun i hi ↦ (hc i hi).1
  have hL := anchor_lcm_supported A hA c S hc
  have hg : ∀ i ∈ A, ∀ j ∈ A, (if i = j then 1 else Nat.gcd (c i) (c j)) ≠ 0 := by
    intro i hi j hj
    split_ifs
    · exact one_ne_zero
    · exact (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hzero i hi))).ne'
  have hgprod : (∏ i ∈ A, ∏ j ∈ A, if i = j then 1 else Nat.gcd (c i) (c j)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ Finset.prod_ne_zero_iff.mpr (hg i hi)
  calc
    _ ≤ A.lcm c * (∏ i ∈ A, ∏ j ∈ A, if i = j then 1 else Nat.gcd (c i) (c j)) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hL.1 hgprod))
        (anchor_prod_dvd_lcm_mul_gcds A hA c hzero)
    _ ≤ T ^ S.card * (∏ i ∈ A, ∏ _j ∈ A, D) := by
      apply Nat.mul_le_mul (lcm_le_pow_support A hA c hzero S hL.2 T hT hbound)
      apply Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
      intro i hi
      apply Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
      intro j hj
      split_ifs with hij
      · exact hD
      · exact hgcd i hi j hj hij
    _ = _ := by simp [← pow_mul]

/-- Only point-to-anchor sums are assumed supported. In particular, this theorem
never asks for support of a diagonal sum. -/
theorem anchor_height_cutoff {J : Type*} [DecidableEq J]
    (A : Finset J) (b : J → ℚ) (x t : ℚ) (S : Finset ℕ) (H : ℕ)
    (hk : 1 ≤ S.card) (hcard : A.card = 2 * S.card) (hH : 2 ≤ H)
    (hx : 0 < x) (ht : 0 < t) (hb : ∀ i ∈ A, 0 < b i)
    (hinj : Set.InjOn b A) (hheight : ∀ i ∈ A, ratHeight (b i / t) ≤ H)
    (hsupport : ∀ i ∈ A, Interfaces.Supported S (Interfaces.ratioSum (x / b i))) :
    hdist x t ≤ (8 * (S.card : ℝ) + 4) * Real.log (H : ℝ) := by
  let X := ratHeight (x / t)
  let c : J → ℕ := fun i ↦ Interfaces.ratioSum (x / b i)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hX : 0 < X := lt_of_lt_of_le Nat.zero_lt_one (ratHeight_one_le _)
  have hHpos : 0 < H := by omega
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hcpos : ∀ i, 0 < c i := fun i ↦ anchor_ratioSum_pos _
  have hbound : ∀ i ∈ A, c i ≤ 2 * X * H := by
    intro i hi
    have he : x / b i = (x / t) * (b i / t)⁻¹ := by field_simp
    have hrat : ratHeight (x / b i) ≤ X * H := by
      rw [he]
      apply (ratHeight_mul_le _ _).trans
      rw [ratHeight_inv]
      exact Nat.mul_le_mul_left _ (hheight i hi)
    exact (anchor_ratioSum_bounds _).2.trans (by nlinarith)
  have hgcd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Nat.gcd (c i) (c j) ≤ H ^ 2 := by
    intro i hi j hj hij
    exact anchor_gcd_le_square hx (hb i hi) (hb j hj) ht
      (fun he ↦ hij (hinj hi hj he)) (hheight i hi) (hheight j hj)
  have hprod := anchor_prod_le A hA c S hsupport (2 * X * H) (H ^ 2)
    (by nlinarith) (by nlinarith) hbound hgcd
  have hprodpos : (0 : ℝ) < ∏ i ∈ A, (c i : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast hcpos i
  have hprodR : (∏ i ∈ A, (c i : ℝ)) ≤
      (2 * (X : ℝ) * H) ^ S.card * ((H : ℝ) ^ 2) ^ (A.card * A.card) := by
    exact_mod_cast hprod
  have hlog := Real.log_le_log hprodpos hprodR
  rw [Real.log_prod (fun i hi ↦ (by exact_mod_cast (hcpos i).ne' : (c i : ℝ) ≠ 0)),
    Real.log_mul (pow_ne_zero _ (by positivity)) (pow_ne_zero _ (by positivity)),
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) hHR.ne', Real.log_mul (by norm_num) hXR.ne'] at hlog
  have hlower : (A.card : ℝ) * Real.log (X : ℝ) ≤
      (∑ i ∈ A, Real.log (c i : ℝ)) + (A.card : ℝ) * Real.log (H : ℝ) := by
    calc
      _ = ∑ _i ∈ A, Real.log (X : ℝ) := by simp
      _ ≤ ∑ i ∈ A, (Real.log (c i : ℝ) + Real.log (H : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have htri := hdist_triangle x (b i) t (hb i hi).ne'
        rw [anchor_hdist_log, anchor_hdist_log, anchor_hdist_log] at htri
        have h₁ : Real.log (ratHeight (x / b i) : ℝ) ≤ Real.log (c i : ℝ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
            (ratHeight_one_le (x / b i))))
            (by exact_mod_cast (anchor_ratioSum_bounds (x / b i)).1)
        have h₂ : Real.log (ratHeight (b i / t) : ℝ) ≤ Real.log (H : ℝ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
            (ratHeight_one_le (b i / t)))) (by exact_mod_cast hheight i hi)
        exact htri.trans (add_le_add h₁ h₂)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hlog2 : Real.log 2 ≤ Real.log (H : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hH)
  have hkR : (0 : ℝ) < S.card := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  rw [hcard] at hlog hlower
  push_cast at hlog hlower
  rw [anchor_hdist_log]
  change Real.log (X : ℝ) ≤ _
  have hcancel : (S.card : ℝ) * Real.log (X : ℝ) ≤
      (S.card : ℝ) * ((8 * (S.card : ℝ) + 4) * Real.log (H : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hkR.le]
  exact (mul_le_mul_iff_right₀ hkR).mp hcancel

/-- Multiplicative-height form of the same cutoff. -/
theorem anchor_ratHeight_cutoff {J : Type*} [DecidableEq J]
    (A : Finset J) (b : J → ℚ) (x t : ℚ) (S : Finset ℕ) (H : ℕ)
    (hk : 1 ≤ S.card) (hcard : A.card = 2 * S.card) (hH : 2 ≤ H)
    (hx : 0 < x) (ht : 0 < t) (hb : ∀ i ∈ A, 0 < b i)
    (hinj : Set.InjOn b A) (hheight : ∀ i ∈ A, ratHeight (b i / t) ≤ H)
    (hsupport : ∀ i ∈ A, Interfaces.Supported S (Interfaces.ratioSum (x / b i))) :
    ratHeight (x / t) ≤ H ^ (8 * S.card + 4) := by
  have hlog := anchor_height_cutoff A b x t S H hk hcard hH hx ht hb hinj hheight hsupport
  rw [anchor_hdist_log] at hlog
  have hlog' : Real.log (ratHeight (x / t) : ℝ) ≤ Real.log ((H : ℝ) ^ (8 * S.card + 4)) := by
    rw [Real.log_pow]
    push_cast
    exact hlog
  have hxpos : (0 : ℝ) < ratHeight (x / t) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ratHeight_one_le (x / t)))
  have hhpos : (0 : ℝ) < (H : ℝ) ^ (8 * S.card + 4) :=
    pow_pos (by exact_mod_cast (by omega : 0 < H)) _
  have hreal := (Real.log_le_log_iff hxpos hhpos).mp hlog'
  exact_mod_cast hreal

end E126Architecture
