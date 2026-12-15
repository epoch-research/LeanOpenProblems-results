import Submission.MetricPacking

/-!
# Main Polynomial Cardinality Bound and Proof of Erdős Problem 126

This file completes the proof of Erdős Problem 126 by establishing:
1. Discrete harmonic summation bound (`discrete_harmonic_min_sum`)
2. Case 1 (`small_D_bound`): when $D \le 32 k \log 2$, dyadic partitioning + PSD kernel gives $|A^+| \le 1089 k^3$
3. Case 2 (`large_D_bound`): when $D > 32 k \log 2$, leave-one-prime-out half-cluster PSD bound +
   summation over all primes and levels gives $|B| \le 8402 k^4$, hence $|A^+| \le 16804 k^5$
4. Main finitary bound (`main_card_bound`): for $|A| \ge 3$, $|A| \le 16805 k^5$
5. Asymptotic limit (`erdos_126_proof`): $f(n) / \log n \to \infty$ as $n \to \infty$.
-/

namespace Erdos126Proof

open Finset BigOperators Filter

/- ### Section 1: Discrete Harmonic Sum Bounds -/

lemma inv_le_log_sub_log_pred {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) / (r : ℝ) ≤ Real.log (r : ℝ) - Real.log ((r - 1 : ℕ) : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr_pos)
  rw [Real.log_div (ne_of_gt hr1_pos) (ne_of_gt hr_pos)] at h1
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at h1
  have hdiv : ((r : ℝ) - 1) / (r : ℝ) - 1 = -((1 : ℝ) / (r : ℝ)) := by
    field_simp [ne_of_gt hr_pos]
    ring
  rw [hdiv] at h1
  rw [hcast]
  linarith

lemma sum_inv_Icc_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (r : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases hna : n + 1 = a
    · subst hna
      simp
    · have han : a ≤ n := by omega
      have hIcc : Finset.Icc (a + 1) (n + 1) = insert (n + 1) (Finset.Icc (a + 1) n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc (a + 1) n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep := inv_le_log_sub_log_pred (r := n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      have hih := ih han
      linarith

lemma sum_inv_Icc_one_le {R : ℕ} (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (R : ℝ) := by
  have hIcc : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 R := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  have hrest := sum_inv_Icc_le_log_div (a := 1) (b := R) (le_refl 1) hR
  simp only [Nat.cast_one, div_one, Real.log_one, sub_zero] at hrest ⊢
  linarith

lemma discrete_harmonic_min_sum {D logp : ℝ} {k m : ℕ}
    (hD : 0 < D) (hlogp : 0 < logp) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 1 (Nat.floor (D / logp)),
      min ((m : ℝ) * logp) ((k : ℝ) * D / (r : ℝ)) ≤
      (k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)) := by
  set R := Nat.floor (D / logp)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) / (k : ℝ) + 1 := by
    have : 0 ≤ 2 * (m : ℝ) / (k : ℝ) := by positivity
    linarith
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) / (k : ℝ) + 1) := Real.log_nonneg harg_ge1
  by_cases hR0 : R = 0
  · rw [hR0]
    simp only [show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty]
    positivity
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    have hR_le : (R : ℝ) ≤ D / logp := Nat.floor_le (le_of_lt (div_pos hD hlogp))
    set x : ℝ := (k : ℝ) * D / ((m : ℝ) * logp)
    have hx_pos : 0 < x := by positivity
    set r0 := Nat.floor x
    by_cases hr0 : r0 = 0
    · -- Subcase 1: x < 1, so R ≤ D / logp < m / k
      have hx_lt1 : x < 1 := by
        by_contra h
        have h1 : ((1 : ℕ) : ℝ) ≤ x := by simp; linarith
        have : 1 ≤ r0 := Nat.le_floor h1
        omega
      have hR_lt : (R : ℝ) < (m : ℝ) / (k : ℝ) := by
        have h1 : (k : ℝ) * D < (m : ℝ) * logp := (div_lt_one (by positivity)).mp hx_lt1
        have h2 : D / logp < (m : ℝ) / (k : ℝ) := by
          rw [div_lt_div_iff₀ hlogp hk_pos]
          linarith
        linarith
      calc ∑ r ∈ Finset.Icc 1 R, min ((m : ℝ) * logp) ((k : ℝ) * D / (r : ℝ))
          ≤ ∑ r ∈ Finset.Icc 1 R, ((k : ℝ) * D / (r : ℝ)) :=
            Finset.sum_le_sum (fun _ _ => min_le_right _ _)
        _ = (k : ℝ) * D * ∑ r ∈ Finset.Icc 1 R, (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro r _
            ring
        _ ≤ (k : ℝ) * D * (1 + Real.log (R : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_one_le hR1) (by positivity)
        _ ≤ (k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
            have hle_arg : (R : ℝ) ≤ 2 * (m : ℝ) / (k : ℝ) + 1 := by
              have h1 : 0 < (m : ℝ) / (k : ℝ) := div_pos hm_pos hk_pos
              have h2 : 2 * (m : ℝ) / (k : ℝ) = 2 * ((m : ℝ) / (k : ℝ)) := by ring
              linarith
            linarith [Real.log_le_log hR_pos hle_arg]
    · -- Subcase 2: r0 ≥ 1
      have hr0_ge1 : 1 ≤ r0 := Nat.pos_of_ne_zero hr0
      have hr0_pos : (0 : ℝ) < (r0 : ℝ) := Nat.cast_pos.mpr hr0_ge1
      have hr0_le_x : (r0 : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
      have hx_lt_2r0 : x < 2 * (r0 : ℝ) := by
        have hlt := Nat.lt_floor_add_one x
        have : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0_ge1
        linarith
      by_cases hR_le_r0 : R ≤ r0
      · calc ∑ r ∈ Finset.Icc 1 R, min ((m : ℝ) * logp) ((k : ℝ) * D / (r : ℝ))
            ≤ ∑ _r ∈ Finset.Icc 1 R, ((m : ℝ) * logp) :=
              Finset.sum_le_sum (fun _ _ => min_le_left _ _)
          _ = (R : ℝ) * ((m : ℝ) * logp) := by
              simp [Nat.card_Icc]
          _ ≤ (r0 : ℝ) * ((m : ℝ) * logp) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hR_le_r0) (by positivity)
          _ ≤ x * ((m : ℝ) * logp) :=
              mul_le_mul_of_nonneg_right hr0_le_x (by positivity)
          _ = (k : ℝ) * D := by
              unfold x
              field_simp [ne_of_gt hm_pos, ne_of_gt hlogp]
          _ ≤ (k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)) := by
              have hkD_nn : 0 ≤ (k : ℝ) * D := by positivity
              nlinarith
      · have hr0_lt_R : r0 < R := Nat.lt_of_not_ge hR_le_r0
        have hsplit : Finset.Icc 1 R = Finset.Icc 1 r0 ∪ Finset.Icc (r0 + 1) R := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.Icc 1 r0) (Finset.Icc (r0 + 1) R) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          simp only [Finset.mem_Icc] at hr1 hr2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have hpart1 : ∑ r ∈ Finset.Icc 1 r0, min ((m : ℝ) * logp) ((k : ℝ) * D / (r : ℝ)) ≤ (k : ℝ) * D := by
          calc ∑ r ∈ Finset.Icc 1 r0, min ((m : ℝ) * logp) ((k : ℝ) * D / (r : ℝ))
              ≤ ∑ _r ∈ Finset.Icc 1 r0, ((m : ℝ) * logp) :=
                Finset.sum_le_sum (fun _ _ => min_le_left _ _)
            _ = (r0 : ℝ) * ((m : ℝ) * logp) := by simp [Nat.card_Icc]
            _ ≤ x * ((m : ℝ) * logp) := mul_le_mul_of_nonneg_right hr0_le_x (by positivity)
            _ = (k : ℝ) * D := by
                unfold x
                field_simp [ne_of_gt hm_pos, ne_of_gt hlogp]
        have hpart2 : ∑ r ∈ Finset.Icc (r0 + 1) R, min ((m : ℝ) * logp) ((k : ℝ) * D / (r : ℝ)) ≤
            (k : ℝ) * D * Real.log (2 * (m : ℝ) / (k : ℝ) + 1) := by
          have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
          have hdiv_le : (R : ℝ) / (r0 : ℝ) ≤ 2 * (m : ℝ) / (k : ℝ) + 1 := by
            have h1 : (R : ℝ) / (r0 : ℝ) ≤ (D / logp) / (x / 2) := by
              apply div_le_div₀ (by positivity) hR_le (by positivity) (by linarith)
            have h2 : (D / logp) / (x / 2) = 2 * (m : ℝ) / (k : ℝ) := by
              unfold x
              field_simp [ne_of_gt hD, ne_of_gt hlogp, ne_of_gt hk_pos, ne_of_gt hm_pos]
            linarith
          calc ∑ r ∈ Finset.Icc (r0 + 1) R, min ((m : ℝ) * logp) ((k : ℝ) * D / (r : ℝ))
              ≤ ∑ r ∈ Finset.Icc (r0 + 1) R, ((k : ℝ) * D / (r : ℝ)) :=
                Finset.sum_le_sum (fun _ _ => min_le_right _ _)
            _ = (k : ℝ) * D * ∑ r ∈ Finset.Icc (r0 + 1) R, (1 : ℝ) / (r : ℝ) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro r _
                ring
            _ ≤ (k : ℝ) * D * (Real.log (R : ℝ) - Real.log (r0 : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_div hr0_ge1 (le_of_lt hr0_lt_R)) (by positivity)
            _ = (k : ℝ) * D * Real.log ((R : ℝ) / (r0 : ℝ)) := by
                rw [Real.log_div (ne_of_gt hR_pos) (ne_of_gt hr0_pos)]
            _ ≤ (k : ℝ) * D * Real.log (2 * (m : ℝ) / (k : ℝ) + 1) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact Real.log_le_log (div_pos hR_pos hr0_pos) hdiv_le
        linarith

/- ### Section 2: General PSD Kernel Sum Evaluation on Subsets -/

/-- For any subset `H ⊆ Apos` and any subset of primes `T ⊆ S`, summing the fiber kernels
over `q ∈ T` and `s ∈ Icc 1 ⌊D / log q⌋` yields a nonnegative quantity equal to
`|H| * ∑_{q∈T} R_q log q + ∑_{a≠b∈H} ∑_{q∈T} ε_q(a) ε_q(b) u_q(a,b) log q`. -/
lemma psd_prime_sum_nonneg {H Apos S T : Finset ℕ} {D : ℝ}
    (hHA : H ⊆ Apos) (hTS : T ⊆ S)
    (hApos : ∀ a ∈ Apos, 0 < a)
    (hSp : ∀ p ∈ S, p.Prime)
    (hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD_pos : 0 < D)
    (hD_le : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → sVal a b ≤ D) :
    0 ≤ (H.card : ℝ) * ((T.card : ℝ) * D) +
      ∑ a ∈ H, ∑ b ∈ H.erase a,
        ∑ q ∈ T, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) := by
  let R : ℕ → ℕ := fun q => Nat.floor (D / Real.log (q : ℝ))
  have hnonneg :
      0 ≤ ∑ q ∈ T, Real.log (q : ℝ) *
            ∑ s ∈ Finset.Icc 1 (R q),
              ∑ a ∈ H, ∑ b ∈ H,
                (if phiMap q s a = phiMap q s b then (epsSign q a : ℝ) * (epsSign q b : ℝ) else 0) := by
    apply Finset.sum_nonneg
    intro q hq
    apply mul_nonneg
    · exact Real.log_nonneg (by exact_mod_cast le_of_lt (hSp q (hTS hq)).one_lt)
    · apply Finset.sum_nonneg
      intro s _
      exact fiber_kernel_nonneg H (phiMap q s) (fun a => (epsSign q a : ℝ))
  have hsplit_inner : ∀ q ∈ T,
      Real.log (q : ℝ) *
        ∑ s ∈ Finset.Icc 1 (R q),
          ∑ a ∈ H, ∑ b ∈ H,
            (if phiMap q s a = phiMap q s b then (epsSign q a : ℝ) * (epsSign q b : ℝ) else 0) =
      (H.card : ℝ) * ((R q : ℝ) * Real.log (q : ℝ)) +
      ∑ a ∈ H, ∑ b ∈ H.erase a,
        (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) := by
    intro q hq
    have hq_S : q ∈ S := hTS hq
    have hq_prime : q.Prime := hSp q hq_S
    have hswap :
        ∑ s ∈ Finset.Icc 1 (R q),
          ∑ a ∈ H, ∑ b ∈ H,
            (if phiMap q s a = phiMap q s b then (epsSign q a : ℝ) * (epsSign q b : ℝ) else 0) =
        ∑ a ∈ H, ∑ b ∈ H,
          ∑ s ∈ Finset.Icc 1 (R q),
            (if phiMap q s a = phiMap q s b then (epsSign q a : ℝ) * (epsSign q b : ℝ) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    rw [hswap]
    have hdiag_off :
        ∑ a ∈ H, ∑ b ∈ H,
          ∑ s ∈ Finset.Icc 1 (R q),
            (if phiMap q s a = phiMap q s b then (epsSign q a : ℝ) * (epsSign q b : ℝ) else 0) =
        (H.card : ℝ) * (R q : ℝ) +
        ∑ a ∈ H, ∑ b ∈ H.erase a,
          (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) := by
      have h1 : ∀ a ∈ H,
          ∑ b ∈ H, ∑ s ∈ Finset.Icc 1 (R q),
            (if phiMap q s a = phiMap q s b then (epsSign q a : ℝ) * (epsSign q b : ℝ) else 0) =
          (R q : ℝ) +
          ∑ b ∈ H.erase a,
            (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) := by
        intro a ha
        rw [← Finset.add_sum_erase _ _ ha]
        congr 1
        · simp [epsSign_sq, Nat.card_Icc]
        · apply Finset.sum_congr rfl
          intro b hb
          have hbH : b ∈ H := Finset.mem_of_mem_erase hb
          have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
          have hR_ge : uVal q a b ≤ R q :=
            uVal_le_floor_div_log hq_S hSp (hApos a (hHA ha)) (hApos b (hHA hbH)) hab
              (hSmooth a (hHA ha) b (hHA hbH) hab) (hD_le a (hHA ha) b (hHA hbH) hab)
          rw [uVal_eq_sum_phiMap hq_prime (hApos a (hHA ha)) (hApos b (hHA hbH)) hab hR_ge]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      simp
    rw [hdiag_off, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib] at hnonneg
  have hdiag_le : ∑ q ∈ T, (H.card : ℝ) * ((R q : ℝ) * Real.log (q : ℝ)) ≤
      (H.card : ℝ) * ((T.card : ℝ) * D) := by
    calc ∑ q ∈ T, (H.card : ℝ) * ((R q : ℝ) * Real.log (q : ℝ))
        ≤ ∑ _q ∈ T, (H.card : ℝ) * D := by
          apply Finset.sum_le_sum
          intro q hq
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (hSp q (hTS hq)).one_lt)
          have hfl : (R q : ℝ) ≤ D / Real.log (q : ℝ) := Nat.floor_le (le_of_lt (div_pos hD_pos hlogq))
          exact (le_div_iff₀ hlogq).mp hfl
      _ = (T.card : ℝ) * ((H.card : ℝ) * D) := by simp
      _ = (H.card : ℝ) * ((T.card : ℝ) * D) := by ring
  have hcomm :
      ∑ q ∈ T, ∑ a ∈ H, ∑ b ∈ H.erase a,
        (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) =
      ∑ a ∈ H, ∑ b ∈ H.erase a,
        ∑ q ∈ T, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  rw [hcomm] at hnonneg
  linarith

/- ### Section 3: Case 1 (Small Diameter $D \le 32 k \log 2$) -/

lemma dyadic_interval_card_le {I Apos S : Finset ℕ} {D : ℝ} {X : ℕ}
    (hIA : I ⊆ Apos)
    (hI_range : ∀ a ∈ I, X ≤ a ∧ a < 2 * X)
    (hApos : ∀ a ∈ Apos, 0 < a)
    (hSp : ∀ p ∈ S, p.Prime)
    (hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD_pos : 0 < D)
    (hD_le : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → sVal a b ≤ D) :
    (I.card : ℝ) ≤ 1 + (S.card : ℝ) * D / Real.log 2 := by
  by_cases hI0 : I.card = 0
  · rw [hI0, Nat.cast_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ (S.card : ℝ) * D / Real.log 2 := by positivity
    linarith
  · have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
    have hpsd := psd_prime_sum_nonneg hIA (Finset.Subset.refl S) hApos hSp hSmooth hD_pos hD_le
    have hoff_le :
        ∑ a ∈ I, ∑ b ∈ I.erase a,
          ∑ q ∈ S, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) ≤
        -((I.card : ℝ) * ((I.card : ℝ) - 1) * Real.log 2) := by
      have hterm : ∀ a ∈ I, ∀ b ∈ I.erase a,
          ∑ q ∈ S, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) ≤
          -Real.log 2 := by
        intro a ha b hb
        have hbI : b ∈ I := Finset.mem_of_mem_erase hb
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        rw [← dVal_sub_sVal_eq_sum_eps_uVal hSp (hApos a (hIA ha)) (hApos b (hIA hbI)) hab
          (hSmooth a (hIA ha) b (hIA hbI) hab)]
        have hgap := sVal_sub_dVal_ge_log_ratio (hApos a (hIA ha)) (hApos b (hIA hbI)) hab hSp
        have ha_rng := hI_range a ha
        have hb_rng := hI_range b hbI
        have hd_pos : 0 < Int.natAbs ((a : ℤ) - (b : ℤ)) :=
          Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
        have hd_lt : Int.natAbs ((a : ℤ) - (b : ℤ)) < X := by
          zify
          cases le_or_gt (a : ℤ) (b : ℤ) with
          | inl h => rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
          | inr h => rw [abs_of_pos (sub_pos.mpr h)]; omega
        have hsum_gt : 2 * X < a + b := by omega
        have hratio : (2 : ℝ) < ((a + b : ℕ) : ℝ) / (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ) := by
          rw [lt_div_iff₀ (by exact_mod_cast hd_pos)]
          have : 2 * Int.natAbs ((a : ℤ) - (b : ℤ)) < a + b := by omega
          exact_mod_cast this
        have hlog_gt : Real.log 2 < Real.log (((a + b : ℕ) : ℝ) / (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℝ)) :=
          Real.log_lt_log (by norm_num) hratio
        linarith
      calc ∑ a ∈ I, ∑ b ∈ I.erase a,
              ∑ q ∈ S, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ)
          ≤ ∑ a ∈ I, ∑ _b ∈ I.erase a, (-Real.log 2) :=
            Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hterm a ha b hb))
        _ = ∑ a ∈ I, (((I.erase a).card : ℝ) * (-Real.log 2)) := by simp
        _ = ∑ _a ∈ I, (((I.card : ℝ) - 1) * (-Real.log 2)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), Nat.cast_one]
        _ = -((I.card : ℝ) * ((I.card : ℝ) - 1) * Real.log 2) := by
            simp; ring
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcomb : (I.card : ℝ) * (((I.card : ℝ) - 1) * Real.log 2) ≤ (I.card : ℝ) * ((S.card : ℝ) * D) := by
      linarith
    have hdiv := le_of_mul_le_mul_left hcomb hI_pos
    have hle : (I.card : ℝ) - 1 ≤ (S.card : ℝ) * D / Real.log 2 := (le_div_iff₀ hlog2).mpr hdiv
    linarith

lemma small_D_bound {Apos S : Finset ℕ} {D : ℝ}
    (hApos : ∀ a ∈ Apos, 0 < a)
    (hApos_ne : Apos.Nonempty)
    (hSp : ∀ p ∈ S, p.Prime)
    (hSk : 1 ≤ S.card)
    (hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD_pos : 0 < D)
    (hD_le : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → sVal a b ≤ D)
    (hD_small : D ≤ 32 * (S.card : ℝ) * Real.log 2) :
    Apos.card ≤ 1089 * S.card ^ 3 := by
  set amin := Apos.min' hApos_ne
  have hamin_mem : amin ∈ Apos := Finset.min'_mem Apos hApos_ne
  have hamin_pos : 0 < amin := hApos amin hamin_mem
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set J := Nat.floor (D / Real.log 2) + 1
  -- Every a ∈ Apos satisfies amin ≤ a < 2 ^ J * amin
  have ha_lt : ∀ a ∈ Apos, a < 2 ^ J * amin := by
    intro a ha
    have hge : amin ≤ a := Finset.min'_le Apos a ha
    by_cases heq : a = amin
    · subst heq
      have h2J : 1 < 2 ^ J := Nat.one_lt_pow (by omega) (by norm_num)
      nlinarith
    · have hs : sVal a amin ≤ D := hD_le a ha amin hamin_mem heq
      have hgcd_le : Nat.gcd a amin ≤ amin := Nat.gcd_le_right a hamin_pos
      have hratio_lt : (a : ℝ) / (amin : ℝ) < ((a + amin : ℕ) : ℝ) / ((Nat.gcd a amin : ℕ) : ℝ) := by
        have h1 : (a : ℝ) / (amin : ℝ) < ((a + amin : ℕ) : ℝ) / (amin : ℝ) := by
          apply div_lt_div_of_pos_right _ (by exact_mod_cast hamin_pos)
          have : a < a + amin := by omega
          exact_mod_cast this
        have h2 : ((a + amin : ℕ) : ℝ) / (amin : ℝ) ≤ ((a + amin : ℕ) : ℝ) / ((Nat.gcd a amin : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity)
            (by exact_mod_cast Nat.gcd_pos_of_pos_right a hamin_pos)
            (by exact_mod_cast hgcd_le)
        linarith
      have hlog_lt : Real.log ((a : ℝ) / (amin : ℝ)) < D := by
        have hpos_div : (0 : ℝ) < (a : ℝ) / (amin : ℝ) :=
          div_pos (Nat.cast_pos.mpr (hApos a ha)) (Nat.cast_pos.mpr hamin_pos)
        calc Real.log ((a : ℝ) / (amin : ℝ))
            < sVal a amin := Real.log_lt_log hpos_div hratio_lt
          _ ≤ D := hs
      have hD_lt : D < (J : ℝ) * Real.log 2 := by
        have hlt := Nat.lt_floor_add_one (D / Real.log 2)
        have hJ_cast : (J : ℝ) = (Nat.floor (D / Real.log 2) : ℝ) + 1 := by simp [J]
        rw [hJ_cast]
        exact (div_lt_iff₀ hlog2).mp hlt
      have hlog2J : (J : ℝ) * Real.log 2 = Real.log (((2 ^ J : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Real.log_pow]; norm_num
      have hdiv_lt : (a : ℝ) / (amin : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
        have hpos_div : (0 : ℝ) < (a : ℝ) / (amin : ℝ) :=
          div_pos (Nat.cast_pos.mpr (hApos a ha)) (Nat.cast_pos.mpr hamin_pos)
        have hlt : Real.log ((a : ℝ) / (amin : ℝ)) < Real.log (((2 ^ J : ℕ) : ℝ)) := by linarith
        exact (Real.log_lt_log_iff hpos_div (by positivity)).mp hlt
      have hmul_lt : (a : ℝ) < ((2 ^ J * amin : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact (div_lt_iff₀ (by exact_mod_cast hamin_pos)).mp hdiv_lt
      exact_mod_cast hmul_lt
  -- Partition Apos into J dyadic intervals
  have hcover : Apos ⊆ (Finset.range J).biUnion
      (fun j => Apos.filter (fun a => 2 ^ j * amin ≤ a ∧ a < 2 * (2 ^ j * amin))) := by
    intro a ha
    rw [Finset.mem_biUnion]
    have hge : amin ≤ a := Finset.min'_le Apos a ha
    have hlt := ha_lt a ha
    set j := Nat.log 2 (a / amin)
    have hq_pos : 1 ≤ a / amin := Nat.div_pos hge hamin_pos
    have h2j_le : 2 ^ j ≤ a / amin := Nat.pow_log_le_self 2 (by omega)
    have hlt_2j1 : a / amin < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (a / amin)
    have hj_lt : j < J := by
      have hpow_lt : 2 ^ j < 2 ^ J := by
        have hq_lt : a / amin < 2 ^ J := (Nat.div_lt_iff_lt_mul hamin_pos).mpr hlt
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
    refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨ha, ?_, ?_⟩⟩
    · calc 2 ^ j * amin ≤ (a / amin) * amin := Nat.mul_le_mul_right amin h2j_le
        _ ≤ a := Nat.div_mul_le_self a amin
    · have h1 : a < (a / amin + 1) * amin := by
        have := Nat.div_add_mod a amin
        have := Nat.mod_lt a hamin_pos
        nlinarith
      have h2 : a / amin + 1 ≤ 2 ^ (j + 1) := hlt_2j1
      calc a < (a / amin + 1) * amin := h1
        _ ≤ 2 ^ (j + 1) * amin := Nat.mul_le_mul_right amin h2
        _ = 2 * (2 ^ j * amin) := by rw [pow_succ]; ring
  -- Bound cardinality by summing over the J intervals
  have hcard_real : (Apos.card : ℝ) ≤ (J : ℝ) * (1 + (S.card : ℝ) * D / Real.log 2) := by
    have hnat : Apos.card ≤ ∑ j ∈ Finset.range J,
        (Apos.filter (fun a => 2 ^ j * amin ≤ a ∧ a < 2 * (2 ^ j * amin))).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have hcast : (Apos.card : ℝ) ≤ ∑ j ∈ Finset.range J,
        ((Apos.filter (fun a => 2 ^ j * amin ≤ a ∧ a < 2 * (2 ^ j * amin))).card : ℝ) := by
      exact_mod_cast hnat
    calc (Apos.card : ℝ)
        ≤ ∑ j ∈ Finset.range J,
            ((Apos.filter (fun a => 2 ^ j * amin ≤ a ∧ a < 2 * (2 ^ j * amin))).card : ℝ) := hcast
      _ ≤ ∑ _j ∈ Finset.range J, (1 + (S.card : ℝ) * D / Real.log 2) := by
          apply Finset.sum_le_sum
          intro j _
          exact dyadic_interval_card_le (Finset.filter_subset _ _)
            (fun a ha => (Finset.mem_filter.mp ha).2) hApos hSp hSmooth hD_pos hD_le
      _ = (J : ℝ) * (1 + (S.card : ℝ) * D / Real.log 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hD_div : D / Real.log 2 ≤ 32 * (S.card : ℝ) := (div_le_iff₀ hlog2).mpr hD_small
  have hJ_le : (J : ℝ) ≤ 33 * (S.card : ℝ) := by
    have hfl : (Nat.floor (D / Real.log 2) : ℝ) ≤ D / Real.log 2 := Nat.floor_le (le_of_lt (div_pos hD_pos hlog2))
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSk
    have hJc : (J : ℝ) = (Nat.floor (D / Real.log 2) : ℝ) + 1 := by simp [J]
    linarith
  have hsec_le : 1 + (S.card : ℝ) * D / Real.log 2 ≤ 33 * (S.card : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSk
      nlinarith
    have h2 : (S.card : ℝ) * D / Real.log 2 = (S.card : ℝ) * (D / Real.log 2) := by ring
    rw [h2]
    have h3 : (S.card : ℝ) * (D / Real.log 2) ≤ (S.card : ℝ) * (32 * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hD_div (Nat.cast_nonneg _)
    nlinarith
  have hfinal_real : (Apos.card : ℝ) ≤ (1089 * S.card ^ 3 : ℕ) := by
    push_cast
    have hsec_nn : 0 ≤ 1 + (S.card : ℝ) * D / Real.log 2 := by positivity
    calc (Apos.card : ℝ)
        ≤ (J : ℝ) * (1 + (S.card : ℝ) * D / Real.log 2) := hcard_real
      _ ≤ (33 * (S.card : ℝ)) * (33 * (S.card : ℝ) ^ 2) :=
          mul_le_mul hJ_le hsec_le hsec_nn (by positivity)
      _ = 1089 * (S.card : ℝ) ^ 3 := by ring
  exact_mod_cast hfinal_real

/- ### Section 4: Case 2 (Large Diameter $D > 32 k \log 2$) -/

/-- Leave-one-prime-out half-cluster bound: for any fiber `H` of `(phiMap p r, epsSign p)` in `B`,
`r * log p * (|H| - 1) ≤ (k - 1) * D`, hence `r * log p * |H| ≤ k * D`. -/
lemma half_cluster_card_bound {B Apos S : Finset ℕ} {D : ℝ} {p r : ℕ} {c : ℕ × ℤ} {σ : ℤ}
    (hBA : B ⊆ Apos)
    (hApos : ∀ a ∈ Apos, 0 < a)
    (hSp : ∀ q ∈ S, q.Prime)
    (hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD_pos : 0 < D)
    (hD_le : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → sVal a b ≤ D)
    (hp : p ∈ S)
    (hr1 : 1 ≤ r)
    (hrR : r ≤ Nat.floor (D / Real.log (p : ℝ))) :
    ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = σ)).card : ℝ) ≤
      (S.card : ℝ) * D / ((r : ℝ) * Real.log (p : ℝ)) := by
  set H := B.filter (fun a => phiMap p r a = c ∧ epsSign p a = σ)
  have hp_prime : p.Prime := hSp p hp
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrlogp_pos : 0 < (r : ℝ) * Real.log (p : ℝ) := mul_pos hr_pos hlogp
  have hrlogp_le_D : (r : ℝ) * Real.log (p : ℝ) ≤ D := by
    have hfl : (r : ℝ) ≤ D / Real.log (p : ℝ) :=
      le_trans (by exact_mod_cast hrR) (Nat.floor_le (le_of_lt (div_pos hD_pos hlogp)))
    exact (le_div_iff₀ hlogp).mp hfl
  rw [le_div_iff₀ hrlogp_pos]
  by_cases hH1 : H.card ≤ 1
  · have hH_le1 : (H.card : ℝ) ≤ 1 := by exact_mod_cast hH1
    have hSk_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
    calc (H.card : ℝ) * ((r : ℝ) * Real.log (p : ℝ))
        ≤ 1 * D := mul_le_mul hH_le1 hrlogp_le_D (le_of_lt hrlogp_pos) (by norm_num)
      _ ≤ (S.card : ℝ) * D := by nlinarith
  · have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hHA : H ⊆ Apos := Finset.Subset.trans (Finset.filter_subset _ _) hBA
    have hpsd := psd_prime_sum_nonneg hHA (Finset.erase_subset p S) hApos hSp hSmooth hD_pos hD_le
    -- Every off-diagonal pair (a, b) in H contributes < -r * log p to S \ {p}
    have hoff_le :
        ∑ a ∈ H, ∑ b ∈ H.erase a,
          ∑ q ∈ S.erase p, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) ≤
        -((H.card : ℝ) * ((H.card : ℝ) - 1) * ((r : ℝ) * Real.log (p : ℝ))) := by
      have hterm : ∀ a ∈ H, ∀ b ∈ H.erase a,
          ∑ q ∈ S.erase p, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ) ≤
          -((r : ℝ) * Real.log (p : ℝ)) := by
        intro a ha b hb
        have hbH : b ∈ H := Finset.mem_of_mem_erase hb
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        have ha_prop := (Finset.mem_filter.mp ha).2
        have hb_prop := (Finset.mem_filter.mp hbH).2
        have hphi_eq : phiMap p r a = phiMap p r b := ha_prop.1.trans hb_prop.1.symm
        have heps_eq : epsSign p a = epsSign p b := ha_prop.2.trans hb_prop.2.symm
        have hr_le_u : r ≤ uVal p a b :=
          (phiMap_eq_iff_le_uVal hp_prime hr1 (hApos a (hHA ha)) (hApos b (hHA hbH)) hab).mp hphi_eq
        have hsum_full := dVal_sub_sVal_eq_sum_eps_uVal hSp (hApos a (hHA ha)) (hApos b (hHA hbH)) hab
          (hSmooth a (hHA ha) b (hHA hbH) hab)
        rw [← Finset.add_sum_erase _ _ hp] at hsum_full
        have hp_term : (epsSign p a : ℝ) * (epsSign p b : ℝ) * (uVal p a b : ℝ) * Real.log (p : ℝ) =
            (uVal p a b : ℝ) * Real.log (p : ℝ) := by
          rw [heps_eq, epsSign_sq, one_mul]
        have hd_lt_s := dVal_lt_sVal (hApos a (hHA ha)) (hApos b (hHA hbH)) hab hSp
        have hu_ge : (r : ℝ) * Real.log (p : ℝ) ≤ (uVal p a b : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le_u) (le_of_lt hlogp)
        linarith
      calc ∑ a ∈ H, ∑ b ∈ H.erase a,
              ∑ q ∈ S.erase p, (epsSign q a : ℝ) * (epsSign q b : ℝ) * (uVal q a b : ℝ) * Real.log (q : ℝ)
          ≤ ∑ a ∈ H, ∑ _b ∈ H.erase a, (-((r : ℝ) * Real.log (p : ℝ))) :=
            Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hterm a ha b hb))
        _ = ∑ a ∈ H, (((H.erase a).card : ℝ) * (-((r : ℝ) * Real.log (p : ℝ)))) := by simp
        _ = ∑ _a ∈ H, (((H.card : ℝ) - 1) * (-((r : ℝ) * Real.log (p : ℝ)))) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), Nat.cast_one]
        _ = -((H.card : ℝ) * ((H.card : ℝ) - 1) * ((r : ℝ) * Real.log (p : ℝ))) := by
            simp; ring
    have hcard_erase : ((S.erase p).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.mpr ⟨p, hp⟩), Nat.cast_one]
    rw [hcard_erase] at hpsd
    have hcomb : (H.card : ℝ) * (((H.card : ℝ) - 1) * ((r : ℝ) * Real.log (p : ℝ))) ≤
        (H.card : ℝ) * (((S.card : ℝ) - 1) * D) := by linarith
    have hdiv := le_of_mul_le_mul_left hcomb hH_pos
    linarith

/-- Opposite-sign pair count in a single fiber layer is bounded by `M * |B|` when every half-fiber
has cardinality at most `M`. -/
lemma layer_opp_pairs_le {B : Finset ℕ} {p r : ℕ} {M : ℝ}
    (hM_nn : 0 ≤ M)
    (hHalf : ∀ c ∈ B.image (phiMap p r), ∀ σ : ℤ,
      ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = σ)).card : ℝ) ≤ M) :
    ∑ a ∈ B, ∑ b ∈ B.erase a,
      (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) ≤
    (B.card : ℝ) * M := by
  -- Rewrite the double sum by grouping on c = phiMap p r a
  have hgroup :
      ∑ a ∈ B, ∑ b ∈ B.erase a,
        (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) =
      ∑ c ∈ B.image (phiMap p r),
        2 * ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = 1)).card : ℝ) *
            ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = -1)).card : ℝ) := by
    -- First drop `b ∈ B.erase a` to `b ∈ B` because `epsSign p a ≠ epsSign p b` implies `a ≠ b`
    have hfull :
        ∑ a ∈ B, ∑ b ∈ B.erase a,
          (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) =
        ∑ a ∈ B, ∑ b ∈ B,
          (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.add_sum_erase _ _ ha]
      simp
    rw [hfull]
    -- Expand RHS per fiber c
    have hfiber : ∀ c : ℕ × ℤ,
        2 * ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = 1)).card : ℝ) *
            ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = -1)).card : ℝ) =
        ∑ a ∈ B, ∑ b ∈ B,
          (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = c ∧ phiMap p r b = c then (1 : ℝ) else 0) := by
      intro c
      set Cp := B.filter (fun a => phiMap p r a = c ∧ epsSign p a = 1)
      set Cm := B.filter (fun a => phiMap p r a = c ∧ epsSign p a = -1)
      have hprod1 : (Cp.card : ℝ) * (Cm.card : ℝ) =
          ∑ a ∈ B, ∑ b ∈ B,
            (if (phiMap p r a = c ∧ epsSign p a = 1) ∧ (phiMap p r b = c ∧ epsSign p b = -1) then (1 : ℝ) else 0) := by
        have h1 : (Cp.card : ℝ) = ∑ a ∈ B, (if phiMap p r a = c ∧ epsSign p a = 1 then (1 : ℝ) else 0) := by
          simp [Cp, Finset.sum_boole]
        have h2 : (Cm.card : ℝ) = ∑ b ∈ B, (if phiMap p r b = c ∧ epsSign p b = -1 then (1 : ℝ) else 0) := by
          simp [Cm, Finset.sum_boole]
        rw [h1, h2, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> simp_all
      have hprod2 : (Cm.card : ℝ) * (Cp.card : ℝ) =
          ∑ a ∈ B, ∑ b ∈ B,
            (if (phiMap p r a = c ∧ epsSign p a = -1) ∧ (phiMap p r b = c ∧ epsSign p b = 1) then (1 : ℝ) else 0) := by
        have h1 : (Cm.card : ℝ) = ∑ a ∈ B, (if phiMap p r a = c ∧ epsSign p a = -1 then (1 : ℝ) else 0) := by
          simp [Cm, Finset.sum_boole]
        have h2 : (Cp.card : ℝ) = ∑ b ∈ B, (if phiMap p r b = c ∧ epsSign p b = 1 then (1 : ℝ) else 0) := by
          simp [Cp, Finset.sum_boole]
        rw [h1, h2, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> simp_all
      have h2eq : 2 * (Cp.card : ℝ) * (Cm.card : ℝ) = (Cp.card : ℝ) * (Cm.card : ℝ) + (Cm.card : ℝ) * (Cp.card : ℝ) := by
        ring
      rw [h2eq, hprod1, hprod2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rcases epsSign_cases p a with ha' | ha' <;> rcases epsSign_cases p b with hb' | hb' <;>
        by_cases hpa : phiMap p r a = c <;> by_cases hpb : phiMap p r b = c <;>
        simp [ha', hb', hpa, hpb]
    simp_rw [hfiber]
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (phiMap p r a)]
    · by_cases h : epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b
      · rw [if_pos h, if_pos ⟨h.1, rfl, h.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.symm⟩)]
    · intro c _ hca
      rw [if_neg (fun h' => hca h'.2.1.symm)]
    · intro hna
      exfalso
      exact hna (Finset.mem_image_of_mem (phiMap p r) ha)
  rw [hgroup]
  -- Now bound 2 * |C+| * |C-| ≤ M * (|C+| + |C-|) = M * |C|
  have hfib_le : ∀ c ∈ B.image (phiMap p r),
      2 * ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = 1)).card : ℝ) *
          ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = -1)).card : ℝ) ≤
      ((B.filter (fun a => phiMap p r a = c)).card : ℝ) * M := by
    intro c hc
    set Cp := B.filter (fun a => phiMap p r a = c ∧ epsSign p a = 1)
    set Cm := B.filter (fun a => phiMap p r a = c ∧ epsSign p a = -1)
    set C := B.filter (fun a => phiMap p r a = c)
    have hdisj : Disjoint Cp Cm := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := (Finset.mem_filter.mp ha1).2.2
      have h2 := (Finset.mem_filter.mp ha2).2.2
      omega
    have hunion : Cp ∪ Cm = C := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Cp, Cm, C]
      constructor
      · rintro (⟨ha, hphi, _⟩ | ⟨ha, hphi, _⟩) <;> exact ⟨ha, hphi⟩
      · rintro ⟨ha, hphi⟩
        rcases epsSign_cases p a with h | h
        · exact Or.inl ⟨ha, hphi, h⟩
        · exact Or.inr ⟨ha, hphi, h⟩
    have hcard_add : (Cp.card : ℝ) + (Cm.card : ℝ) = (C.card : ℝ) := by
      have : Cp.card + Cm.card = C.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast this
    have hpM : (Cp.card : ℝ) ≤ M := hHalf c hc 1
    have hmM : (Cm.card : ℝ) ≤ M := hHalf c hc (-1)
    have h1 : (Cp.card : ℝ) * (Cm.card : ℝ) ≤ M * (Cm.card : ℝ) :=
      mul_le_mul_of_nonneg_right hpM (Nat.cast_nonneg _)
    have h2 : (Cp.card : ℝ) * (Cm.card : ℝ) ≤ (Cp.card : ℝ) * M :=
      mul_le_mul_of_nonneg_left hmM (Nat.cast_nonneg _)
    nlinarith
  calc ∑ c ∈ B.image (phiMap p r),
          2 * ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = 1)).card : ℝ) *
              ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = -1)).card : ℝ)
      ≤ ∑ c ∈ B.image (phiMap p r), ((B.filter (fun a => phiMap p r a = c)).card : ℝ) * M :=
        Finset.sum_le_sum hfib_le
    _ = (∑ c ∈ B.image (phiMap p r), ((B.filter (fun a => phiMap p r a = c)).card : ℝ)) * M := by
        rw [← Finset.sum_mul]
    _ = (B.card : ℝ) * M := by
        congr 1
        have hpart : ∑ c ∈ B.image (phiMap p r), (B.filter (fun a => phiMap p r a = c)).card = B.card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext a
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, ha, _⟩; exact ha
            · intro ha; exact ⟨phiMap p r a, ⟨a, ha, rfl⟩, ha, rfl⟩
          · intro c1 _ c2 _ hne
            change Disjoint (B.filter (fun a => phiMap p r a = c1)) (B.filter (fun a => phiMap p r a = c2))
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
        exact_mod_cast hpart

/-- Case 2 bound: when $D > 32 k \log 2$, we obtain $|A^+| \le 16804 k^5$. -/
lemma large_D_bound {Apos S : Finset ℕ} {D : ℝ}
    (hApos : ∀ a ∈ Apos, 0 < a)
    (hSp : ∀ p ∈ S, p.Prime)
    (hSk : 1 ≤ S.card)
    (hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S)
    (hD_pos : 0 < D)
    (hD_le : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → sVal a b ≤ D)
    (hD_att : ∃ u ∈ Apos, ∃ v ∈ Apos, u ≠ v ∧ sVal u v = D)
    (hD_large : 32 * (S.card : ℝ) * Real.log 2 < D) :
    Apos.card ≤ 16804 * S.card ^ 5 := by
  obtain ⟨B, hBA, hcard_Apos, hBsep⟩ :=
    uniform_scale_reduction hApos hSp hSk hSmooth hD_pos hD_att
  set k := S.card
  set m := B.card
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  by_cases hm1 : m ≤ 1
  · have h1 : Apos.card ≤ 2 * k := by
      have hmul : (2 * k - 1) * m ≤ (2 * k - 1) * 1 := Nat.mul_le_mul_left _ hm1
      omega
    have hk5 : k ≤ k ^ 5 := Nat.le_self_pow (by norm_num) k
    nlinarith
  · have hm_ge2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Lower bound on ∑_{a≠b∈B} ∑_{p∈S, ε_p(a)≠ε_p(b)} u_p(a,b) log p
    have hLB : (m : ℝ) * ((m : ℝ) - 1) * (D / (32 * (k : ℝ))) ≤
        ∑ p ∈ S, ∑ a ∈ B, ∑ b ∈ B.erase a,
          (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) := by
      have hcomm :
          ∑ p ∈ S, ∑ a ∈ B, ∑ b ∈ B.erase a,
            (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) =
          ∑ a ∈ B, ∑ b ∈ B.erase a,
            ∑ p ∈ S, (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      rw [hcomm]
      have hpair : ∀ a ∈ B, ∀ b ∈ B.erase a,
          D / (32 * (k : ℝ)) ≤
          ∑ p ∈ S, (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) := by
        intro a ha b hb
        have hbB : b ∈ B := Finset.mem_of_mem_erase hb
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        have hs := sVal_eq_two_term_add_sum_opp hSp (hApos a (hBA ha)) (hApos b (hBA hbB)) hab
          (hSmooth a (hBA ha) b (hBA hbB) hab)
        have hsep : D / (16 * (k : ℝ)) ≤ sVal a b := hBsep a ha b hbB hab
        have hlog2_lt : Real.log 2 < D / (32 * (k : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        have htwo_le : (if 2 ∈ S ∧ a.factorization 2 = b.factorization 2 then Real.log 2 else 0) ≤ Real.log 2 := by
          split_ifs
          · exact le_refl _
          · exact Real.log_nonneg (by norm_num)
        have hhalf : D / (16 * (k : ℝ)) - D / (32 * (k : ℝ)) = D / (32 * (k : ℝ)) := by ring
        linarith
      calc (m : ℝ) * ((m : ℝ) - 1) * (D / (32 * (k : ℝ)))
          = ∑ _a ∈ B, (((m : ℝ) - 1) * (D / (32 * (k : ℝ)))) := by simp [m]; ring
        _ = ∑ a ∈ B, ∑ _b ∈ B.erase a, (D / (32 * (k : ℝ))) := by
            apply Finset.sum_congr rfl
            intro a ha
            simp [Finset.card_erase_of_mem ha, Nat.cast_sub (Finset.card_pos.mpr ⟨a, ha⟩), m]
        _ ≤ ∑ a ∈ B, ∑ b ∈ B.erase a,
              ∑ p ∈ S, (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) :=
            Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => hpair a ha b hb))
    -- Upper bound per prime p ∈ S
    have hUB_prime : ∀ p ∈ S,
        ∑ a ∈ B, ∑ b ∈ B.erase a,
          (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) ≤
        (m : ℝ) * ((k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1))) := by
      intro p hp
      have hp_prime : p.Prime := hSp p hp
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      set Rp := Nat.floor (D / Real.log (p : ℝ))
      have hdecomp :
          ∑ a ∈ B, ∑ b ∈ B.erase a,
            (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) =
          ∑ r ∈ Finset.Icc 1 Rp,
            Real.log (p : ℝ) *
              ∑ a ∈ B, ∑ b ∈ B.erase a,
                (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) := by
        have hstep1 :
            ∑ a ∈ B, ∑ b ∈ B.erase a,
              (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) =
            ∑ a ∈ B, ∑ b ∈ B.erase a,
              ∑ r ∈ Finset.Icc 1 Rp,
                Real.log (p : ℝ) *
                  (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          have hbB : b ∈ B := Finset.mem_of_mem_erase hb
          have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
          by_cases hsign : epsSign p a ≠ epsSign p b
          · rw [if_pos hsign]
            have hR_ge : uVal p a b ≤ Rp :=
              uVal_le_floor_div_log hp hSp (hApos a (hBA ha)) (hApos b (hBA hbB)) hab
                (hSmooth a (hBA ha) b (hBA hbB) hab) (hD_le a (hBA ha) b (hBA hbB) hab)
            rw [uVal_eq_sum_phiMap hp_prime (hApos a (hBA ha)) (hApos b (hBA hbB)) hab hR_ge]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro r _
            by_cases hphi : phiMap p r a = phiMap p r b
            · simp [hsign, hphi]
            · simp [hsign, hphi]
          · rw [if_neg hsign]
            symm
            apply Finset.sum_eq_zero
            intro r _
            simp [hsign]
        rw [hstep1]
        have hstep2 : ∀ r ∈ Finset.Icc 1 Rp,
            ∑ a ∈ B, ∑ b ∈ B.erase a,
              Real.log (p : ℝ) *
                (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) =
            Real.log (p : ℝ) *
              ∑ a ∈ B, ∑ b ∈ B.erase a,
                (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) := by
          intro r _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
        conv_lhs =>
          arg 2
          ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl hstep2
      rw [hdecomp]
      have hlayer : ∀ r ∈ Finset.Icc 1 Rp,
          Real.log (p : ℝ) *
            ∑ a ∈ B, ∑ b ∈ B.erase a,
              (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0) ≤
          (m : ℝ) * min ((m : ℝ) * Real.log (p : ℝ)) ((k : ℝ) * D / (r : ℝ)) := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrR : r ≤ Rp := (Finset.mem_Icc.mp hr).2
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        set M : ℝ := min (m : ℝ) ((k : ℝ) * D / ((r : ℝ) * Real.log (p : ℝ)))
        have hM_nn : 0 ≤ M := le_min (Nat.cast_nonneg _) (by positivity)
        have hhalf : ∀ c ∈ B.image (phiMap p r), ∀ σ : ℤ,
            ((B.filter (fun a => phiMap p r a = c ∧ epsSign p a = σ)).card : ℝ) ≤ M := by
          intro c _ σ
          apply le_min
          · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          · exact half_cluster_card_bound hBA hApos hSp hSmooth hD_pos hD_le hp hr1 hrR
        have h1 := layer_opp_pairs_le hM_nn hhalf
        have h2 : Real.log (p : ℝ) * ((m : ℝ) * M) =
            (m : ℝ) * min ((m : ℝ) * Real.log (p : ℝ)) ((k : ℝ) * D / (r : ℝ)) := by
          have hmin : Real.log (p : ℝ) * M = min ((m : ℝ) * Real.log (p : ℝ)) ((k : ℝ) * D / (r : ℝ)) := by
            rw [mul_min_of_nonneg _ _ (le_of_lt hlogp)]
            congr 1
            · ring
            · field_simp [ne_of_gt hlogp, ne_of_gt hr_pos]
          calc Real.log (p : ℝ) * ((m : ℝ) * M) = (m : ℝ) * (Real.log (p : ℝ) * M) := by ring
            _ = (m : ℝ) * min ((m : ℝ) * Real.log (p : ℝ)) ((k : ℝ) * D / (r : ℝ)) := by rw [hmin]
        calc Real.log (p : ℝ) *
              ∑ a ∈ B, ∑ b ∈ B.erase a,
                (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0)
            ≤ Real.log (p : ℝ) * ((m : ℝ) * M) := mul_le_mul_of_nonneg_left h1 (le_of_lt hlogp)
          _ = (m : ℝ) * min ((m : ℝ) * Real.log (p : ℝ)) ((k : ℝ) * D / (r : ℝ)) := h2
      calc ∑ r ∈ Finset.Icc 1 Rp,
              Real.log (p : ℝ) *
                ∑ a ∈ B, ∑ b ∈ B.erase a,
                  (if epsSign p a ≠ epsSign p b ∧ phiMap p r a = phiMap p r b then (1 : ℝ) else 0)
          ≤ ∑ r ∈ Finset.Icc 1 Rp,
              (m : ℝ) * min ((m : ℝ) * Real.log (p : ℝ)) ((k : ℝ) * D / (r : ℝ)) :=
            Finset.sum_le_sum hlayer
        _ = (m : ℝ) * ∑ r ∈ Finset.Icc 1 Rp,
              min ((m : ℝ) * Real.log (p : ℝ)) ((k : ℝ) * D / (r : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (m : ℝ) * ((k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (discrete_harmonic_min_sum hD_pos hlogp hSk (by omega)) (by positivity)
    -- Sum UB over all p ∈ S and combine with LB
    have hUB : ∑ p ∈ S, ∑ a ∈ B, ∑ b ∈ B.erase a,
        (if epsSign p a ≠ epsSign p b then (uVal p a b : ℝ) * Real.log (p : ℝ) else 0) ≤
        (k : ℝ) * ((m : ℝ) * ((k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)))) := by
      calc _ ≤ ∑ _p ∈ S, ((m : ℝ) * ((k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)))) :=
            Finset.sum_le_sum hUB_prime
        _ = (k : ℝ) * ((m : ℝ) * ((k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)))) := by
            simp [k]
    have hineq : (m : ℝ) - 1 ≤ 32 * (k : ℝ) ^ 3 * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)) := by
      have hcomb : (m : ℝ) * D / (32 * (k : ℝ)) * ((m : ℝ) - 1) ≤
          (m : ℝ) * D / (32 * (k : ℝ)) * (32 * (k : ℝ) ^ 3 * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1))) := by
        have hL : (m : ℝ) * D / (32 * (k : ℝ)) * ((m : ℝ) - 1) =
            (m : ℝ) * ((m : ℝ) - 1) * (D / (32 * (k : ℝ))) := by ring
        have hR : (m : ℝ) * D / (32 * (k : ℝ)) * (32 * (k : ℝ) ^ 3 * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1))) =
            (k : ℝ) * ((m : ℝ) * ((k : ℝ) * D * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)))) := by
          field_simp [ne_of_gt hk_pos]
        linarith
      exact le_of_mul_le_mul_left hcomb (by positivity)
    -- Extract explicit polynomial bound m ≤ 8402 * k^4 using log y ≤ y / (128 k^2) + log (128 k^2)
    have hlog_bound : Real.log (2 * (m : ℝ) / (k : ℝ) + 1) ≤
        (2 * (m : ℝ) / (k : ℝ) + 1) / (128 * (k : ℝ) ^ 2) + 128 + 2 * (k : ℝ) := by
      set y := 2 * (m : ℝ) / (k : ℝ) + 1
      set C0 := 128 * (k : ℝ) ^ 2
      have hy_pos : 0 < y := by positivity
      have hC0_pos : 0 < C0 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hC0_pos)
      rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hC0_pos)] at h1
      have hlogC0 : Real.log C0 ≤ 128 + 2 * (k : ℝ) := by
        have hmul : Real.log C0 = Real.log 128 + 2 * Real.log (k : ℝ) := by
          unfold C0
          rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hk_pos 2)), Real.log_pow]
          norm_num
        have h128 : Real.log 128 ≤ 128 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 by norm_num)]
        have hklog : Real.log (k : ℝ) ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
        linarith
      linarith
    have hm_le_real : (m : ℝ) ≤ 8402 * (k : ℝ) ^ 4 := by
      have hsub : (m : ℝ) - 1 ≤
          32 * (k : ℝ) ^ 3 * (1 + (2 * (m : ℝ) / (k : ℝ) + 1) / (128 * (k : ℝ) ^ 2) + 128 + 2 * (k : ℝ)) := by
        calc (m : ℝ) - 1 ≤ 32 * (k : ℝ) ^ 3 * (1 + Real.log (2 * (m : ℝ) / (k : ℝ) + 1)) := hineq
          _ ≤ 32 * (k : ℝ) ^ 3 * (1 + ((2 * (m : ℝ) / (k : ℝ) + 1) / (128 * (k : ℝ) ^ 2) + 128 + 2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      have hsimp : 32 * (k : ℝ) ^ 3 * (1 + (2 * (m : ℝ) / (k : ℝ) + 1) / (128 * (k : ℝ) ^ 2) + 128 + 2 * (k : ℝ)) =
          (m : ℝ) / 2 + (k : ℝ) / 4 + 4128 * (k : ℝ) ^ 3 + 64 * (k : ℝ) ^ 4 := by
        field_simp [ne_of_gt hk_pos]
        ring
      rw [hsimp] at hsub
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
      have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
      have hk3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith
      linarith
    have hm_le : m ≤ 8402 * k ^ 4 := by exact_mod_cast hm_le_real
    have hApos_le : Apos.card ≤ 2 * k * m := by
      calc Apos.card ≤ (2 * k - 1) * m := hcard_Apos
        _ ≤ 2 * k * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
    calc Apos.card ≤ 2 * k * m := hApos_le
      _ ≤ 2 * k * (8402 * k ^ 4) := Nat.mul_le_mul_left _ hm_le
      _ = 16804 * k ^ 5 := by ring

/- ### Section 5: Main Finitary Bound and Asymptotic Proof of Erdős Problem 126 -/

/-- Main finitary bound: for every finite set $A \subset \mathbb{N}$ of size $|A| \ge 3$,
$|A| \le 16805 \cdot k^5$, where $k = \omega(\prod_{a \ne b \in A} (a + b))$. -/
theorem main_card_bound (A : Finset ℕ) (hA : 3 ≤ A.card) :
    A.card ≤ 16805 * ((∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card) ^ 5 := by
  set P := ∏ x ∈ A.offDiag, (x.1 + x.2)
  set S := P.primeFactors
  set Apos := A.erase 0
  have hApos_card : A.card - 1 ≤ Apos.card := Finset.pred_card_le_card_erase
  have hApos_ge2 : 2 ≤ Apos.card := by omega
  have hApos_pos : ∀ a ∈ Apos, 0 < a := by
    intro a ha
    have hne0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    omega
  have hP_ne0 : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have hne : x.1 ≠ x.2 := (Finset.mem_offDiag.mp hx).2.2
    omega
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hSmooth : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → (a + b).primeFactors ⊆ S := by
    intro a ha b hb hab p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    have hmem_off : (a, b) ∈ A.offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩
    have hdvd_P : a + b ∣ P := Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.1 + x.2) hmem_off
    exact ⟨hp.1, dvd_trans hp.2.1 hdvd_P, hP_ne0⟩
  -- Nonempty Apos.offDiag gives 1 ≤ S.card and maximum D > 0
  have hoff_ne : Apos.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Apos.card)
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  have hSk : 1 ≤ S.card := by
    obtain ⟨⟨a, b⟩, hmem⟩ := hoff_ne
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hmem
    have hsum_ge3 : 3 ≤ a + b := by
      have := hApos_pos a ha
      have := hApos_pos b hb
      omega
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : a + b ≠ 1)
    have hp_mem : p ∈ (a + b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
    exact Finset.card_pos.mpr ⟨p, hSmooth a ha b hb hab hp_mem⟩
  -- Define D = max_{x ∈ Apos.offDiag} sVal x.1 x.2
  obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ :=
    Finset.exists_max_image Apos.offDiag (fun x => sVal x.1 x.2) hoff_ne
  obtain ⟨hu, hv, huv_ne⟩ := Finset.mem_offDiag.mp huv_mem
  set D := sVal u v
  have hD_pos : 0 < D := sVal_pos (hApos_pos u hu) (hApos_pos v hv) huv_ne
  have hD_le : ∀ a ∈ Apos, ∀ b ∈ Apos, a ≠ b → sVal a b ≤ D :=
    fun a ha b hb hab => huv_max (a, b) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
  have hD_att : ∃ u' ∈ Apos, ∃ v' ∈ Apos, u' ≠ v' ∧ sVal u' v' = D :=
    ⟨u, hu, v, hv, huv_ne, rfl⟩
  have hApos_bound : Apos.card ≤ 16804 * S.card ^ 5 := by
    by_cases hD_case : D ≤ 32 * (S.card : ℝ) * Real.log 2
    · have h1 := small_D_bound hApos_pos ⟨u, hu⟩ hSp hSk hSmooth hD_pos hD_le hD_case
      have hpow : S.card ^ 3 ≤ S.card ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith
    · have hD_large : 32 * (S.card : ℝ) * Real.log 2 < D := lt_of_not_ge hD_case
      exact large_D_bound hApos_pos hSp hSk hSmooth hD_pos hD_le hD_att hD_large
  have hS5_pos : 1 ≤ S.card ^ 5 := Nat.one_le_pow 5 S.card (by omega)
  omega

/-- Elementary bound `(Real.log n)^6 ≤ 720 * n` for `1 ≤ n`. -/
lemma log_pow_six_le {n : ℕ} (hn : 1 ≤ n) : (Real.log (n : ℝ)) ^ 6 ≤ 720 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) hlog_nn 6
  rw [Real.exp_log hn_pos] at h
  have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac] at h
  linarith

/-- Proof of Erdős Problem 126: `f n / Real.log n → ∞` as `n → ∞`. -/
theorem erdos_126_proof :
    ∀ (f : ℕ → ℕ),
      (∀ n, IsGreatest
        { m | ∀ (A : Finset ℕ), A.card = n →
          m ≤ (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card }
        (f n)) →
      Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  intro f hf
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set R : ℝ := max M 1
  have hR_ge1 : 1 ≤ R := le_max_right M 1
  have hR_geM : M ≤ R := le_max_left M 1
  -- Pick N large enough that n ≥ 3 and log n > 16805 * 32 * 720 * R^5
  set C : ℝ := 16805 * 32 * 720 * R ^ 5
  have hC_ge1 : 1 ≤ C := by
    have : 1 ≤ R ^ 5 := one_le_pow₀ hR_ge1
    nlinarith
  refine ⟨max 3 (Nat.ceil (Real.exp (C + 1))), ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp (C + 1) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp (C + 1)) ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hlog_gt : C < Real.log (n : ℝ) := by
    have h1 : C + 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp (C + 1)]
      exact Real.log_le_log (Real.exp_pos _) hn_exp
    linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Let m = ⌈R * log n⌉; show 16805 * m^5 < n, hence m ≤ f n
  set m : ℕ := Nat.ceil (R * Real.log (n : ℝ))
  have hm_le_2 : (m : ℝ) ≤ 2 * R * Real.log (n : ℝ) := by
    have h1 : (m : ℝ) < R * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ R * Real.log (n : ℝ) := by nlinarith
    linarith
  have hm5_lt : 16805 * (m : ℝ) ^ 5 < (n : ℝ) := by
    have hpow : (m : ℝ) ^ 5 ≤ (2 * R * Real.log (n : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_2 5
    have h6 := log_pow_six_le (n := n) (by omega)
    have hmul_log : 16805 * (m : ℝ) ^ 5 * Real.log (n : ℝ) ≤ C * (n : ℝ) := by
      calc 16805 * (m : ℝ) ^ 5 * Real.log (n : ℝ)
          ≤ 16805 * (2 * R * Real.log (n : ℝ)) ^ 5 * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (le_of_lt hlog_pos)
        _ = 16805 * 32 * R ^ 5 * (Real.log (n : ℝ)) ^ 6 := by ring
        _ ≤ 16805 * 32 * R ^ 5 * (720 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = C * (n : ℝ) := by unfold C; ring
    have hCn_lt : C * (n : ℝ) < (n : ℝ) * Real.log (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    have hlt_mul : 16805 * (m : ℝ) ^ 5 * Real.log (n : ℝ) < (n : ℝ) * Real.log (n : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right hlt_mul (le_of_lt hlog_pos)
  have hm_mem : m ∈ { m | ∀ (A : Finset ℕ), A.card = n →
      m ≤ (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card } := by
    intro A hA_card
    have hbound := main_card_bound A (by omega)
    rw [hA_card] at hbound
    set k := (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card
    have hm5_nat : 16805 * m ^ 5 < n := by exact_mod_cast hm5_lt
    have hm5_lt_k5 : m ^ 5 < k ^ 5 := by omega
    by_contra hlt
    have hkm : k ≤ m := by omega
    have := Nat.pow_le_pow_left hkm 5
    omega
  have hm_le_f : m ≤ f n := (hf n).2 hm_mem
  have hRlog_le_f : R * Real.log (n : ℝ) ≤ (f n : ℝ) := by
    calc R * Real.log (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      _ ≤ (f n : ℝ) := by exact_mod_cast hm_le_f
  have hR_le : R ≤ (f n : ℝ) / Real.log (n : ℝ) := (le_div_iff₀ hlog_pos).mpr hRlog_le_f
  linarith

end Erdos126Proof
