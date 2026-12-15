import Submission.Bounds
import Submission.CellDominance

/-!
# Unconditional Polynomial Upper Bound and Proof of Erdős Problem 126
-/

namespace Erdos126

open Finset Filter

private lemma logGcdP_le_sum_right (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a b : ℕ) :
    logGcdP P a b ≤ ∑ p ∈ P, (b.factorization p : ℝ) * Real.log p := by
  unfold logGcdP
  refine Finset.sum_le_sum fun p hp => ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))
  exact_mod_cast min_le_right _ _

theorem scale_addSmooth {A P : Finset ℕ} (hA : AddSmooth A P) (hAne : A.Nonempty) :
    ∃ A' : Finset ℕ, A'.card = A.card ∧ AddSmooth A' P ∧
      ∀ p ∈ P, ∃ a ∈ A', a.factorization p = 0 := by
  classical
  rcases hA with ⟨hP, hpos, hsum_smooth⟩
  let m : ℕ → ℕ := fun p => (A.image (fun a => a.factorization p)).min' (hAne.image _)
  let G : ℕ := ∏ p ∈ P, p ^ m p
  have hG_pos : 0 < G := Finset.prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hG_fac : ∀ q, G.factorization q = if q ∈ P then m q else 0 := by
    intro q
    dsimp [G]
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)]
    simp only [Finset.sum_apply', Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    split_ifs with hq
    · rw [Finset.sum_eq_single q]
      · simp [(hP q hq).factorization]
      · intro p hp hpq
        simp [(hP p hp).factorization, hpq]
      · intro hq'; exact absurd hq hq'
    · refine Finset.sum_eq_zero fun p hp => ?_
      have hpq : p ≠ q := fun h => hq (h ▸ hp)
      simp [(hP p hp).factorization, hpq]
  have hG_dvd : ∀ a ∈ A, G ∣ a := by
    intro a ha
    rw [← Nat.factorization_le_iff_dvd hG_pos.ne' (hpos a ha).ne']
    intro q
    rw [hG_fac q]
    split_ifs with hq
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
    · exact Nat.zero_le _
  let A' : Finset ℕ := A.image (fun a => a / G)
  refine ⟨A', ?_, ?_, ?_⟩
  · refine Finset.card_image_of_injOn ?_
    intro a₁ ha₁ a₂ ha₂ heq
    dsimp only at heq
    have h1 : G * (a₁ / G) = a₁ := Nat.mul_div_cancel' (hG_dvd a₁ ha₁)
    have h2 : G * (a₂ / G) = a₂ := Nat.mul_div_cancel' (hG_dvd a₂ ha₂)
    rw [← h1, ← h2, heq]
  · refine ⟨hP, ?_, ?_⟩
    · intro a' ha'
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hpos a ha) (hG_dvd a ha)) hG_pos
    · intro a' ha' b' hb' hne
      rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      have hab_ne : a ≠ b := fun h => hne (by rw [h])
      have hsum_pos : 0 < a + b := Nat.add_pos_left (hpos a ha) _
      have hdvd_sum : a / G + b / G ∣ a + b := by
        refine ⟨G, ?_⟩
        have h1 : a = a / G * G := (Nat.div_mul_cancel (hG_dvd a ha)).symm
        have h2 : b = b / G * G := (Nat.div_mul_cancel (hG_dvd b hb)).symm
        linarith
      exact (Nat.primeFactors_mono hdvd_sum hsum_pos.ne').trans (hsum_smooth a ha b hb hab_ne)
  · intro p hp
    have hmem := Finset.min'_mem (A.image (fun a => a.factorization p)) (hAne.image _)
    rcases Finset.mem_image.mp hmem with ⟨a, ha, hap⟩
    refine ⟨a / G, Finset.mem_image_of_mem _ ha, ?_⟩
    rw [Nat.factorization_div (hG_dvd a ha), Finsupp.coe_tsub, Pi.sub_apply, hG_fac p]
    simp only [hp, ↓reduceIte]
    have hm_eq : a.factorization p = m p := hap
    omega

private lemma real_log_two_mul_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    2 + Real.log (2 * (n : ℝ)) ≤ 2 * Real.sqrt (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  set S := Real.sqrt (2 * (n : ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hn_pos
  have hS_sq : S ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlog_eq : Real.log (2 * (n : ℝ)) = 2 * Real.log S := by
    rw [← hS_sq, Real.log_pow]
    norm_num
  have hlog_le : Real.log S ≤ S - 1 := Real.log_le_sub_one_of_pos hS_pos
  linarith

private lemma k_pow_four_mul_sqrt_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 10 ^ 10 * k ^ 9 ≤ n) :
    (k : ℝ) ^ 4 * Real.sqrt (2 * (n : ℝ)) < (n : ℝ) / 10 ^ 4 := by
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by
    have hk9 : 1 ≤ k ^ 9 := Nat.one_le_pow 9 k hk
    exact_mod_cast (by omega : 0 < n)
  set S := Real.sqrt (2 * (n : ℝ))
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hk8_le_k9 : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ 9 :=
    pow_le_pow_right₀ hk_ge1 (by omega : 8 ≤ 9)
  have hk9_le : (10 ^ 10 : ℝ) * (k : ℝ) ^ 9 ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hk8_le : (k : ℝ) ^ 8 ≤ (n : ℝ) / 10 ^ 10 := by linarith
  have hsq_lt : ((k : ℝ) ^ 4 * S) ^ 2 < ((n : ℝ) / 10 ^ 4) ^ 2 := by
    calc ((k : ℝ) ^ 4 * S) ^ 2
        = (k : ℝ) ^ 8 * S ^ 2 := by ring
      _ = (k : ℝ) ^ 8 * (2 * (n : ℝ)) := by rw [hS_sq]
      _ ≤ ((n : ℝ) / 10 ^ 10) * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hk8_le (by positivity)
      _ = (2 / 10 ^ 10 : ℝ) * (n : ℝ) ^ 2 := by ring
      _ < (1 / 10 ^ 8 : ℝ) * (n : ℝ) ^ 2 := by
          have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
          nlinarith
      _ = ((n : ℝ) / 10 ^ 4) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

private lemma max_log_lb_of_card_ge {A P : Finset ℕ} (hA : AddSmooth A P)
    (hk : 1 ≤ P.card) (hn : 10 ^ 10 * P.card ^ 9 ≤ A.card) (hAne : A.Nonempty) :
    16 ≤ A.max' hAne ∧
      60000 * (P.card : ℝ) ^ 4 * Real.log 2 < Real.log (A.max' hAne : ℝ) := by
  set a_max := A.max' hAne
  have ha_max_ge16 : 16 ≤ a_max := by
    by_contra hlt
    push Not at hlt
    have hsub : A ⊆ Finset.Icc 1 15 := by
      intro a ha
      rw [Finset.mem_Icc]
      exact ⟨hA.2.1 a ha, (Finset.le_max' A a ha).trans (by omega)⟩
    have hcard_le15 : A.card ≤ 15 := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    have hk9 : 1 ≤ P.card ^ 9 := Nat.one_le_pow 9 P.card hk
    omega
  have hcard_max := card_le_of_max hA hAne (by omega : 2 ≤ a_max)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_max_pos : 0 < Real.log (a_max : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < a_max))
  have hkp1_le : (P.card : ℝ) + 1 ≤ 2 * (P.card : ℝ) := by
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hk
    linarith
  have hsq_nn : 0 ≤ (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 := sq_nonneg _
  have hn_le : (A.card : ℝ) ≤ 2 * (P.card : ℝ) * (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 :=
    hcard_max.trans (mul_le_mul_of_nonneg_right hkp1_le hsq_nn)
  have hn_ge : (10 ^ 10 : ℝ) * (P.card : ℝ) ^ 9 ≤ (A.card : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < P.card := by exact_mod_cast hk
  have hsq_ge : (5 * 10 ^ 9 : ℝ) * (P.card : ℝ) ^ 8 ≤ (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 := by
    have h1 : (10 ^ 10 : ℝ) * (P.card : ℝ) ^ 9 ≤
        2 * (P.card : ℝ) * (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 := hn_ge.trans hn_le
    have h2 : (2 * (P.card : ℝ)) * ((5 * 10 ^ 9 : ℝ) * (P.card : ℝ) ^ 8) ≤
        (2 * (P.card : ℝ)) * (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 := by
      calc (2 * (P.card : ℝ)) * ((5 * 10 ^ 9 : ℝ) * (P.card : ℝ) ^ 8)
          = (10 ^ 10 : ℝ) * (P.card : ℝ) ^ 9 := by ring
        _ ≤ 2 * (P.card : ℝ) * (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 := h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hsq_lt : (70000 * (P.card : ℝ) ^ 4) ^ 2 < (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 := by
    have hk8_pos : (0 : ℝ) < (P.card : ℝ) ^ 8 := pow_pos hk_pos 8
    calc (70000 * (P.card : ℝ) ^ 4) ^ 2
        = 4900000000 * (P.card : ℝ) ^ 8 := by ring
      _ < (5 * 10 ^ 9 : ℝ) * (P.card : ℝ) ^ 8 := by nlinarith
      _ ≤ (Real.log (a_max : ℝ) / Real.log 2 + 2) ^ 2 := hsq_ge
  have hlin_lt : 70000 * (P.card : ℝ) ^ 4 < Real.log (a_max : ℝ) / Real.log 2 + 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hk4_ge1 : (1 : ℝ) ≤ (P.card : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hk
    exact one_le_pow₀ this
  have hdiv_lt : 60000 * (P.card : ℝ) ^ 4 < Real.log (a_max : ℝ) / Real.log 2 := by linarith
  exact ⟨ha_max_ge16, (lt_div_iff₀ hlog2_pos).mp hdiv_lt⟩

private lemma min_log_gt_of_card_ge {A P : Finset ℕ} (hA : AddSmooth A P)
    (hk : 1 ≤ P.card) (hn : 10 ^ 10 * P.card ^ 9 ≤ A.card) (hAne : A.Nonempty) :
    Real.log (A.max' hAne : ℝ) < 4 * (P.card : ℝ) * Real.log (A.min' hAne : ℝ) := by
  classical
  set n := A.card
  set k := P.card
  set a_max := A.max' hAne
  set a_min := A.min' hAne
  obtain ⟨ha_max_ge16, hL_lb⟩ := max_log_lb_of_card_ge hA hk hn hAne
  set L := Real.log (a_max : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < a_max))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_ge10 : 10 ^ 10 ≤ n := by
    have hk9 : 1 ≤ k ^ 9 := Nat.one_le_pow 9 k hk
    omega
  set H := Real.exp (L / (2 * (k : ℝ)))
  have hH_ge1 : 1 ≤ H := Real.one_le_exp (div_nonneg hL_pos.le (by positivity))
  have hlogH : Real.log H = L / (2 * (k : ℝ)) := Real.log_exp _
  let A_lo : Finset ℕ := A.filter (fun (a : ℕ) => Real.log (a : ℝ) ≤ L / (2 * (k : ℝ)))
  let A_hi : Finset ℕ := A.filter (fun (a : ℕ) => L / (2 * (k : ℝ)) < Real.log (a : ℝ))
  let S := A_lo.image (fun a => a_max + a)
  have hA_lo_lt : ∀ a ∈ A_lo, a < a_max := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast hA.2.1 a ha.1
    have ha_max_pos : (0 : ℝ) < a_max := by exact_mod_cast (by omega : 0 < a_max)
    have hlog_lt : Real.log (a : ℝ) < Real.log (a_max : ℝ) := by
      have hdiv_lt : L / (2 * (k : ℝ)) < L := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      exact ha.2.trans_lt hdiv_lt
    exact_mod_cast (Real.log_lt_log_iff ha_pos ha_max_pos).mp hlog_lt
  have hS_smooth : ∀ s ∈ S, 0 < s ∧ s.primeFactors ⊆ P := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have hne : a_max ≠ a := (hA_lo_lt a ha).ne'
    have hmax_mem : a_max ∈ A := Finset.max'_mem A hAne
    exact ⟨Nat.add_pos_left (hA.2.1 a_max hmax_mem) _, hA.2.2 a_max hmax_mem a haA hne⟩
  have hS_int : ∀ s ∈ S, (a_max : ℝ) ≤ s ∧ (s : ℝ) ≤ a_max + H := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
    have haA : a ∈ A := (Finset.mem_filter.mp ha).1
    have ha_log : Real.log (a : ℝ) ≤ Real.log H := by
      rw [hlogH]; exact (Finset.mem_filter.mp ha).2
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast hA.2.1 a haA
    have hH_pos : 0 < H := by linarith
    have ha_le_H : (a : ℝ) ≤ H := (Real.log_le_log_iff ha_pos hH_pos).mp ha_log
    push_cast
    refine ⟨by linarith, by linarith⟩
  have hH_bound : 2 * (k : ℝ) * Real.log H ≤ Real.log (a_max : ℝ) := by
    rw [hlogH]
    have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hk_ne]
  have hS_lt : S.card < 4 * k :=
    short_interval_smooth_card_lt hA.1 hk hS_smooth ha_max_ge16 hH_ge1 hS_int hH_bound
  have hAlo_eq : A_lo.card = S.card := by
    symm
    refine Finset.card_image_of_injOn ?_
    intro a₁ _ a₂ _ heq
    dsimp only at heq
    omega
  have hAlo_lt : A_lo.card < 4 * k := hAlo_eq ▸ hS_lt
  have hpart : A_lo.card + A_hi.card = n := by
    have hunion : A_lo ∪ A_hi = A := by
      ext a
      simp only [A_lo, A_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha
        by_cases h : Real.log (a : ℝ) ≤ L / (2 * (k : ℝ))
        · left; exact ⟨ha, h⟩
        · right; exact ⟨ha, lt_of_not_ge h⟩
    have hdisj : Disjoint A_lo A_hi := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [A_lo, A_hi, Finset.mem_filter] at h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hAhi_erase_ge : n - 4 * k ≤ (A_hi.erase a_min).card := by
    have h1 : A_hi.card - 1 ≤ (A_hi.erase a_min).card := Finset.pred_card_le_card_erase
    omega
  by_contra hcontra
  push Not at hcontra
  have ha_min_mem : a_min ∈ A := Finset.min'_mem A hAne
  have hdom := sum_log_add_sub_logGcdP_le hA (a := a_min) (Xmax := a_max)
    ha_min_mem (fun b hb => Finset.le_max' A b hb)
  have hsub_erase : A_hi.erase a_min ⊆ A.erase a_min :=
    Finset.erase_subset_erase _ (Finset.filter_subset _ _)
  have hnn_term : ∀ b ∈ A.erase a_min, 0 ≤ Real.log ((a_min : ℝ) + b) - logGcdP P a_min b := by
    intro b hb
    have hbA : b ∈ A := Finset.mem_of_mem_erase hb
    have ha_min_pos : 0 < a_min := hA.2.1 a_min ha_min_mem
    have hle_sum : (a_min : ℝ) ≤ (a_min : ℝ) + b := by
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      linarith
    have h1 : logGcdP P a_min b ≤ Real.log (a_min : ℝ) := logGcdP_le_log_left P hA.1 ha_min_pos b
    have h2 : Real.log (a_min : ℝ) ≤ Real.log ((a_min : ℝ) + b) :=
      Real.log_le_log (by exact_mod_cast ha_min_pos) hle_sum
    linarith
  have hpt_hi : ∀ b ∈ A_hi.erase a_min,
      L / (4 * (k : ℝ)) ≤ Real.log ((a_min : ℝ) + b) - logGcdP P a_min b := by
    intro b hb
    rw [Finset.mem_erase, Finset.mem_filter] at hb
    have hb_log : L / (2 * (k : ℝ)) < Real.log (b : ℝ) := hb.2.2
    have ha_min_pos : 0 < a_min := hA.2.1 a_min ha_min_mem
    have hb_pos : 0 < b := hA.2.1 b hb.2.1
    have h1 : Real.log (b : ℝ) ≤ Real.log ((a_min : ℝ) + b) := by
      refine Real.log_le_log (by exact_mod_cast hb_pos) ?_
      have : (0 : ℝ) ≤ a_min := Nat.cast_nonneg _
      linarith
    have h2 : logGcdP P a_min b ≤ Real.log (a_min : ℝ) :=
      logGcdP_le_log_left P hA.1 ha_min_pos b
    have h3 : Real.log (a_min : ℝ) ≤ L / (4 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h4 : L / (2 * (k : ℝ)) - L / (4 * (k : ℝ)) = L / (4 * (k : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp [hk_ne]
      ring
    linarith
  have hlhs_ge : ((n - 4 * k : ℕ) : ℝ) * (L / (4 * (k : ℝ))) ≤
      ∑ b ∈ A.erase a_min, (Real.log ((a_min : ℝ) + b) - logGcdP P a_min b) := by
    calc ((n - 4 * k : ℕ) : ℝ) * (L / (4 * (k : ℝ)))
        ≤ ((A_hi.erase a_min).card : ℝ) * (L / (4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAhi_erase_ge) (by positivity)
      _ = ∑ _b ∈ A_hi.erase a_min, L / (4 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ A_hi.erase a_min, (Real.log ((a_min : ℝ) + b) - logGcdP P a_min b) :=
          Finset.sum_le_sum hpt_hi
      _ ≤ ∑ b ∈ A.erase a_min, (Real.log ((a_min : ℝ) + b) - logGcdP P a_min b) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_erase (fun b hb _ => hnn_term b hb)
  have h4k_le : 4 * k ≤ n / 2 := by
    have hk9_ge : k ≤ k ^ 9 := le_self_pow₀ hk (by omega)
    omega
  have hn_sub_ge : (n : ℝ) / 2 ≤ ((n - 4 * k : ℕ) : ℝ) := by
    have hnat : 2 * (4 * k) ≤ n := by omega
    have h2 : n ≤ 2 * (n - 4 * k) := by omega
    have hr : (n : ℝ) ≤ 2 * ((n - 4 * k : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hlhs_simple : (n : ℝ) * L / (8 * (k : ℝ)) ≤
      ∑ b ∈ A.erase a_min, (Real.log ((a_min : ℝ) + b) - logGcdP P a_min b) := by
    have h1 : (n : ℝ) * L / (8 * (k : ℝ)) = ((n : ℝ) / 2) * (L / (4 * (k : ℝ))) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp [hk_ne]
      ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hn_sub_ge (by positivity)).trans hlhs_ge
  have hlog2a_lt : Real.log (2 * (a_max : ℝ)) < 2 * L := by
    have ha_max_pos : (0 : ℝ) < a_max := by exact_mod_cast (by omega : 0 < a_max)
    rw [Real.log_mul (by norm_num) ha_max_pos.ne']
    have hk4_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk_ge1
    have hlog2_lt_L : Real.log 2 < L := by nlinarith
    linarith
  have hterm1_lt : ((n - 1 : ℕ) : ℝ) * Real.log 2 < (n : ℝ) * L / (16 * (k : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : ((n - 1 : ℕ) : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hlog2_pos.le
      exact_mod_cast Nat.sub_le n 1
    have hk4_ge_k : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk_ge1 (by omega)
    have h16k_lt : Real.log 2 * (16 * (k : ℝ)) < L := by nlinarith
    have h2 : (n : ℝ) * Real.log 2 < (n : ℝ) * (L / (16 * (k : ℝ))) := by
      refine mul_lt_mul_of_pos_left ?_ hn_pos
      exact (lt_div_iff₀ (by positivity)).mpr h16k_lt
    have h3 : (n : ℝ) * (L / (16 * (k : ℝ))) = (n : ℝ) * L / (16 * (k : ℝ)) := by ring
    linarith
  have hterm2_lt : (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) <
      (n : ℝ) * L / (16 * (k : ℝ)) := by
    set S := Real.sqrt (2 * (n : ℝ))
    have hS_bound : 2 + Real.log (2 * (n : ℝ)) ≤ 2 * S :=
      real_log_two_mul_le_two_sqrt (by omega : 1 ≤ n)
    have hS_lt := k_pow_four_mul_sqrt_lt hk hn
    have h1 : (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) ≤
        (k : ℝ) ^ 2 * (2 * S) * (2 * L) := by
      have h2n_nn : 0 ≤ 2 + Real.log (2 * (n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
        have := Real.log_nonneg h1
        linarith
      calc (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ))
          ≤ (k : ℝ) ^ 2 * (2 * S) * Real.log (2 * (a_max : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_bound (by positivity))
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * a_max)))
        _ ≤ (k : ℝ) ^ 2 * (2 * S) * (2 * L) :=
            mul_le_mul_of_nonneg_left hlog2a_lt.le (by positivity)
    have hk_le_k4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk_ge1 (by omega : 3 ≤ 4)
    have hk_sq_S : 4 * (k : ℝ) ^ 3 * S < 4 * ((n : ℝ) / 10 ^ 4) := by
      have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
      have hmul : 4 * (k : ℝ) ^ 3 * S ≤ 4 * (k : ℝ) ^ 4 * S := by nlinarith
      linarith
    have h2 : (k : ℝ) ^ 2 * (2 * S) * (2 * L) = (4 * (k : ℝ) ^ 3 * S) * (L / (k : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp [hk_ne]
      ring
    have h3 : (4 * (k : ℝ) ^ 3 * S) * (L / (k : ℝ)) < (4 * ((n : ℝ) / 10 ^ 4)) * (L / (k : ℝ)) :=
      mul_lt_mul_of_pos_right hk_sq_S (div_pos hL_pos hk_pos)
    have h4 : (4 * ((n : ℝ) / 10 ^ 4)) * (L / (k : ℝ)) < (n : ℝ) * L / (16 * (k : ℝ)) := by
      have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hpos_nk : 0 < (n : ℝ) * L / (k : ℝ) := div_pos (mul_pos hn_pos_r hL_pos) hk_pos
      have heq1 : (4 * ((n : ℝ) / 10 ^ 4)) * (L / (k : ℝ)) = (4 / 10 ^ 4 : ℝ) * ((n : ℝ) * L / (k : ℝ)) := by ring
      have heq2 : (n : ℝ) * L / (16 * (k : ℝ)) = (1 / 16 : ℝ) * ((n : ℝ) * L / (k : ℝ)) := by ring
      rw [heq1, heq2]
      nlinarith
    linarith
  have hdom' : ∑ b ∈ A.erase a_min, (Real.log ((a_min : ℝ) + b) - logGcdP P a_min b) ≤
      ((n - 1 : ℕ) : ℝ) * Real.log 2 +
        (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) := hdom
  have hsum_eq : (n : ℝ) * L / (16 * (k : ℝ)) + (n : ℝ) * L / (16 * (k : ℝ)) =
      (n : ℝ) * L / (8 * (k : ℝ)) := by ring
  linarith

theorem card_lt_of_addSmooth {A P : Finset ℕ} (hA : AddSmooth A P) (hA2 : 2 ≤ A.card) :
    1 ≤ P.card ∧ A.card < 10 ^ 10 * P.card ^ 9 := by
  classical
  have hPk : 1 ≤ P.card := by
    by_contra h0
    push Not at h0
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (by omega)
    have h1lt : 1 < A.card := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp h1lt
    have ha_pos := hA.2.1 a ha
    have hb_pos := hA.2.1 b hb
    have hge2 : 2 ≤ a + b := by omega
    have hmem : (a + b).minFac ∈ (a + b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
    have hsub := hA.2.2 a ha b hb hab hmem
    rw [hP0] at hsub
    exact Finset.notMem_empty _ hsub
  refine ⟨hPk, ?_⟩
  by_contra hN
  push Not at hN
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A', hA'_card, hA', hzero⟩ := scale_addSmooth hA hAne
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  have hN' : 10 ^ 10 * P.card ^ 9 ≤ A'.card := by omega
  set n := A'.card
  set k := P.card
  set a_max := A'.max' hA'ne
  set a_min := A'.min' hA'ne
  obtain ⟨ha_max_ge16, hL_lb⟩ := max_log_lb_of_card_ge hA' hPk hN' hA'ne
  have hL_lt := min_log_gt_of_card_ge hA' hPk hN' hA'ne
  set L := Real.log (a_max : ℝ)
  set z := Real.log (a_min : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hPk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hPk
  have hz_lb : 15000 * (k : ℝ) ^ 3 * Real.log 2 < z := by
    have h1 : 60000 * (k : ℝ) ^ 4 * Real.log 2 < 4 * (k : ℝ) * z := hL_lb.trans hL_lt
    have h2 : (4 * (k : ℝ)) * (15000 * (k : ℝ) ^ 3 * Real.log 2) < (4 * (k : ℝ)) * z := by
      calc (4 * (k : ℝ)) * (15000 * (k : ℝ) ^ 3 * Real.log 2)
          = 60000 * (k : ℝ) ^ 4 * Real.log 2 := by ring
        _ < 4 * (k : ℝ) * z := h1
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  have hz_pos : 0 < z := lt_trans (by positivity) hz_lb
  have hlog2a_lt : Real.log (2 * (a_max : ℝ)) < 5 * (k : ℝ) * z := by
    have ha_max_pos : (0 : ℝ) < a_max := by exact_mod_cast (by omega : 0 < a_max)
    rw [Real.log_mul (by norm_num) ha_max_pos.ne']
    have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
    have hlog2_lt_z : Real.log 2 < z := by nlinarith
    have h1 : Real.log 2 + L < (1 + 4 * (k : ℝ)) * z := by linarith
    have h2 : (1 + 4 * (k : ℝ)) * z ≤ 5 * (k : ℝ) * z := by nlinarith
    linarith
  have h_upper : ∑ b ∈ A', ∑ p ∈ P, ((b.factorization p : ℕ) : ℝ) * Real.log p ≤
      (k : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.log 2 +
        (k : ℝ) ^ 3 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) := by
    rw [Finset.sum_comm]
    have hper_p : ∀ p ∈ P,
        ∑ b ∈ A', ((b.factorization p : ℕ) : ℝ) * Real.log p ≤
          ((n - 1 : ℕ) : ℝ) * Real.log 2 +
            (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) := by
      intro p hp
      obtain ⟨a_p, ha_p, hap0⟩ := hzero p hp
      have hsplit : ∑ b ∈ A', ((b.factorization p : ℕ) : ℝ) * Real.log p =
          ∑ b ∈ A'.erase a_p, ((b.factorization p : ℕ) : ℝ) * Real.log p := by
        rw [← Finset.add_sum_erase A' (fun b => ((b.factorization p : ℕ) : ℝ) * Real.log p) ha_p]
        simp [hap0]
      rw [hsplit]
      have hpt : ∀ b ∈ A'.erase a_p,
          ((b.factorization p : ℕ) : ℝ) * Real.log p ≤
            Real.log ((a_p : ℝ) + b) - logGcdP P a_p b := by
        intro b hb
        rw [Finset.mem_erase] at hb
        have hb_pos : 0 < b := hA'.2.1 b hb.2
        have hap_pos : 0 < a_p := hA'.2.1 a_p ha_p
        have hgcd_le := logGcdP_le_log_sub_of_factorization_eq_zero P hA'.1 hp hap0 hb_pos
        have hlog_le : Real.log (b : ℝ) ≤ Real.log ((a_p : ℝ) + b) := by
          refine Real.log_le_log (by exact_mod_cast hb_pos) ?_
          have : (0 : ℝ) ≤ a_p := Nat.cast_nonneg _
          linarith
        linarith
      calc ∑ b ∈ A'.erase a_p, ((b.factorization p : ℕ) : ℝ) * Real.log p
          ≤ ∑ b ∈ A'.erase a_p, (Real.log ((a_p : ℝ) + b) - logGcdP P a_p b) :=
            Finset.sum_le_sum hpt
        _ ≤ ((n - 1 : ℕ) : ℝ) * Real.log 2 +
              (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) :=
            sum_log_add_sub_logGcdP_le hA' ha_p (fun b hb => Finset.le_max' A' b hb)
    calc ∑ p ∈ P, ∑ b ∈ A', ((b.factorization p : ℕ) : ℝ) * Real.log p
        ≤ ∑ _p ∈ P, (((n - 1 : ℕ) : ℝ) * Real.log 2 +
            (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ))) :=
          Finset.sum_le_sum hper_p
      _ = (k : ℝ) * (((n - 1 : ℕ) : ℝ) * Real.log 2 +
            (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (k : ℝ) * ((n - 1 : ℕ) : ℝ) * Real.log 2 +
            (k : ℝ) ^ 3 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) := by ring
  have h_lower : ((n - 1 : ℕ) : ℝ) * z ≤
      ((n - 1 : ℕ) : ℝ) * Real.log 2 +
        (k : ℝ) ^ 2 * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) +
        ∑ b ∈ A', ∑ p ∈ P, ((b.factorization p : ℕ) : ℝ) * Real.log p := by
    have ha_min_mem : a_min ∈ A' := Finset.min'_mem A' hA'ne
    have hdom := sum_log_add_sub_logGcdP_le hA' (a := a_min) (Xmax := a_max)
      ha_min_mem (fun b hb => Finset.le_max' A' b hb)
    have hsum_split : ∑ b ∈ A'.erase a_min, (Real.log ((a_min : ℝ) + b) - logGcdP P a_min b) =
        ∑ b ∈ A'.erase a_min, Real.log ((a_min : ℝ) + b) -
          ∑ b ∈ A'.erase a_min, logGcdP P a_min b := by
      rw [Finset.sum_sub_distrib]
    have h_lb1 : ((n - 1 : ℕ) : ℝ) * z ≤ ∑ b ∈ A'.erase a_min, Real.log ((a_min : ℝ) + b) := by
      calc ((n - 1 : ℕ) : ℝ) * z
          = ((A'.erase a_min).card : ℝ) * z := by rw [Finset.card_erase_of_mem ha_min_mem]
        _ = ∑ _b ∈ A'.erase a_min, z := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ A'.erase a_min, Real.log ((a_min : ℝ) + b) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have ha_min_pos : 0 < a_min := hA'.2.1 a_min ha_min_mem
            refine Real.log_le_log (by exact_mod_cast ha_min_pos) ?_
            have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
            linarith
    have h_gcd_ub : ∑ b ∈ A'.erase a_min, logGcdP P a_min b ≤
        ∑ b ∈ A', ∑ p ∈ P, ((b.factorization p : ℕ) : ℝ) * Real.log p := by
      calc ∑ b ∈ A'.erase a_min, logGcdP P a_min b
          ≤ ∑ b ∈ A'.erase a_min, ∑ p ∈ P, ((b.factorization p : ℕ) : ℝ) * Real.log p :=
            Finset.sum_le_sum fun b _ => logGcdP_le_sum_right P hA'.1 a_min b
        _ ≤ ∑ b ∈ A', ∑ p ∈ P, ((b.factorization p : ℕ) : ℝ) * Real.log p := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
            intro b _ _
            refine Finset.sum_nonneg fun p hp => ?_
            exact mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (hA'.1 p hp).one_lt.le))
    linarith
  have hcomb : ((n - 1 : ℕ) : ℝ) * z ≤
      ((k : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) * Real.log 2 +
        ((k : ℝ) ^ 3 + (k : ℝ) ^ 2) * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) := by
    linarith
  have hn_ge10 : 10 ^ 10 ≤ n := by
    have hk9 : 1 ≤ k ^ 9 := Nat.one_le_pow 9 k hPk
    omega
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hterm1 : ((k : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) * Real.log 2 <
      ((n - 1 : ℕ) : ℝ) * z / 2 := by
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := le_self_pow₀ hk_ge1 (by omega)
    have h4k_lt : 4 * (k : ℝ) * Real.log 2 < z := by nlinarith
    have hmul : 2 * (k : ℝ) * Real.log 2 < z / 2 := by linarith
    calc ((k : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) * Real.log 2
        ≤ (2 * (k : ℝ)) * ((n - 1 : ℕ) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hk1_le hnm1_pos.le) hlog2_pos.le
      _ = ((n - 1 : ℕ) : ℝ) * (2 * (k : ℝ) * Real.log 2) := by ring
      _ < ((n - 1 : ℕ) : ℝ) * (z / 2) := mul_lt_mul_of_pos_left hmul hnm1_pos
      _ = ((n - 1 : ℕ) : ℝ) * z / 2 := by ring
  have hterm2 : ((k : ℝ) ^ 3 + (k : ℝ) ^ 2) * (2 + Real.log (2 * (n : ℝ))) *
        Real.log (2 * (a_max : ℝ)) <
      ((n - 1 : ℕ) : ℝ) * z / 2 := by
    set S := Real.sqrt (2 * (n : ℝ))
    have hS_bound : 2 + Real.log (2 * (n : ℝ)) ≤ 2 * S :=
      real_log_two_mul_le_two_sqrt (by omega : 1 ≤ n)
    have hS_lt := k_pow_four_mul_sqrt_lt hPk hN'
    have hk2_le_k3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk_ge1 (by omega : 2 ≤ 3)
    have hk3_le : (k : ℝ) ^ 3 + (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 3 := by linarith
    have h2n_nn : 0 ≤ 2 + Real.log (2 * (n : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
      have := Real.log_nonneg h1
      linarith
    have hlog2a_nn : 0 ≤ Real.log (2 * (a_max : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * a_max))
    have hstep1 : ((k : ℝ) ^ 3 + (k : ℝ) ^ 2) * (2 + Real.log (2 * (n : ℝ))) *
          Real.log (2 * (a_max : ℝ)) ≤
        (2 * (k : ℝ) ^ 3) * (2 * S) * (5 * (k : ℝ) * z) := by
      calc ((k : ℝ) ^ 3 + (k : ℝ) ^ 2) * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ))
          ≤ (2 * (k : ℝ) ^ 3) * (2 + Real.log (2 * (n : ℝ))) * Real.log (2 * (a_max : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hk3_le h2n_nn) hlog2a_nn
        _ ≤ (2 * (k : ℝ) ^ 3) * (2 * S) * Real.log (2 * (a_max : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_bound (by positivity)) hlog2a_nn
        _ ≤ (2 * (k : ℝ) ^ 3) * (2 * S) * (5 * (k : ℝ) * z) :=
            mul_le_mul_of_nonneg_left hlog2a_lt.le (by positivity)
    have hstep2 : (2 * (k : ℝ) ^ 3) * (2 * S) * (5 * (k : ℝ) * z) =
        20 * ((k : ℝ) ^ 4 * S) * z := by ring
    have hstep3 : 20 * ((k : ℝ) ^ 4 * S) * z < 20 * ((n : ℝ) / 10 ^ 4) * z := by
      nlinarith
    have hstep4 : 20 * ((n : ℝ) / 10 ^ 4) * z < ((n - 1 : ℕ) : ℝ) * z / 2 := by
      have hn_le_nm1 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n - 1) := by omega
        exact_mod_cast hnat
      have hnum : 20 * ((n : ℝ) / 10 ^ 4) < ((n - 1 : ℕ) : ℝ) / 2 := by linarith
      nlinarith
    linarith
  linarith

theorem erdos_126_proof (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card }
      (f n)) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  have hfn_lb : ∀ n, 3 ≤ n → n ≤ 10 ^ 10 * (f n + 1) ^ 9 := by
    intro n hn3
    by_contra hlt
    push Not at hlt
    have hmem : f n + 1 ∈ { m | ∀ (A : Finset ℕ), A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card } := by
      intro A hAc
      let P := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors
      let A₀ := A.erase 0
      have hprod_ne : (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        rintro ⟨a, b⟩ hab
        rw [Finset.mem_offDiag] at hab
        rcases hab with ⟨_, _, hab_ne⟩
        dsimp only
        omega
      have hA₀ : AddSmooth A₀ P := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp; exact Nat.prime_of_mem_primeFactors hp
        · intro a ha
          have hne0 := (Finset.mem_erase.mp ha).1
          omega
        · intro a ha b hb hab
          have hab_off : (a, b) ∈ A.offDiag :=
            Finset.mem_offDiag.mpr ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩
          have hdvd : a + b ∣ ∏ ⟨x, y⟩ ∈ A.offDiag, (x + y) :=
            Finset.dvd_prod_of_mem (fun ⟨x, y⟩ => x + y) hab_off
          exact Nat.primeFactors_mono hdvd hprod_ne
      have hA₀_ge : n - 1 ≤ A₀.card := by
        dsimp [A₀]
        rw [← hAc]
        exact Finset.pred_card_le_card_erase (a := 0) (s := A)
      have hA₀_card : 2 ≤ A₀.card := by omega
      obtain ⟨_, hlt_A₀⟩ := card_lt_of_addSmooth hA₀ hA₀_card
      have h_n_le : n ≤ 10 ^ 10 * P.card ^ 9 := by omega
      have hpow_lt : (f n + 1) ^ 9 < P.card ^ 9 := by nlinarith
      have h_lt_P : f n + 1 < P.card := by
        by_contra hge
        push Not at hge
        exact absurd (Nat.pow_le_pow_left hge 9) (not_le_of_gt hpow_lt)
      exact h_lt_P.le
    have hle : f n + 1 ≤ f n := (hf n).2 hmem
    omega
  rw [Filter.tendsto_atTop_atTop]
  intro C
  set C₁ := max C 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC_le : C ≤ C₁ := le_max_left _ _
  set K : ℝ := 10 ^ 10 * (C₁ + 1) ^ 9 * (Nat.factorial 10 : ℝ)
  have hK_pos : 0 < K := by positivity
  set N := max (Nat.ceil (Real.exp 1) + 3) (Nat.ceil (Real.exp (2 * K)))
  refine ⟨N, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (by omega : 3 ≤ Nat.ceil (Real.exp 1) + 3)
    (le_trans (le_max_left _ _) hn)
  have hexp1_le : Real.exp 1 ≤ (n : ℝ) := by
    have hceil : Nat.ceil (Real.exp 1) ≤ n :=
      le_trans (by omega) (le_trans (le_max_left _ _) hn)
    exact Nat.le_of_ceil_le hceil
  have hexp2K_le : Real.exp (2 * K) ≤ (n : ℝ) := by
    have hceil : Nat.ceil (Real.exp (2 * K)) ≤ n := le_trans (le_max_right _ _) hn
    exact Nat.le_of_ceil_le hceil
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h := (Real.log_le_log_iff (Real.exp_pos 1) hn_pos).mpr hexp1_le
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge1
  have hlog_ge2K : 2 * K ≤ Real.log (n : ℝ) := by
    have h := (Real.log_le_log_iff (Real.exp_pos _) hn_pos).mpr hexp2K_le
    rwa [Real.log_exp] at h
  have hK_lt_log : K < Real.log (n : ℝ) := by linarith
  have hfac_exp : (Real.log (n : ℝ)) ^ 10 / (Nat.factorial 10 : ℝ) ≤ (n : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) hlog_pos.le 10
    rwa [Real.exp_log hn_pos] at h
  have hfac_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  have hlog9_pos : 0 < (Real.log (n : ℝ)) ^ 9 := pow_pos hlog_pos 9
  have hpow9_lt : 10 ^ 10 * ((C₁ + 1) * Real.log (n : ℝ)) ^ 9 <
      10 ^ 10 * ((f n : ℝ) + 1) ^ 9 := by
    have h1 : 10 ^ 10 * ((C₁ + 1) * Real.log (n : ℝ)) ^ 9 =
        (K / (Nat.factorial 10 : ℝ)) * (Real.log (n : ℝ)) ^ 9 := by
      dsimp [K]
      field_simp [hfac_pos.ne']
    have h2 : (K / (Nat.factorial 10 : ℝ)) * (Real.log (n : ℝ)) ^ 9 <
        (Real.log (n : ℝ) / (Nat.factorial 10 : ℝ)) * (Real.log (n : ℝ)) ^ 9 := by
      refine mul_lt_mul_of_pos_right ?_ hlog9_pos
      exact div_lt_div_of_pos_right hK_lt_log hfac_pos
    have h3 : (Real.log (n : ℝ) / (Nat.factorial 10 : ℝ)) * (Real.log (n : ℝ)) ^ 9 =
        (Real.log (n : ℝ)) ^ 10 / (Nat.factorial 10 : ℝ) := by ring
    have h4 : (n : ℝ) ≤ 10 ^ 10 * ((f n : ℝ) + 1) ^ 9 := by
      exact_mod_cast hfn_lb n hn3
    linarith
  have h9_lt : ((C₁ + 1) * Real.log (n : ℝ)) ^ 9 < ((f n : ℝ) + 1) ^ 9 := by linarith
  have h_lin_lt : (C₁ + 1) * Real.log (n : ℝ) < (f n : ℝ) + 1 :=
    lt_of_pow_lt_pow_left₀ 9 (by positivity) h9_lt
  have hC_mul_lt : C * Real.log (n : ℝ) < (f n : ℝ) := by
    have h1 : C * Real.log (n : ℝ) ≤ C₁ * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le hlog_pos.le
    linarith
  exact (le_div_iff₀ hlog_pos).mpr hC_mul_lt.le

end Erdos126
