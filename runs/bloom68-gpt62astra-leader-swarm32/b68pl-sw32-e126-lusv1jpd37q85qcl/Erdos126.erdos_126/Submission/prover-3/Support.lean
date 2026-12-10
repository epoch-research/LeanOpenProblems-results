import Submission.Basic
/-! Prime support, the minimum, and its limiting growth. -/
namespace Erdos126
lemma offDiag_prod_pos (A : Finset ℕ) : 0 < ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b) := by
  apply Nat.pos_of_ne_zero
  refine Finset.prod_ne_zero_iff.mpr ?_
  rintro ⟨a,b⟩ h
  have hab := (Finset.mem_offDiag.mp h).2.2
  change a ≠ b at hab
  dsimp; omega
lemma primeFactors_add_subset_primeSet {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : (a+b).primeFactors ⊆ primeSet A := by
  apply Nat.primeFactors_mono _ (offDiag_prod_pos A).ne'
  exact Finset.dvd_prod_of_mem (fun ⟨x,y⟩ => x+y) (show (a,b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩)
lemma primeFactors_nsum_subset_primeSet {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : (nsum a b).primeFactors ⊆ primeSet A := by
  refine Finset.Subset.trans (Nat.primeFactors_mono ?_ (by omega : a+b ≠ 0)) (primeFactors_add_subset_primeSet ha hb hab)
  exact Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
theorem exists_primeSet_minimizer {f : ℕ → ℕ} (hf : ∀ n,
    IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ (primeSet A).card} (f n))
    (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ (primeSet A).card = f n := by
  by_contra! hn
  have hle : f n + 1 ≤ f n := (hf n).2 (show f n + 1 ∈
      {m | ∀ A : Finset ℕ, A.card = n → m ≤ (primeSet A).card} from by
    intro A hA
    have hmin := (hf n).1 A hA
    have hne := hn A hA
    omega)
  omega
theorem cardinality_bound_of_maximal {C : ℕ} {f : ℕ → ℕ}
    (h : ∀ A : Finset ℕ, A.card ≤ C * ((primeSet A).card + 1)^3)
    (hf : ∀ n, IsGreatest {m | ∀ A : Finset ℕ, A.card = n → m ≤ (primeSet A).card} (f n)) (n : ℕ) : n ≤ C * (f n + 1)^3 := by
  obtain ⟨A,hA,hfA⟩ := exists_primeSet_minimizer hf n
  simpa only [hA,hfA] using h A
theorem card_bound_of_positive (hpos : ∀ (A S : Finset ℕ),
    (∀ a ∈ A, 0 < a) → (∀ p ∈ S, p.Prime) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (nsum a b).primeFactors ⊆ S) →
    A.card ≤ 300 * (S.card + 1)^3) (A : Finset ℕ) :
    A.card ≤ 301 * ((primeSet A).card + 1)^3 := by
  have h := hpos (A.erase 0) (primeSet A)
    (fun _ ha ↦ Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
    (fun _ ha _ hb hab ↦ primeFactors_nsum_subset_primeSet (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
  have hcard : A.card - 1 ≤ (A.erase 0).card := Finset.pred_card_le_card_erase
  have hpow : 0 < ((primeSet A).card + 1)^3 := by positivity
  omega
open Filter
theorem polyLimit {C : ℕ} {f : ℕ → ℕ} (h : ∀ n, n ≤ C * (f n + 1)^3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro b
  by_cases hb : 0 < b
  · have hpos : (0 : ℝ) < 16 * ((C : ℝ) + 1) * b ^ 3 := by positivity
    have hl := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (one_div_pos.mpr hpos)
    have hl' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl
    filter_upwards [hl', eventually_ge_atTop (C + 2)] with n hn hnC
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hf : 1 ≤ f n := by
      have hn := h n
      by_contra! h'
      have : f n = 0 := by omega
      simp [this] at hn; omega
    have hf' : (1 : ℝ) ≤ f n := by exact_mod_cast hf
    change ‖Real.log (n : ℝ) ^ 3‖ ≤ (1 / _) * ‖(n : ℝ)‖ at hn
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog.le 3), Real.norm_natCast,
      one_div, mul_comm, ← div_eq_mul_inv] at hn
    have hsmall := (le_div_iff₀ hpos).mp hn
    apply (le_div_iff₀ hlog).mpr
    by_contra! hbig
    have hpow : (((f n : ℝ) + 1) ^ 3) ≤ (2 * b * Real.log (n : ℝ)) ^ 3 := by
      gcongr; linarith
    have hsur : (n : ℝ) ≤ ((C : ℝ) + 1) * ((f n : ℝ) + 1)^3 := by
      calc (n : ℝ) ≤ C * ((f n : ℝ) + 1)^3 := by exact_mod_cast h n
           _ ≤ _ := by gcongr; linarith
    have hlarge := hsur.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    nlinarith only [hsmall, hlarge, hn1]
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact (le_of_not_gt hb).trans (div_nonneg (Nat.cast_nonneg _) hlog.le)
end Erdos126
