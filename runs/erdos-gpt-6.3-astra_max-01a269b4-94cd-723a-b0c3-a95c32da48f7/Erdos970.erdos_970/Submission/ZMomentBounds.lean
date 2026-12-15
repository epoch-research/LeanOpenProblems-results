import Submission.ZMomentChar

/-!
# Uniform bounds for the off-diagonal terms

Only the prime divisors of a single, polynomially bounded, nonzero integer
can occur for a fixed off-diagonal tuple. We do not need a lower bound on
the length scale `P` to control their number. Separately, the sum of all
weights is small by sparsity and a harmonic sum estimate.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.MomentAux
open Real Finset Filter

/-- If there are `r` distinct prime divisors, their product is at least `2^r`
and divides the integer. Thus we lose only a logarithm. -/
private lemma few_prime_factors (d : ℕ) (hd : 0 < d) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℕ, u ≠ 0 → (u : ℝ) ≤ T^d →
      (u.primeFactors.card : ℝ) ≤ T := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  filter_upwards [eventually_ge_atTop (1 : ℝ),
      Real.isLittleO_log_id_atTop.bound (div_pos h2 hd')] with T hT hlog
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hT),
    abs_of_nonneg (zero_le_one.trans hT)] at hlog
  intro u hu huT
  have hpow : 2 ^ u.primeFactors.card ≤ u := by
    refine (pow_card_le_prod u.primeFactors id 2 ?_).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) (Nat.prod_primeFactors_dvd u))
    exact fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow' : (2 : ℝ) ^ u.primeFactors.card ≤ u := by exact_mod_cast hpow
  have h := log_le_log (by positivity) (hpow'.trans huT)
  rw [log_pow, log_pow] at h
  apply (mul_le_mul_iff_left₀ h2).mp
  calc
    _ ≤ d * log T := h
    _ ≤ (d : ℝ) * (log 2 / d * T) := mul_le_mul_of_nonneg_left hlog hd'.le
    _ = _ := by field_simp

variable {T P : ℝ} {c n : ℕ} {S : Finset ℕ} {v : ℕ → ℝ}

private lemma tuple_denoms (hS : S ⊆ seg (T^c))
    {f : Fin n → ℕ × ℤ} (hf : f ∈ tuple (terms S P) n) (i : Fin n) :
    0 < (f i).1 ∧ ((f i).1 : ℝ) ≤ T^c :=
  mem_seg.mp (hS (mem_product.mp (Fintype.mem_piFinset.mp hf i)).1)

/-- A coarse bound suffices: each coordinate has `m ≤ T^c`, `|h| ≤ 2T^c`.
We even allow `n` factors in the product omitting one coordinate. -/
private lemma numer_bound (hT : 1 ≤ T) (hnT : 2 * (n : ℝ) ≤ T)
    (hP : 1 < P) (hPT : P ≤ T^c) (hS : S ⊆ seg (T^c))
    {f : Fin n → ℕ × ℤ} (hf : f ∈ tuple (terms S P) n) :
    ((numer f).natAbs : ℝ) ≤ T^(c*n + c + 1) := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hh (i : Fin n) : |((f i).2 : ℝ)| ≤ 2 * T^c := by
    have hi := (mem_product.mp (Fintype.mem_piFinset.mp hf i)).2
    have habs : |(f i).2| ≤ (⌊2*P⌋₊ : ℤ) := abs_le.mpr (mem_Icc.mp (mem_erase.mp hi).2)
    calc
      _ ≤ (⌊2*P⌋₊ : ℝ) := by exact_mod_cast habs
      _ ≤ 2 * P := Nat.floor_le (by linarith)
      _ ≤ _ := by gcongr
  have hprod (i : Fin n) : (∏ j ∈ univ.erase i, ((f j).1 : ℝ)) ≤ (T^c)^n := by
    calc
      _ ≤ ∏ _j ∈ univ.erase i, T^c :=
        prod_le_prod (fun _ _ ↦ Nat.cast_nonneg _) (fun j _ ↦ (tuple_denoms hS hf j).2)
      _ = (T^c) ^ (univ.erase i).card := prod_const _
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hT) (card_erase_le.trans (by simp))
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, numer]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, 2 * T^c * (T^c)^n := by
      refine sum_le_sum fun i _ ↦ ?_
      have hp0 : 0 ≤ ∏ j ∈ univ.erase i, ((f j).1 : ℝ) :=
        prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      rw [abs_mul, abs_of_nonneg hp0]
      exact mul_le_mul (hh i) (hprod i) hp0 (by positivity)
    _ = 2 * (n : ℝ) * T^c * (T^c)^n := by simp; ring
    _ ≤ T * T^c * (T^c)^n := by gcongr
    _ = _ := by rw [pow_add, pow_add, pow_mul, pow_one]; ring

/-- A non-diagonal tuple is active at at most `T` primes, uniformly over
all admissible blocks, term sets and tuples. -/
lemma few_primes (c n : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∀ P : ℝ, 1 < P → P ≤ T^c → ∀ S : Finset ℕ, S ⊆ seg (T^c) →
    ∀ f ∈ tuple (terms S P) n, (∑ i, freq (f i)) ≠ 0 →
      (((block P).filter fun p ↦ p ∣ (numer f).natAbs).card : ℝ) ≤ T := by
  filter_upwards [few_prime_factors (c*n + c + 1) (by omega),
      eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * (n : ℝ))] with T hcount hT hnT
  intro P hP hPT S hS f hf hne
  have hu : (numer f).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr
    ((numer_eq_zero_iff f (fun i ↦ (tuple_denoms hS hf i).1)).not.mpr hne)
  refine le_trans ?_ (hcount _ hu (numer_bound hT hnT hP hPT hS hf))
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro p hp
  obtain ⟨hpP, hpu⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(mem_pr.mp hpP).1, hpu, hu⟩

/-- The positive and negative frequencies each give one harmonic sum. -/
private lemma harmonic_signed (N : ℕ) :
    (∑ h ∈ (Icc (-(N:ℤ)) (N:ℤ)).erase 0, (h.natAbs:ℝ)⁻¹) = 2 * (harmonic N:ℝ) := by
  rw [← sum_filter_add_sum_filter_not _ (fun h ↦ 0 < h), two_mul]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  congr 1
  · refine sum_nbij' Int.natAbs (fun k : ℕ ↦ (k:ℤ)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;>
      simp only [mem_filter, mem_erase, mem_Icc] <;> intros <;> omega
  · refine sum_nbij' Int.natAbs (fun k : ℕ ↦ -(k:ℤ)) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;>
      simp only [mem_filter, mem_erase, mem_Icc] <;> intros <;> omega

private lemma harmonic_bound (hT : 1 ≤ T) (hc : 6 + 2 * (c : ℝ) ≤ T)
    (hP : 1 < P) (hPT : P ≤ T^c) :
    2 * (harmonic ⌊2*P⌋₊ : ℝ) ≤ T^2 := by
  have hT0 := zero_lt_one.trans_le hT
  have hlog : log (2 * P) ≤ 2 + c * T := by
    calc
      _ ≤ log (2 * T^c) := log_le_log (by linarith) (by gcongr)
      _ = log 2 + c * log T := by rw [log_mul (by norm_num) (by positivity), log_pow]
      _ ≤ _ := add_le_add (log_le_self (by norm_num))
        (mul_le_mul_of_nonneg_left (log_le_self hT0.le) (Nat.cast_nonneg c))
  calc
    _ ≤ 2 * (1 + log (2 * P)) := by
      exact mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log _ (by linarith)) (by norm_num)
    _ ≤ (6 + 2 * (c : ℝ)) * T := by linarith
    _ ≤ T^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hc hT0.le

lemma weight_nonneg (hv : Sparse T S v) {i : ℕ × ℤ} (hi : i ∈ terms S P) : 0 ≤ wt v i :=
  div_nonneg (hv.1 _ (mem_product.mp hi).1) (Nat.cast_nonneg _)

/-- `Sparse` applied to the empty subset gives `∑ v ≤ T`. The extra
harmonic factor from summing in `h` costs at most `T²`. -/
lemma weight_bound (hT : 1 ≤ T) (hc : 6 + 2 * (c : ℝ) ≤ T)
    (hP : 1 < P) (hPT : P ≤ T^c) (hv : Sparse T S v) :
    ∑ i ∈ terms S P, wt v i ≤ T^3 := by
  have hvsum : ∑ m ∈ S, v m ≤ T := by simpa using hv.2 ∅
  calc
    _ = (∑ m ∈ S, v m) * (2 * (harmonic ⌊2*P⌋₊ : ℝ)) := by
      rw [terms, sum_product, ← harmonic_signed, sum_mul_sum]
      simp only [wt, div_eq_mul_inv]
    _ ≤ (∑ m ∈ S, v m) * T^2 :=
      mul_le_mul_of_nonneg_left (harmonic_bound hT hc hP hPT) (sum_nonneg hv.1)
    _ ≤ T * T^2 := mul_le_mul_of_nonneg_right hvsum (sq_nonneg _)
    _ = T^3 := by ring

end E970.Zip.MomentAux
