import Submission.PrimeDistribution
import Submission.RoughPairs
import Mathlib.NumberTheory.Chebyshev

/-!
Sifting the Beatty values at prime inputs. For each irrational slope > 1
we obtain arbitrarily large primes with a bound on the number of prime
factors of the image, counting multiplicities.
-/

noncomputable section
set_option exponentiation.threshold 8192
namespace Erdos972
open Finset Fourier

namespace Sieve
variable {T z : ℕ} {α : ℝ}

private lemma log_est {t : ℝ} (ht : 2 ≤ t) :
    Real.log (t^1499) ≤ 1500*t ∧ Real.log (t^1499 + 1) ≤ 1500*t := by
  have he : Real.log (t^1500) ≤ 1500*t := by
    rw [Real.log_pow]
    norm_num
    exact Real.log_le_self (by linarith)
  have ht₁ : 1 ≤ t := by linarith
  have h : t^1499 + 1 ≤ t^1500 := by
    calc
      _ ≤ t^1499 + t^1499 := add_le_add_right (one_le_pow₀ ht₁) _
      _ = 2*t^1499 := (two_mul _).symm
      _ ≤ t*t^1499 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = t^1500 := (pow_succ' t 1499).symm
  exact ⟨(Real.log_le_log (by positivity) (le_trans (le_add_of_nonneg_right zero_le_one) h)).trans he,
    (Real.log_le_log (by positivity) h).trans he⟩

lemma prime_card_lower (hT : 10000 ≤ T) : T^1493 ≤ #(primes T) := by
  have ht : 1 < T := by omega
  have ht₁ : (10000:ℝ) ≤ T := by exact_mod_cast hT
  have ht₂ : (1:ℝ) ≤ T := by linarith
  have h₁ : T^1499 < T^1500 := Nat.pow_lt_pow_right ht (by decide)
  have h₂ : (T^1499).primeCounting ≤ #(primes T) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primesLE hp).trans_lt h₁),
      Nat.prime_of_mem_primesLE hp⟩
  have h₃ := (Chebyshev.psi_ge (T^1499)).trans
    (Chebyshev.psi_le_primeCounting_mul_log (T^1499))
  rw [Nat.cast_pow] at h₃
  have h₄ : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  obtain ⟨h₅,h₆⟩ := log_est (show (2:ℝ) ≤ T by linarith)
  by_contra! hh
  have h₇ : (↑(T^1499).primeCounting:ℝ) * Real.log ((T:ℝ)^1499) ≤
      (T:ℝ)^1493 * (1500*T) := by
    exact mul_le_mul (by exact_mod_cast h₂.trans hh.le) h₅
      (Real.log_nonneg (one_le_pow₀ ht₂)) (by positivity)
  have h₈ : 10000 * (T:ℝ)^1494 ≤ (T:ℝ)^1499 := by
    apply (mul_le_mul_of_nonneg_right ht₁ (by positivity : 0 ≤ (T:ℝ)^1494)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ ht₂ (by decide)
  have h₉ := le_self_pow₀ ht₂ (by decide : 1494 ≠ 0)
  linarith only [mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (T:ℝ)^1499),
    h₈,h₉,h₇,h₆,h₃,ht₁]

/-- Discrepancy in the form needed by `Cost`. -/
def PrimeDistributed (α : ℝ) (T : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → |primeHits α T d - #(primes T) / (d:ℝ)| ≤ #(primes T) / (T:ℝ) * d

lemma prime_distributed (hT : 10000 ≤ T)
    (he : ∀ d : ℕ, 0 < d → d ≤ T →
      |primeHits α T d - #(primes T) / (d:ℝ)| ≤ (T:ℝ)^1492) : PrimeDistributed α T := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  intro d hd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rcases le_or_gt d T with h|h
  · apply (he _ hd h).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hd')
    rw [le_div_iff₀ ht, ← pow_succ]
    exact_mod_cast prime_card_lower hT
  · have h₀ : 0 ≤ primeHits α T d := sum_nonneg (fun _ _ => hit_nonneg ..)
    have h₁ : primeHits α T d ≤ #(primes T) := by
      have h' : ∀ p ∈ primes T, hit d ⌊α*p⌋₊ ≤ 1 := by intros; unfold hit; split <;> simp
      simpa [primeHits] using sum_le_card_nsmul _ _ _ h'
    have h₂ : #(primes T)/(d:ℝ) ≤ #(primes T) := div_le_self (by positivity) hd'
    have h₃ : (0:ℝ) ≤ #(primes T)/(d:ℝ) := by positivity
    apply le_trans (b := (#(primes T):ℝ))
    · rw [abs_le]; constructor <;> linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) (by positivity)

def tested (α : ℝ) (T : ℕ) (F : Weight) : ℝ :=
  ∑ p ∈ primes T, F (sample ⌊α*p⌋₊)

lemma test_bound (h : PrimeDistributed α T) {C : ℝ} {F : Weight}
    (hc : Cost z.primesLE C F) :
    |tested α T F - #(primes T) * F model| ≤ #(primes T)/(T:ℝ) * C := by
  let L := fun F => tested α T F - #(primes T) * F model
  have hl : ∀ A B, L (A+B) = L A + L B := by
    intros
    simp only [L,tested,Pi.add_apply,sum_add_distrib,mul_add]
    ring
  refine hc (AddMonoidHom.mk' L hl) _ (by positivity) ?_
  intro s hs
  have hp : ∀ p ∈ s, Nat.Prime p := fun _ hv => Nat.prime_of_mem_primesLE (hs hv)
  have he := h (∏ p ∈ s, p) (prod_pos fun p hv => (hp p hv).pos)
  change |L (mon s)| ≤ _
  simp only [L, tested,mon_sample hp, mon_model, ← div_eq_mul_inv]
  simpa only [primeHits, mon, indexWt, Nat.cast_prod] using he

private lemma cost_budget (hz : 8 ≤ z) (ht : z^247 ≤ T) (hP : (T:ℝ)^3 ≤ #(primes T)) :
    (T:ℝ) + 2 * (#(primes T)/(T:ℝ) * (z:ℝ)^122) <
      3/4 * #(primes T) * (z:ℝ)⁻¹ := by
  have hz' : (8:ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : 0 < (z:ℝ) := by linarith
  have hz₁ : 1 ≤ (z:ℝ) := by linarith
  have ht' : (z:ℝ)^247 ≤ T := by exact_mod_cast ht
  have hl : (z:ℝ) ≤ T := (le_self_pow₀ hz₁ (by decide)).trans ht'
  have ht₀ : 0 < (T:ℝ) := hz₀.trans_le hl
  have h₁ : 8 * (z:ℝ)^122 * z ≤ T := by
    calc
      _ ≤ (z:ℝ) * (z:ℝ)^122 * z := by gcongr
      _ = (z:ℝ)^124 := by rw [← pow_succ', ← pow_succ]
      _ ≤ _ := (pow_le_pow_right₀ hz₁ (by decide : 124 ≤ 247)).trans ht'
  have h₂ : 8 * (T:ℝ) * z ≤ #(primes T) := by
    apply le_trans _ hP
    rw [pow_succ (T:ℝ) 2, sq]
    gcongr
    linarith
  have h₃ : 0 < (#(primes T):ℝ) := lt_of_lt_of_le (by positivity) hP
  have h₄ := mul_le_mul_of_nonneg_left h₁ h₃.le
  rw [← div_eq_mul_inv, lt_div_iff₀ hz₀, add_mul]
  have h₅ : 8 * (#(primes T)/(T:ℝ) * (z:ℝ)^122) * z ≤ #(primes T) := by
    field_simp
    linarith only [h₁]
  linarith only [h₂,h₃,h₅]

lemma many_rough_prime (hT : 10000 ≤ T) (h : PrimeDistributed α T) (i : ℕ)
    (hz : 8 ≤ cutoff i) (ht : (cutoff i)^247 ≤ T) :
    (T:ℝ) < tested α T (sift (cutoff i).primesLE) := by
  let z := cutoff i
  obtain ⟨A,D,hs⟩ := weights i
  have ha := (abs_le.mp (test_bound h hs.costA)).1
  have hd := (abs_le.mp (test_bound h hs.costD)).2
  have hlow : tested α T A - tested α T D ≤ tested α T (sift z.primesLE) := by
    rw [tested, tested, tested, ← sum_sub_distrib]
    refine sum_le_sum fun n _ => ?_
    have hh := (hs.approx (sample ⌊α*n⌋₊) (fun _ _ => sample_unit _ _)).2
    exact sub_le_comm.mp hh
  have he : (z:ℝ)⁻¹ ≤ A model := (sift_lower (z := z) (by dsimp [z]; omega)).trans
    (hs.approx _ (model_unit (fun _ hp => Nat.prime_of_mem_primesLE hp))).1
  have hp : (T:ℝ)^3 ≤ #(primes T) := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < T)
      (by decide : 3 ≤ 1493)).trans (prime_card_lower hT)
  have hh : 3/4 * (z:ℝ)⁻¹ ≤ A model - D model := by linarith only [hs.small, he]
  have h₀ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) #(primes T))
  have hc := cost_budget hz ht hp
  exact lt_of_lt_of_le (by linarith only [ha,hd,h₀,hc]) hlow

lemma extract_prime (h : (T:ℝ) < tested α T (sift z.primesLE)) :
    ∃ p : ℕ, p.Prime ∧ T ≤ p ∧ p < T^1500 ∧ Rough z ⌊α*p⌋₊ := by
  classical
  by_contra! hnone
  apply h.not_ge
  calc
    _ ≤ ∑ p ∈ primes T, if p < T then (1:ℝ) else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
      rw [sift_sample]
      by_cases hl : p < T
      · rw [if_pos hl]; split <;> simp
      · rw [if_neg hl, if_neg (hnone p hp₂ (not_lt.mp hl) (mem_range.mp hp₁))]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hs : (primes T).filter (fun n => n < T) ⊆ range T :=
        fun _ hi => mem_range.mpr (mem_filter.mp hi).2
      exact Nat.cast_le.mpr ((card_le_card hs).trans (card_range T).le)

end Sieve
open Sieve

/-- There are arbitrarily large primes whose Beatty images have no
prime factor smaller than a fixed power of the image. -/
theorem exists_prime_rough {α : ℝ} (hα : 1 < α) (hirr : Irrational α) (b : ℕ) :
    ∃ z p : ℕ, b < z ∧ 1 < z ∧ p.Prime ∧ z ≤ p ∧ Rough z ⌊α*p⌋₊ ∧
      ⌊α*p⌋₊ < z^(494*1500+1) := by
  obtain ⟨u,hu⟩ := exists_nat_gt α
  let v := b + u + 10000
  obtain ⟨T,hT,hd⟩ := exists_prime_distribution hα hirr (v^494)
  have hv : 10000 ≤ v := by dsimp [v]; omega
  have hT' := hv.trans ((Nat.le_self_pow (by decide : 494 ≠ 0) v).trans hT.le)
  have hh : 2^247 ≤ T := le_trans (Nat.pow_le_pow_right (by decide) (by decide : 247 ≤ 494))
    ((Nat.pow_le_pow_left (show 2 ≤ v by omega) 494).trans hT.le)
  obtain ⟨i,hi,hi'⟩ := cutoff_bracket T hh
  let z := cutoff i
  have hz : v < z := lt_of_not_ge fun h => (Nat.pow_le_pow_left h 494).not_gt (hT.trans hi')
  dsimp [v] at hz
  have hd' := prime_distributed hT' hd
  obtain ⟨p,hp,hp₁,hp₂,hr⟩ := extract_prime (many_rough_prime hT' hd' i
    (show 8 ≤ z by omega) hi)
  have hz' : z ≤ p := (Nat.le_self_pow (by decide : 247 ≠ 0) z).trans (hi.trans hp₁)
  have h₁ : p < z^(494*1500) := hp₂.trans ((Nat.pow_lt_pow_left hi'
    (by decide : 1500 ≠ 0)).trans_eq (pow_mul z _ _).symm)
  refine ⟨z,p,by omega,by omega,hp,hz',hr,?_⟩
  have ha : α < z := hu.trans (Nat.cast_lt.mpr (by omega))
  have h₀ := lt_trans zero_lt_one hα
  rw [Nat.floor_lt (by positivity), Nat.cast_pow, pow_succ']
  exact mul_lt_mul ha (by exact_mod_cast h₁.le) (Nat.cast_pos.mpr hp.pos) (by positivity)

/-- Infinitely many prime inputs have images with a bounded number of
prime factors, counting multiplicity. -/
theorem infinite_prime_bounded_factors {α : ℝ} (hα : 1 < α) (hirr : Irrational α) :
    {p : ℕ | p.Prime ∧ (⌊α*p⌋₊).primeFactorsList.length ≤ 741000}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨z,p,hb,hz,hp,hp',hr,hm⟩ := exists_prime_rough hα hirr b
  have h₀ := hp.pos.trans_le (beatty_ge_self hα p)
  exact ⟨p,⟨hp,Nat.le_of_lt_succ (rough_length (k := 494*1500+1) hz h₀.ne' hr hm)⟩,hb.trans_le hp'⟩

end Erdos972
