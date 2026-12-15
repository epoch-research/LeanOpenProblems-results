import Submission.Transfer

/-! A spectral estimate for the sum of translates. We work on an arbitrarily
fine common grid; the estimate is independent of its order. -/
namespace Erdos431
open Real Finset
open scoped ComplexConjugate
noncomputable section
variable {P N X k : ℕ} {g : ℕ → ℝ}

def spectrum (N : ℕ) (g : ℕ → ℝ) (k : ℕ) := trig (range N) (fun i ↦ g i) N k

def diff1 (g : ℕ → ℝ) (n : ℕ) := g (n+1) - g n

def multiplier (P k : ℕ) : ℝ := ∑ p ∈ P.primesLE, ((if p ∣ k then (p:ℝ) else 0) - 1)

theorem spectral_sum (hn : 0 < N) (g : ℕ → ℝ) :
    ∑ k ∈ range N, ‖spectrum N g k‖^2 = N * ∑ a ∈ range N, (g a)^2 := by
  unfold spectrum
  rw [trig_parseval hn _ _ fun i hi ↦ mem_range.mp hi]
  simp

theorem sum_period {G : Type} [AddCommGroup G] (f : ℕ → G) (hf : ∀ n, f (n+N) = f n) (d : ℕ) :
    ∑ n ∈ range N, f (n+d) = ∑ n ∈ range N, f n := by
  have h := sum_range_add f d N
  rw [Nat.add_comm d, sum_range_add] at h
  simp_rw [Nat.add_comm N, hf,Nat.add_comm d] at h
  exact add_left_cancel (h.symm.trans (add_comm ..))

theorem root_period (hn : 0 < N) : root N ^ N = 1 :=
  (show IsPrimitiveRoot (root N) N from Complex.isPrimitiveRoot_exp _ hn.ne').pow_eq_one

theorem spectrum_shift (hn : 0 < N) (hg : ∀ i, g (i+N) = g i) (d k : ℕ) :
    spectrum N (fun i ↦ g (i+d)) k = conj ((root N ^ d)^k) * spectrum N g k := by
  let f (i : ℕ) := (g i : ℂ) * (root N ^ i)^k
  have hf (i : ℕ) : f (i+N) = f i := by simp [f,hg,pow_add,root_period hn]
  have h : spectrum N g k = spectrum N (fun i ↦ g (i+d)) k * (root N ^ d)^k := by
    change ∑ i ∈ range N, f i = _
    rw [← sum_period f hf d,spectrum,trig,sum_mul]
    exact sum_congr rfl fun i _ ↦ by unfold f; rw [pow_add,mul_pow,mul_assoc]
  rw [h,mul_left_comm,Complex.conj_mul',norm_pow,norm_pow,norm_root]
  simp

theorem spectrum_diff (hn : 0 < N) (hg : ∀ i, g (i+N) = g i) (k : ℕ) :
    ‖spectrum N (diff1 g) k‖ = ‖root N ^ k - 1‖ * ‖spectrum N g k‖ := by
  have he : spectrum N (diff1 g) k = spectrum N (fun i ↦ g (i+1)) k - spectrum N g k := by
    simp only [spectrum,trig,diff1,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [he,spectrum_shift hn hg,pow_one,← sub_one_mul,norm_mul]
  rw [show conj (root N ^ k) - 1 = conj (root N ^ k - 1) by rw [map_sub,map_one],RCLike.norm_conj]

theorem spectrum_orbit (hn : 0 < N) (hg : ∀ i, g (i+N) = g i) (hd : ∀ p ∈ P.primesLE, p ∣ N)
    (k : ℕ) : spectrum N (orbit P N g) k = (multiplier P k : ℂ) * spectrum N g k := by
  have hs : spectrum N (orbit P N g) k =
      ∑ x ∈ moves P, spectrum N (fun i ↦ g (i+move N x)) k := by
    simp only [spectrum,trig,orbit,Complex.ofReal_sum,sum_mul]; rw [sum_comm]
  rw [hs,sum_moves,multiplier,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  simp_rw [spectrum_shift hn hg]
  rw [← sum_mul,← map_sum]
  congr 1
  have he (a : ℕ) : (root N ^ move N (p,a))^k = (root p ^ k)^a := by
    change (root N ^ (N/p*a))^k = _
    rw [pow_mul,root_scale hn (hd _ hp),← pow_mul,mul_comm,pow_mul]
  have hp' := (Nat.prime_of_mem_primesLE hp).pos
  simp_rw [he]
  rw [sum_erase_eq_sub (mem_range.mpr hp'),root_sum hp']
  split <;> simp

def radius (N k : ℕ) := min k (N-k)

private theorem chord (hn : 0 < N) (hk : k < N) :
    (radius N k : ℝ) ≤ N * ‖root N ^ k - 1‖ := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : root N ^ k = Complex.exp (Complex.I * ((2*π*k/N:ℝ):ℂ)) := by
    unfold root; rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
  let r := radius N k
  have hr : 2*r ≤ N := by unfold r radius; omega
  have hr' : 2*(r:ℝ) ≤ N := by exact_mod_cast hr
  have hs : sin (2*π*k/N/2) = sin (π*r/N) := by
    rw [show 2*π*k/N/2 = π*k/N by ring]
    unfold r radius
    rcases le_total k (N-k) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,Nat.cast_sub hk.le,show π*((N:ℝ)-k)/N = π-π*k/N by field_simp,
        sin_pi_sub]
  have hu : π * (r:ℝ) / N ≤ π/2 := by
    rw [div_le_iff₀ hn']; linarith [mul_le_mul_of_nonneg_left hr' pi_pos.le]
  have hb := Real.mul_le_sin (show 0 ≤ π * r / (N:ℝ) by positivity) hu
  rw [show 2/π*(π*r/N) = 2*(r:ℝ)/N by field_simp,div_le_iff₀ hn'] at hb
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,hs]
  change (r:ℝ) ≤ _
  linarith only [hb,Nat.cast_nonneg (α := ℝ) r,mul_le_mul_of_nonneg_left
    (Real.le_norm_self (2 * sin (π * r / (N:ℝ)))) hn'.le]

private theorem pi_card (P : ℕ) : #P.primesLE ≤ P := by
  have hs : P.primesLE ⊆ Icc 1 P := fun p hp ↦ mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primesLE hp).one_le,(Nat.mem_primesLE.mp hp).1⟩
  simpa using card_le_card hs

private theorem multiplier_bound (P k : ℕ) : |multiplier P k| ≤ (P:ℝ)^2 := by
  have h (p : ℕ) (hp : p ∈ P.primesLE) : |(if p ∣ k then (p:ℝ) else 0) - 1| ≤ P := by
    obtain ⟨hh,hp⟩ := Nat.mem_primesLE.mp hp
    have ha : (p:ℝ) ≤ P := by exact_mod_cast hh
    have hb : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
    split <;> exact abs_le.mpr (by constructor <;> linarith)
  unfold multiplier
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pi_card P) (by positivity)

def expense (X : ℕ) := 1 + 2 * log X / log 2

private theorem multiplier_small (hk : k < N) (hk' : 0 < k) (hd : ∀ p ∈ P.primesLE, p ∣ N)
    (hx : radius N k ≤ X^2) : |multiplier P k| ≤ P * expense X := by
  let D := P.primesLE.filter fun p ↦ p ∣ k
  have hr : 0 < radius N k := lt_min hk' (by omega)
  have hf (p : ℕ) (hp : p ∈ D) : p.Prime ∧ p ∣ radius N k := by
    obtain ⟨hp,hd'⟩ := mem_filter.mp hp
    refine ⟨Nat.prime_of_mem_primesLE hp,?_⟩
    unfold radius; rcases min_choice k (N-k) with h|h <;> rw [h]
    · exact hd'
    · exact Nat.dvd_sub (hd _ hp) hd'
  have hh : 2^#D ≤ X^2 := calc
    _ = ∏ _p ∈ D, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ D, p := prod_le_prod' fun p hp ↦ (hf p hp).1.two_le
    _ ≤ radius N k := Nat.le_of_dvd hr ((prod_dvd_prod_of_subset D (radius N k).primeFactors
      id (fun p hp ↦ Nat.mem_primeFactors.mpr ⟨(hf p hp).1,(hf p hp).2,hr.ne'⟩)).trans
      (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := hx
  have h₂ : (#D:ℝ) ≤ 2 * log X / log 2 := by
    rw [le_div_iff₀ (log_pos (by norm_num))]
    have hi := log_le_log (show 0 < (2:ℝ)^#D by positivity)
      (show (2:ℝ)^#D ≤ (X:ℝ)^2 by exact_mod_cast hh)
    simpa only [log_pow,Nat.cast_ofNat] using hi
  have h₃ : ∑ p ∈ D, (p:ℝ) ≤ (#D:ℝ) * P := by
    simpa using sum_le_sum (s := D) (fun p hp ↦ (show (p:ℝ) ≤ P by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1))
  have h₄ : (#P.primesLE:ℝ) ≤ P := by exact_mod_cast pi_card P
  rw [multiplier,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change |(∑ p ∈ D, (p:ℝ)) - _| ≤ P * (1 + 2*log X / log 2)
  apply abs_le.mpr
  have h₅ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) P)
  constructor <;> linarith only [h₃,h₄,h₅,show 0 ≤ ∑ p ∈ D, (p:ℝ) by positivity,
    Nat.cast_nonneg (α := ℝ) #P.primesLE]

private theorem spectral_ineq (hn : 0 < N) (hg : ∀ i, g (i+N) = g i) (hd : ∀ p ∈ P.primesLE, p ∣ N)
    (X : ℕ) (k : ℕ) (hk : k < N) :
    (X:ℝ)^4 * ‖spectrum N (orbit P N g) k‖^2 ≤
      (if k = 0 then (X:ℝ)^4 * P^4 * (∑ i ∈ range N, g i)^2 else 0) +
      (X:ℝ)^4 * ((P:ℝ) * expense X)^2 * ‖spectrum N g k‖^2 +
      (P:ℝ)^4 * (N:ℝ)^2 * ‖spectrum N (diff1 g) k‖^2 := by
  rw [spectrum_orbit hn hg hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  have hm := pow_le_pow_left₀ (abs_nonneg _) (multiplier_bound P k) 2
  rw [← pow_mul,show 2*2 = (4:ℕ) by rfl] at hm
  by_cases hk0 : k = 0
  · subst k
    have he : ‖spectrum N g 0‖^2 = (∑ i ∈ range N, g i)^2 := by
      simp only [spectrum,trig,pow_zero,mul_one,← Complex.ofReal_sum]
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [if_pos rfl,he,← mul_assoc]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity)) (sq_nonneg _)) (by positivity)) (by positivity)
  rw [if_neg hk0,zero_add]
  rcases le_total (radius N k) (X^2) with hs|hs
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_assoc ((X:ℝ)^4)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (multiplier_small hk (Nat.pos_of_ne_zero hk0) hd hs) _)
      (sq_nonneg _)) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have hh : (X:ℝ)^2 ≤ N * ‖root N ^ k - 1‖ := le_trans (by exact_mod_cast hs) (chord hn hk)
  have ht := mul_le_mul hm (pow_le_pow_left₀ (by positivity) hh 2)
    (sq_nonneg _) (by positivity)
  rw [spectrum_diff hn hg]
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖spectrum N g k‖)]

/-- The spectral bound for the convolution with the reduced shifts. -/
theorem transfer_l2 (hn : 0 < N) (hg : ∀ i, g (i+N) = g i) (hd : ∀ p ∈ P.primesLE, p ∣ N)
    (X : ℕ) :
    (X:ℝ)^4 * (N * ∑ i ∈ range N, (orbit P N g i)^2) ≤
      (X:ℝ)^4 * P^4 * (∑ i ∈ range N, g i)^2 +
      (X:ℝ)^4 * ((P:ℝ)*expense X)^2 * (N * ∑ i ∈ range N, (g i)^2) +
      (P:ℝ)^4 * (N:ℝ)^2 * (N * ∑ i ∈ range N, (diff1 g i)^2) := by
  have h := sum_le_sum (s := range N) (fun i hi ↦ spectral_ineq hn hg hd X i (mem_range.mp hi))
  simp only [sum_add_distrib,sum_ite_eq',mem_range.mpr hn,if_true,← mul_sum,spectral_sum hn] at h
  exact h
end
end Erdos431
