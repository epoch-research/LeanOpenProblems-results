import Submission.SieveBlocks
import Submission.PrimeBoundary
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime mass in short logarithmic intervals

The extra factor in the bound is logarithmic in the *inverse relative width*,
not in the ambient scale. This is useful for controlling a whole family of
Mellin frequency bands simultaneously.
-/

noncomputable section
namespace Erdos972.Spectral
open Finset Erdos972.Analytic

variable {N k B T : ℕ} {S : Finset ℕ} {H C : ℝ}

private lemma log_choose (hk : 0 < k) (hkN : k ≤ N) :
    Real.log (N.choose k) ≤ k * (1 + Real.log ((N:ℝ)/k)) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hk.trans_le hkN
  have hk' : 0 < (k:ℝ) := by positivity
  have hm : 0 < (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkN
  have hu : ((k:ℝ)/N)^k * ↑(N.choose k) ≤ (k/(N:ℝ) + 1)^N := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun x => ((k:ℝ)/N)^x * ↑(N.choose x)) (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hkN))
  have h := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) hm.ne', Real.log_pow, Real.log_pow,
    Real.log_div hk'.ne' hN.ne'] at h
  have hg := Real.log_le_sub_one_of_pos (show 0 < (k:ℝ)/N + 1 by positivity)
  rw [add_sub_cancel_right] at hg
  have hg' := mul_le_mul_of_nonneg_left hg hN.le
  rw [mul_div_cancel₀ _ hN.ne'] at hg'
  rw [Real.log_div hN.ne' hk'.ne']
  linarith only [h, hg']

private lemma log_sum (hk : 0 < k) (hkN : k ≤ N)
    (hs : ∀ p ∈ S, Nat.Prime p) (h : ∀ p ∈ S, k < p ∧ N-k < p ∧ p ≤ N) :
    ∑ p ∈ S, Real.log p ≤ k * (1 + Real.log ((N:ℝ)/k)) := by
  have hl : ∏ p ∈ S, p ∣ N.choose k := by
    refine Sieve.prod_prime_dvd hs fun p hp => ?_
    obtain ⟨h₁,h₂,h₃⟩ := h p hp
    exact (hs p hp).dvd_choose h₁ h₂ h₃
  have hp : ∀ p ∈ S, 0 < (p:ℝ) := fun p h => by exact_mod_cast (hs p h).pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  refine (Real.log_le_log (prod_pos hp) ?_).trans (log_choose hk hkN)
  rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ => p)]
  exact_mod_cast Nat.le_of_dvd (Nat.choose_pos hkN) hl

/-- A finite prime band, with both endpoints included. -/
def band (B T : ℕ) := (Icc T (B*T)).filter Nat.Prime

def w (p : ℕ) := coeff p / p

lemma w_nonneg (p : ℕ) : 0 ≤ w p := div_nonneg (coeff_nonneg _) (by positivity)

lemma mem_band {p : ℕ} : p ∈ band B T ↔ (T ≤ p ∧ p ≤ B*T) ∧ p.Prime := by
  simp [band]

private lemma wt_scale (hs : S ⊆ band B T) :
    T * ∑ p ∈ S, w p ≤ ∑ p ∈ S, Real.log p := by
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨⟨h,_⟩,h'⟩ := mem_band.mp (hs hp)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast h'.pos
  refine (mul_le_mul_of_nonneg_right (show (T:ℝ) ≤ p by exact_mod_cast h) (w_nonneg _)).trans ?_
  simp [w, coeff, h', mul_div_cancel₀ _ hp'.ne']

lemma total_weight (hT : 0 < T) : ∑ p ∈ band B T, w p ≤ 4 * (B:ℝ) := by
  apply le_of_mul_le_mul_left _ (show 0 < (T:ℝ) by positivity)
  refine (wt_scale (Subset.refl (band B T))).trans ?_
  have h := Chebyshev.theta_le_log4_mul_x (show 0 ≤ ((B*T:ℕ):ℝ) by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.cast_mul] at h
  have hs : band B T ⊆ (B*T).primesLE := by
    intro p hp
    obtain ⟨⟨_,hu⟩,hp⟩ := mem_band.mp hp
    exact Nat.mem_primesLE.mpr ⟨hu,hp⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => Real.log_nonneg (by
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le))).trans (h.trans ?_)
  rw [mul_comm (T:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.log_le_self (by norm_num)) (by positivity)

private lemma small_diameter (hs : S ⊆ band B T) (hT : 2 ≤ T)
    (hB : 0 < B) (hl : 2*B ≤ H) (hu : H ≤ C*T)
    (hd : ∀ m ∈ S, ∀ n ∈ S, (m:ℝ)-n < (B:ℝ)*T/H) :
    H * ∑ p ∈ S, w p ≤ (B+C) * (1 + Real.log H) := by
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hT₀ : 0 < (T:ℝ) := by linarith
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hH : 0 < H := by linarith
  have hC : 0 < C := pos_of_mul_pos_left (hH.trans_le hu) hT₀.le
  have hlog : 0 ≤ 1 + Real.log H := by linarith [Real.log_nonneg (show 1 ≤ H by linarith)]
  obtain h₀ | h₀ := S.eq_empty_or_nonempty
  · rw [h₀, sum_empty, mul_zero]; positivity
  let N := S.max' h₀
  have hN : N ∈ S := max'_mem _ _
  obtain ⟨⟨hNT,hNB⟩,hNP⟩ := mem_band.mp (hs hN)
  let k := ⌈(B:ℝ)*T/H⌉₊
  have hk : (B:ℝ)*T/H ≤ k := Nat.le_ceil _
  have hk' : 0 < (k:ℝ) := lt_of_lt_of_le (by positivity) hk
  have hk'' : (k:ℝ) < B*(T:ℝ)/H + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkT : k < T := by
    have h : B*(T:ℝ)/H ≤ (T:ℝ)/2 := by
      rw [div_le_div_iff₀ hH (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left hl hT₀.le]
    exact_mod_cast (show (k:ℝ) < T by linarith only [hk'',h,hT'])
  have hn := log_sum (S := S) (show 0 < k by exact_mod_cast hk')
    (hkT.le.trans hNT) (fun p hp => (mem_band.mp (hs hp)).2) (by
      intro p hp
      refine ⟨hkT.trans_le (mem_band.mp (hs hp)).1.1, ?_, le_max' S p hp⟩
      have h : (N:ℝ) < (p:ℝ) + k := by linarith only [hd N hN p hp, hk]
      have : N < p+k := by exact_mod_cast h
      omega)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hNP.pos
  have hNH : (N:ℝ)/k ≤ H := by
    rw [div_le_iff₀ hk']
    have ht : (N:ℝ) ≤ B*(T:ℝ) := by exact_mod_cast hNB
    linarith only [ht, (div_le_iff₀ hH).mp hk]
  have hkH : H*k ≤ (T:ℝ)*(B+C) := by
    have hn := mul_le_mul_of_nonneg_left hk''.le hH.le
    rw [mul_add, mul_div_cancel₀ _ hH.ne'] at hn
    linarith only [hu, hn]
  apply le_of_mul_le_mul_left _ hT₀
  rw [mul_left_comm, ← mul_assoc (T:ℝ) (B+C)]
  calc
    _ ≤ H * (k * (1+Real.log ((N:ℝ)/k))) :=
      mul_le_mul_of_nonneg_left ((wt_scale hs).trans hn) hH.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul hkH (by linarith only [Real.log_le_log (by positivity) hNH])
        (add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hk').mpr (by
          exact_mod_cast hkT.le.trans hNT)))) (by positivity)

/-- A uniform inverse-scale bound for the logarithmic prime mass of one cell. -/
theorem cell_weight (hs : S ⊆ band B T) (hT : 2 ≤ T)
    (hB : 0 < B) (hl : 2*B ≤ H) (hu : H ≤ C*T)
    (hd : ∀ m ∈ S, ∀ n ∈ S, H*(Real.log m - Real.log n) < 1) :
    H * ∑ p ∈ S, w p ≤ (B+C) * (1 + Real.log H) := by
  refine small_diameter hs hT hB hl hu ?_
  intro m hm n hn
  obtain ⟨⟨_,hmB⟩,hm'⟩ := mem_band.mp (hs hm)
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm'.pos
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (mem_band.mp (hs hn)).2.pos
  have hH : 0 < H := by exact lt_of_lt_of_le (by positivity) hl
  have h := Real.log_le_sub_one_of_pos (div_pos hn₀ hm₀)
  rw [Real.log_div hn₀.ne' hm₀.ne'] at h
  have hg := mul_le_mul_of_nonneg_right h hm₀.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hm₀.ne'] at hg
  rw [lt_div_iff₀ hH]
  have hmb : (m:ℝ) ≤ B*(T:ℝ) := by exact_mod_cast hmB
  linarith only [hmb, mul_le_mul_of_nonneg_right hg hH.le,
    mul_lt_mul_of_pos_left (hd m hm n hn) hm₀]

end Erdos972.Spectral
