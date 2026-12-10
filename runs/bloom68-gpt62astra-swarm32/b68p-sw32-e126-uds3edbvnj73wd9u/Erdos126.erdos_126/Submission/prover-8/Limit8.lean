import Submission.Cluster8

/-! # Growth of the optimal lower bound -/

open Filter

namespace Erdos126

/-- All prime factors from distinct pair sums. -/
abbrev primes8 (A : Finset ℕ) : Finset ℕ := (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)).primeFactors

lemma sum_smooth8 {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    (x+y).primeFactors ⊆ primes8 A := by
  apply Nat.primeFactors_mono
  · exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
      (Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩ : (x,y) ∈ A.offDiag)
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨c,d⟩ hcd
    have hne' : c ≠ d := (Finset.mem_offDiag.mp hcd).2.2
    dsimp; omega

lemma raw_poly8 (A : Finset ℕ) : A.card ≤ 11*((primes8 A).card+1)^3 := by
  have h := poly8 (A.erase 0) (primes8 A)
    (fun _ ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ ha _ hb hab => sum_smooth8 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases hz : 0 ∈ A
    · exact (Finset.card_erase_add_one hz).symm.le
    · simp [Finset.erase_eq_of_notMem hz]
  have hpos : 0 < ((primes8 A).card + 1)^3 := by positivity
  omega

/-- Pass the polynomial bound to the minimum, which is attained, and use
`(log n)^3 = o(n)`. -/
theorem finish8 {f : ℕ → ℕ} (hf : ∀ n, IsGreatest
    {m | ∀ (A : Finset ℕ), A.card = n → m ≤ (primes8 A).card} (f n)) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  have hpoly (n : ℕ) : n ≤ 11*(f n+1)^3 := by
    have he : ∃ A : Finset ℕ, A.card = n ∧ (primes8 A).card ≤ f n := by
      by_contra! h
      have hbad : f n+1 ≤ f n := (hf n).2 (fun A hA => h A hA)
      omega
    obtain ⟨A,hA,hcount⟩ := he
    calc n = A.card := hA.symm
      _ ≤ _ := raw_poly8 A
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hcount) _)
  refine tendsto_atTop.mpr (fun K => ?_)
  let L := |K|+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : K+1 ≤ L := add_le_add_left (le_abs_self K) _
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1
  have ho := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (11*L^3)).comp_tendsto hnat
  filter_upwards [ho.bound (show (0 : ℝ) < 1/2 by norm_num), hlog, eventually_gt_atTop (0 : ℕ)] with n ho hlog hn
  change ‖11*L^3*Real.log (n:ℝ)^3‖ ≤ (1/2)*‖(n:ℝ)‖ at ho
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ho
  have hlpos : 0 < Real.log n := by linarith
  apply (le_div_iff₀ hlpos).mpr
  by_contra! hh
  have hb : (f n:ℝ)+1 ≤ L*Real.log n := calc
    _ ≤ K*Real.log n+Real.log n := add_le_add hh.le hlog
    _ = (K+1)*Real.log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hlpos.le
  have hN : (n:ℝ) ≤ 11*((f n:ℝ)+1)^3 := by exact_mod_cast hpoly n
  have hup := hN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3) (by norm_num))
  rw [mul_pow, ← mul_assoc] at hup
  have hnn : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  linarith

end Erdos126
