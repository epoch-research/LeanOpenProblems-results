import FormalConjecturesUtil

/-!
# Reductions for Erdős problem 126

Pass to a positive set of relatively prime integers, preserving a common set of
allowed primes in the pair sums. A polynomial upper bound for the size of the set
in terms of the number of primes suffices for the asymptotic statement.
-/

open Filter
open scoped Topology

namespace Erdos126

/-- Removing zero and dividing all remaining elements by their common factor
preserves at least all but one of the original elements.  Every prime in a new
pair sum is a prime of the original off-diagonal product. -/
theorem normalized_set_for_pair_sums (A : Finset ℕ) (hcard : 1 < A.card) :
    ∃ B : Finset ℕ, A.card ≤ B.card + 1 ∧
      (∀ b ∈ B, 0 < b) ∧ B.gcd id = 1 ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆
        (∏ z ∈ A.offDiag, (z.1 + z.2)).primeFactors) := by
  classical
  let U := A.erase 0
  have hUcard : A.card ≤ U.card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).ge
    · simp [U, Finset.erase_eq_of_notMem h0]
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hUpos {u : ℕ} (hu : u ∈ U) : 0 < u :=
    Nat.pos_of_ne_zero (Finset.mem_erase.mp hu).1
  let g := U.gcd id
  have hg : 0 < g := by
    obtain ⟨u, hu⟩ := hUne
    exact Nat.pos_of_ne_zero <| Finset.gcd_ne_zero_iff.mpr ⟨u, hu, (hUpos hu).ne'⟩
  have hgd {u : ℕ} (hu : u ∈ U) : g ∣ u := @Finset.gcd_dvd _ _ _ _ U id u hu
  let B := U.image (fun u => u / g)
  have hBcard : B.card = U.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv he
    change u / g = v / g at he
    exact (Nat.div_mul_cancel (hgd hu)).symm.trans <|
      (congrArg (· * g) he).trans <| Nat.div_mul_cancel (hgd hv)
  refine ⟨B, by rwa [hBcard], ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.div_pos (Nat.le_of_dvd (hUpos hu) (hgd hu)) hg
  · obtain ⟨u, hu⟩ := hUne
    rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one hu (hUpos hu).ne'
  · have hprod : 0 < ∏ z ∈ A.offDiag, (z.1 + z.2) := by
      apply Finset.prod_pos
      intro ⟨u,v⟩ huv
      have := (Finset.mem_offDiag.mp huv).2.2
      dsimp at *
      omega
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have huv : (u, v) ∈ A.offDiag := Finset.mem_offDiag.mpr
      ⟨(Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hv).2, fun h => hab (congrArg (· / g) h)⟩
    apply Nat.primeFactors_mono _ hprod.ne'
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2) huv)
    refine ⟨g, ?_⟩
    simp only [add_mul, Nat.div_mul_cancel (hgd hu), Nat.div_mul_cancel (hgd hv)]

/-- A polynomial upper bound in the prime count, valid on normalized sets, suffices
on all sets (with a change of the leading constant). -/
theorem lift_polynomial_bound {K D : ℕ} (hK : 0 < K)
    (hbound : ∀ (B S : Finset ℕ), (∀ b ∈ B, 0 < b) → B.gcd id = 1 →
      (∀ p ∈ S, Nat.Prime p) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ S) →
      B.card ≤ K*(S.card+1)^D)
    (A : Finset ℕ) : A.card ≤ (K+1) * ((∏ z ∈ A.offDiag, (z.1+z.2)).primeFactors.card+1)^D := by
  classical
  let S := (∏ z ∈ A.offDiag, (z.1+z.2)).primeFactors
  change A.card ≤ (K+1) * (S.card+1)^D
  have hpow : 0 < (S.card+1)^D := by positivity
  by_cases hh : 1 < A.card
  · obtain ⟨B, hc, hp, hg, hsm⟩ := normalized_set_for_pair_sums A hh
    have h := hbound B S hp hg (fun _ hp => Nat.prime_of_mem_primeFactors hp) hsm
    rw [add_mul, one_mul]
    omega
  · apply le_trans (by omega : A.card ≤ 1)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) hpow)

/-- A polynomial bound for `n` in terms of `f n + 1` forces `f n / log n` to
tend to infinity. -/
theorem tends_to_top_of_polynomial_bound (K D : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ K * (f n + 1)^D) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  let C := max B 1 + 1
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => (K : ℝ) * C^D * (Real.log n ^ D / n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => Real.log n ^ D / n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 D one_ne_zero).comp tendsto_natCast_atTop_atTop
    simpa using ht.const_mul ((K : ℝ) * C ^ D)
  filter_upwards [hz.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
      hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hz' hl hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogpos : 0 < Real.log n := by linarith
  by_contra! h
  have hb := (div_lt_iff₀ hlogpos).1 h
  have hy : (f n : ℝ) + 1 ≤ C * Real.log n := by
    have hle := mul_le_mul_of_nonneg_right (le_max_left B 1) hlogpos.le
    dsimp [C]
    linarith
  have hw : (n : ℝ) ≤ (K : ℝ) * ((f n : ℝ) + 1)^D := by exact_mod_cast hf n
  have hw' := hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy D) (Nat.cast_nonneg K))
  rw [mul_pow] at hw'
  have : ((K : ℝ) * C ^ D * Real.log n ^ D) / n < 1 := by
    simpa only [mul_div_assoc] using hz'
  linarith [(div_lt_iff₀ hn').1 this]

end Erdos126
