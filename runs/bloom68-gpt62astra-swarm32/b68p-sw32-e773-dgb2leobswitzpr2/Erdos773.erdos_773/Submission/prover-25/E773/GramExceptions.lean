import Submission.E773.Ensemble

/-!
# Bad denominators in the finite Gram comparison

For each *fixed positive* `q ≤ M^m` with `M ≥ 16`, at most `2*m` representatives
have prime norm dividing `q`. Hence in a family of ordered pairs at most `4*m*J`
pairs meet such a representative, where `J` is the size of the whole band. Pair averages
use denominator `J^2`, even when we restrict to distinct pairs. Denominators can vary
from tuple to tuple in the final weighted estimate; no union over `q` is taken.
-/

namespace E773.GramExceptions

open scoped BigOperators

/-- A family of distinct primes in the band `M ≤ 4*p` has few members dividing a
positive `q ≤ M^m`. The proof uses the product over the representatives themselves. -/
theorem card_filter_prime_dvd_le {ι : Type*} (S : Finset ι) (p : ι → ℕ) {M m q : ℕ}
    (hM : 16 ≤ M) (hp : ∀ i ∈ S, (p i).Prime) (hinj : Set.InjOn p (↑S : Set ι))
    (hband : ∀ i ∈ S, M ≤ 4 * p i) (hq : 0 < q) (hqM : q ≤ M ^ m) :
    (S.filter (fun i => p i ∣ q)).card ≤ 2 * m := by
  let T := S.filter (fun i => p i ∣ q)
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hdvd : (∏ i ∈ T, p i) ∣ q := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj hij
      exact Nat.coprime_iff_isRelPrime.mp <|
        (Nat.coprime_primes (hp i (hTS hi)) (hp j (hTS hj))).mpr (hinj.ne (hTS hi) (hTS hj) hij)
    · exact fun i hi => (Finset.mem_filter.mp hi).2
  have hsq (i) (hi : i ∈ T) : M ≤ p i ^ 2 := by
    have hb := hband i (hTS hi)
    have h4 : 4 ≤ p i := by omega
    simpa only [pow_two] using hb.trans (Nat.mul_le_mul_right (p i) h4)
  apply (Nat.pow_le_pow_iff_right (a := M) (by omega)).mp
  calc M ^ T.card = ∏ _ ∈ T, M := (Finset.prod_const M).symm
    _ ≤ ∏ i ∈ T, p i ^ 2 := Finset.prod_le_prod' hsq
    _ = (∏ i ∈ T, p i) ^ 2 := Finset.prod_pow T 2 p
    _ ≤ (M ^ m) ^ 2 := Nat.pow_le_pow_left ((Nat.le_of_dvd hq hdvd).trans hqM) 2
    _ = M ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]

variable {l m q : ℕ}

/-- Representatives whose prime norm divides the specified denominator. -/
def badReps (B : PrimeBand l) (q : ℕ) : Finset Ang :=
  B.reps.filter fun b => (D b).toNat ∣ q

@[simp] theorem badReps_zero (B : PrimeBand l) : badReps B 0 = B.reps := by simp [badReps]

private theorem normNat_cast (b : Ang) : ((D b).toNat : ℤ) = D b :=
  Int.toNat_of_nonneg (by unfold D; positivity)

/-- Moving to `ℕ` does not identify two different prime representatives. -/
theorem normNat_injOn (B : PrimeBand l) :
    Set.InjOn (fun b => (D b).toNat) (↑B.reps : Set Ang) := by
  intro a ha b hb hab
  apply B.norm_inj a ha b hb
  simpa only [normNat_cast] using congrArg (fun n : ℕ => (n : ℤ)) hab

theorem card_badReps_le (B : PrimeBand l) (hM : 16 ≤ short l) (hq : 0 < q)
    (hqM : q ≤ short l ^ m) : (badReps B q).card ≤ 2 * m := by
  apply card_filter_prime_dvd_le B.reps (fun b => (D b).toNat) hM B.prime (normNat_injOn B) _ hq hqM
  intro b hb
  have h : (short l : ℤ) ≤ 4 * ((D b).toNat : ℤ) := by
    rw [normNat_cast]; exact (B.band b hb).1
  exact_mod_cast h

/-- The bad fraction is `≤ 2*m/J`; the formula also holds at `J=0` by `div_zero`. -/
theorem badReps_fraction_le (B : PrimeBand l) (hM : 16 ≤ short l) (hq : 0 < q)
    (hqM : q ≤ short l ^ m) :
    ((badReps B q).card : ℝ) / B.reps.card ≤ 2 * (m : ℝ) / B.reps.card := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_badReps_le B hM hq hqM)
    (Nat.cast_nonneg _)

/-- Use the polynomial supply hypothesis to eliminate `J` from any normalized loss. -/
theorem div_card_le_of_enough {l K : ℕ} (B : PrimeBand l) (he : B.enough K)
    (hM : 0 < short l) {x : ℝ} (hx : 0 ≤ x) :
    x / B.reps.card ≤ x * K / (short l : ℝ) := by
  have he' : short l ≤ K * B.reps.card := he
  have hJ : 0 < B.reps.card := by
    by_contra! h
    rw [Nat.le_zero.mp h, Nat.mul_zero] at he'
    omega
  have hr : (short l : ℝ) ≤ (K : ℝ) * B.reps.card := by exact_mod_cast he'
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hJ) (Nat.cast_pos.mpr hM)).mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hr hx

/-- Pairs from `P` with *at least* one bad endpoint, including pairs with two. -/
def badPairsIn (P : Finset (Ang × Ang)) (q : ℕ) : Finset (Ang × Ang) :=
  P.filter fun x => (D x.1).toNat ∣ q ∨ (D x.2).toNat ∣ q

/-- Use `P = B.reps ×ˢ B.reps`, `B.reps.offDiag`, or any subfamily of ordered pairs. -/
theorem card_badPairsIn_le (B : PrimeBand l) {P : Finset (Ang × Ang)}
    (hP : P ⊆ B.reps ×ˢ B.reps) (q : ℕ) :
    (badPairsIn P q).card ≤ 2 * (badReps B q).card * B.reps.card := by
  calc (badPairsIn P q).card ≤ (badPairsIn (B.reps ×ˢ B.reps) q).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hP)
    _ = ((badReps B q ×ˢ B.reps) ∪ (B.reps ×ˢ badReps B q)).card := by
        simp only [badPairsIn, badReps, Finset.filter_or,
          Finset.filter_product_left (fun b : Ang => (D b).toNat ∣ q),
          Finset.filter_product_right (fun b : Ang => (D b).toNat ∣ q)]
    _ ≤ (badReps B q ×ˢ B.reps).card + (B.reps ×ˢ badReps B q).card := Finset.card_union_le _ _
    _ = _ := by simp only [Finset.card_product]; ring

theorem offDiag_subset_square (B : PrimeBand l) : B.reps.offDiag ⊆ B.reps ×ˢ B.reps := by
  intro x hx
  obtain ⟨h₁, h₂, _⟩ := Finset.mem_offDiag.mp hx
  exact Finset.mem_product.mpr ⟨h₁, h₂⟩

theorem card_badPairsIn_le_four_mul (B : PrimeBand l) {P : Finset (Ang × Ang)}
    (hP : P ⊆ B.reps ×ˢ B.reps) (hM : 16 ≤ short l) (hq : 0 < q) (hqM : q ≤ short l ^ m) :
    (badPairsIn P q).card ≤ 4 * m * B.reps.card := by
  calc (badPairsIn P q).card ≤ 2 * (badReps B q).card * B.reps.card := card_badPairsIn_le B hP q
    _ ≤ 2 * (2 * m) * B.reps.card := by gcongr; exact card_badReps_le B hM hq hqM
    _ = _ := by ring

/-- For `P = B.reps.offDiag`, normalization is still by the full `J²`. -/
theorem badPairsIn_fraction_le (B : PrimeBand l) {P : Finset (Ang × Ang)}
    (hP : P ⊆ B.reps ×ˢ B.reps) (hM : 16 ≤ short l) (hq : 0 < q) (hqM : q ≤ short l ^ m) :
    ((badPairsIn P q).card : ℝ) / (B.reps.card : ℝ) ^ 2 ≤ 4 * (m : ℝ) / B.reps.card := by
  by_cases hJ : (B.reps.card : ℝ) = 0
  · simp [hJ]
  calc ((badPairsIn P q).card : ℝ) / (B.reps.card : ℝ) ^ 2 ≤
      (4 * (m : ℝ) * B.reps.card) / (B.reps.card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_badPairsIn_le_four_mul B hP hM hq hqM)
          (sq_nonneg _)
    _ = _ := by rw [pow_two, mul_div_mul_right _ _ hJ]

/-- On the remaining pairs the product of the two rational prime norms is a unit modulo `q`
(in coprimality form). -/
theorem coprime_norms_mul_of_good (B : PrimeBand l) {P : Finset (Ang × Ang)}
    (hP : P ⊆ B.reps ×ˢ B.reps) {x : Ang × Ang} (hx : x ∈ P) (hg : x ∉ badPairsIn P q) :
    ((D x.1).toNat * (D x.2).toNat).Coprime q := by
  have hn : ¬ ((D x.1).toNat ∣ q ∨ (D x.2).toNat ∣ q) := fun h => hg (Finset.mem_filter.mpr ⟨hx, h⟩)
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp (hP hx)
  exact ((B.prime _ h₁).coprime_iff_not_dvd.mpr (fun h => hn (.inl h))).mul_left
    ((B.prime _ h₂).coprime_iff_not_dvd.mpr (fun h => hn (.inr h)))

private theorem norm_sum_le_mul_card {α : Type*} (S : Finset α) (F : α → ℂ) {A : ℝ}
    (hF : ∀ x ∈ S, ‖F x‖ ≤ A) : ‖∑ x ∈ S, F x‖ ≤ A * (S.card : ℝ) := by
  simpa [nsmul_eq_mul, mul_comm] using norm_sum_le_of_le S hF

/-- Optional one-index omission bound for means, normalized by the original `J`. -/
theorem norm_badReps_mean_le (B : PrimeBand l) (hM : 16 ≤ short l) (hq : 0 < q)
    (hqM : q ≤ short l ^ m) (F : Ang → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ b ∈ badReps B q, ‖F b‖ ≤ A) :
    ‖(∑ b ∈ badReps B q, F b) / (B.reps.card : ℂ)‖ ≤ A * (2 * (m : ℝ) / B.reps.card) := by
  rw [norm_div, Complex.norm_natCast]
  calc ‖∑ b ∈ badReps B q, F b‖ / (B.reps.card : ℝ) ≤
      (A * (badReps B q).card) / (B.reps.card : ℝ) :=
        div_le_div_of_nonneg_right (norm_sum_le_mul_card _ _ hF) (Nat.cast_nonneg _)
    _ = _ := mul_div_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (badReps_fraction_le B hM hq hqM) hA

/-- Loss for discarding the exceptional pairs of a single tuple with bounded error `A`. -/
theorem norm_badPairsIn_avg_le (B : PrimeBand l) {P : Finset (Ang × Ang)}
    (hP : P ⊆ B.reps ×ˢ B.reps) (hM : 16 ≤ short l) (hq : 0 < q) (hqM : q ≤ short l ^ m)
    (F : Ang × Ang → ℂ) {A : ℝ} (hA : 0 ≤ A) (hF : ∀ x ∈ badPairsIn P q, ‖F x‖ ≤ A) :
    ‖(∑ x ∈ badPairsIn P q, F x) / (B.reps.card : ℂ) ^ 2‖ ≤
      A * (4 * (m : ℝ) / B.reps.card) := by
  rw [norm_div, norm_pow, Complex.norm_natCast]
  calc ‖∑ x ∈ badPairsIn P q, F x‖ / (B.reps.card : ℝ) ^ 2 ≤
      (A * (badPairsIn P q).card) / (B.reps.card : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (norm_sum_le_mul_card _ _ hF) (sq_nonneg _)
    _ = _ := mul_div_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (badPairsIn_fraction_le B hP hM hq hqM) hA

/-- Aggregate over atom tuples *after* counting exceptions for each tuple. In particular
`q t` need not be constant. For differences of two unit-bounded terms take `A = 2`. -/
theorem norm_weighted_badPairsIn_avg_le {τ : Type*} (B : PrimeBand l) {P : Finset (Ang × Ang)}
    (hP : P ⊆ B.reps ×ˢ B.reps) (hM : 16 ≤ short l) (T : Finset τ) (q : τ → ℕ)
    (hq : ∀ t ∈ T, 0 < q t ∧ q t ≤ short l ^ m) (c : τ → ℂ) (F : τ → Ang × Ang → ℂ)
    {A : ℝ} (hA : 0 ≤ A) (hF : ∀ t ∈ T, ∀ x ∈ badPairsIn P (q t), ‖F t x‖ ≤ A) :
    ‖∑ t ∈ T, c t * ((∑ x ∈ badPairsIn P (q t), F t x) / (B.reps.card : ℂ) ^ 2)‖ ≤
      (∑ t ∈ T, ‖c t‖) * (A * (4 * (m : ℝ) / B.reps.card)) := by
  rw [Finset.sum_mul]
  apply norm_sum_le_of_le
  intro t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_badPairsIn_avg_le B hP hM (hq t ht).1 (hq t ht).2 (F t) hA (hF t ht)) (norm_nonneg _)

end E773.GramExceptions
