import Submission.ClassBound

/-!
# Counting far neighbors

For each far neighbor, select a prime carrying a large share of the logarithm
of its reduced sum. The minimum exponent among neighbors selected by a prime
puts them in a common prime-power class, to which `class_bound` applies.
-/

namespace Erdos126

/-- Logarithmic weight of the exponent at `p` left after discounting the factor `2`. -/
private noncomputable def excessWeight (m p : ℕ) : ℝ :=
  (↑(m.factorization p - (2 : ℕ).factorization p) : ℝ) * Real.log p

private lemma log_sub_log_two_le {m : ℕ} {S : Finset ℕ} (hm : m ≠ 0)
    (hsupp : m.primeFactors ⊆ S) :
    Real.log m - Real.log 2 ≤ ∑ p ∈ S, excessWeight m p := by
  calc
    _ ≤ (∑ p ∈ S, (m.factorization p : ℝ) * Real.log p) -
        (∑ p ∈ S, ((2 : ℕ).factorization p : ℝ) * Real.log p) := by
      rw [sum_factor_log_eq hm hsupp]
      exact sub_le_sub_left (sum_factor_log_le (m := 2) (by decide) S) _
    _ = ∑ p ∈ S, ((m.factorization p : ℝ) - ((2 : ℕ).factorization p : ℝ)) * Real.log p := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show m.factorization p ≤ m.factorization p - (2 : ℕ).factorization p +
        (2 : ℕ).factorization p by omega)

/-- In a far reduced sum, some prime accounts for at least `log M / (8 * S.card)`. -/
private lemma exists_far_prime {m M : ℕ} {S : Finset ℕ} (hm : 3 ≤ m) (hM : 1 < M)
    (hfar : M ≤ m ^ 2) (hsupp : m.primeFactors ⊆ S) :
    ∃ p ∈ S, Real.log M ≤ 8 * (S.card : ℝ) * excessWeight m p := by
  have hpow : (2 : ℝ) ^ 4 ≤ (m : ℝ) ^ 3 := calc
    _ ≤ (3 : ℝ) ^ 3 := by norm_num
    _ ≤ _ := by gcongr; exact_mod_cast hm
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4) hpow
  have hlogM := Real.log_le_log (by exact_mod_cast (show 0 < M by omega) : (0 : ℝ) < M)
    (show (M : ℝ) ≤ (m : ℝ) ^ 2 by exact_mod_cast hfar)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog hlogM
  have hmass : Real.log M ≤ 8 * ∑ p ∈ S, excessWeight m p := by
    linarith only [log_sub_log_two_le (by omega : m ≠ 0) hsupp, hlog, hlogM]
  have hS := (Nat.nonempty_primeFactors.mpr (by omega : 1 < m)).mono hsupp
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (excessWeight m) hS
  refine ⟨p, hp, hmass.trans ?_⟩
  have hsum := Finset.sum_le_card_nsmul S (excessWeight m) _ hmax
  simpa only [nsmul_eq_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 8)

/-- A fixed prime can account for only quadratically many neighbors: apply `class_bound`
with the smallest exponent among these neighbors. -/
private lemma card_at_far_prime (B S : Finset ℕ) {a p M : ℕ}
    (hpos : ∀ x ∈ B, 0 < x) (ha : 0 < a)
    (hprime : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (hM : 1 < M)
    (hupper : ∀ x ∈ B, normSum a x ≤ M)
    (hqual : ∀ x ∈ B, Real.log M ≤ 8 * (S.card : ℝ) * excessWeight (normSum a x) p)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → normSum x y ≤ M)
    (hsupp : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (normSum x y).primeFactors ⊆ S) :
    B.card ≤ 8 * S.card ^ 2 := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image (fun x => (normSum a x).factorization p) hB
  let k := (normSum a b).factorization p
  have hlevel (x : ℕ) (hx : x ∈ B) : p ^ k ∣ normSum a x :=
    ((hprime p hp).pow_dvd_iff_le_factorization (normSum_pos ha).ne').2 (hmin x hx)
  have hkM := (Nat.le_of_dvd (normSum_pos ha) (hlevel b hb)).trans (hupper b hb)
  have hc : (B.card : ℝ) * excessWeight (normSum a b) p ≤ (S.card : ℝ) * Real.log M := by
    simpa only [excessWeight, ← mul_assoc, k] using
      class_bound B S hpos ha hprime hp (by omega) hkM hlevel hdiam hsupp
  have hcancel : (B.card : ℝ) * Real.log M ≤ (8 * (S.card : ℝ) ^ 2) * Real.log M := calc
    _ ≤ (B.card : ℝ) * (8 * (S.card : ℝ) * excessWeight (normSum a b) p) :=
      mul_le_mul_of_nonneg_left (hqual b hb) (Nat.cast_nonneg _)
    _ = (8 * (S.card : ℝ)) * ((B.card : ℝ) * excessWeight (normSum a b) p) := by ring
    _ ≤ (8 * (S.card : ℝ)) * ((S.card : ℝ) * Real.log M) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring
  have hlogM := Real.log_pos (by exact_mod_cast hM : 1 < (M : ℝ))
  exact_mod_cast le_of_mul_le_mul_right hcancel hlogM

theorem far_bound (A S : Finset ℕ) {a M : ℕ} (ha : a ∈ A)
    (hpos : ∀ x ∈ A, 0 < x) (hM : 1 < M)
    (hprime : ∀ q ∈ S, Nat.Prime q)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → normSum x y ≤ M)
    (hsupp : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (normSum x y).primeFactors ⊆ S) :
    (A.filter fun x => x ≠ a ∧ M ≤ (normSum a x)^2).card ≤ 8 * S.card^3 := by
  classical
  let F := A.filter fun x => x ≠ a ∧ M ≤ (normSum a x) ^ 2
  let B (p : ℕ) := F.filter fun x => Real.log M ≤ 8 * (S.card : ℝ) * excessWeight (normSum a x) p
  have hF {x : ℕ} (hx : x ∈ F) : x ∈ A ∧ x ≠ a ∧ M ≤ (normSum a x) ^ 2 := Finset.mem_filter.mp hx
  have hcover : F ⊆ S.biUnion B := by
    intro x hx
    obtain ⟨hxA, hxa, hfar⟩ := hF hx
    obtain ⟨p, hp, hqual⟩ := exists_far_prime (three_le_normSum (hpos a ha) (hpos x hxA) hxa.symm)
      hM hfar (hsupp a ha x hxA hxa.symm)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hx, hqual⟩⟩
  have hcard (p : ℕ) (hp : p ∈ S) : (B p).card ≤ 8 * S.card ^ 2 := by
    have hBF : B p ⊆ F := Finset.filter_subset _ _
    have hBA : B p ⊆ A := hBF.trans (Finset.filter_subset _ _)
    apply card_at_far_prime (B p) S (fun x hx => hpos x (hBA hx)) (hpos a ha) hprime hp hM
    · exact fun x hx => hdiam a ha x (hBA hx) (hF (hBF hx)).2.1.symm
    · exact fun _ hx => (Finset.mem_filter.mp hx).2
    · exact fun x hx y hy => hdiam x (hBA hx) y (hBA hy)
    · exact fun x hx y hy => hsupp x (hBA hx) y (hBA hy)
  calc
    F.card ≤ (S.biUnion B).card := Finset.card_le_card hcover
    _ ≤ S.card * (8 * S.card ^ 2) := Finset.card_biUnion_le_card_mul S B _ hcard
    _ = _ := by ring

end Erdos126
