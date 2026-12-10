import Submission.FarPrime
import Submission.Sieve

/-! Covering a set of positive integers by two families of prime-power classes. -/

namespace Erdos126

/-- If all members of a pile give a large weight at the same endpoint and prime,
apply the class bound at the *least* valuation occurring in the pile. -/
private theorem pile_card (A S B : Finset ℕ) {H e p : ℕ} (hH : 1 < H)
    (hBA : B ⊆ A) (he : e ∈ A) (hp : p ∈ S) (hpr : ∀ q ∈ S, Nat.Prime q)
    (hpos : ∀ a ∈ A, 0 < a) (hbound : ∀ a ∈ A, ∀ b ∈ A, redSum a b ≤ H)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (redSum a b).primeFactors ⊆ S)
    (hw : ∀ b ∈ B, Real.log H ≤ 8 * (S.card : ℝ) * weight p e b) :
    B.card ≤ 8 * S.card ^ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  obtain ⟨y, hy, hmin⟩ := B.exists_min_image (fun b => (redSum e b).factorization p) hB
  let k := (redSum e y).factorization p
  have hlog : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hbig := hw y hy
  have hk : delta p < k := by
    by_contra! hn
    have hz : weight p e y = 0 := by
      change ((k - delta p : ℕ) : ℝ) * Real.log p = 0
      rw [Nat.sub_eq_zero_of_le hn, Nat.cast_zero, zero_mul]
    rw [hz, mul_zero] at hbig
    exact hlog.not_ge hbig
  have hU := height_succ_le_redSum (hpos e he) (hpos y (hBA hy))
  have hkH : k ≤ Nat.log p H := Nat.le_log_of_pow_le (hpr p hp).one_lt
    ((Nat.ordProj_le p (by omega : redSum e y ≠ 0)).trans (hbound e he y (hBA hy)))
  have hs : (B.card : ℝ) * weight p e y ≤ (S.card : ℝ) * Real.log H :=
    sieve_class S B hpr hp (by omega) (hpos e he) (fun a ha => hpos a (hBA ha))
      (fun a ha b hb => hbound a (hBA ha) b (hBA hb))
      (fun a ha b hb => hsmooth a (hBA ha) b (hBA hb)) hk hkH hmin
  have h := calc
    (B.card : ℝ) * Real.log H ≤ B.card * (8 * (S.card : ℝ) * weight p e y) :=
      mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg _)
    _ = (8 * S.card) * ((B.card : ℝ) * weight p e y) := by ring
    _ ≤ (8 * S.card) * ((S.card : ℝ) * Real.log H) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (8 * (S.card : ℝ) ^ 2) * Real.log H := by ring
  exact_mod_cast (mul_le_mul_iff_left₀ hlog).mp h

/-- Uniform cubic bound for the size of a positive set with restricted
pair-sum prime support. -/
theorem card_le_cubic (A S : Finset ℕ) (hc : 2 ≤ A.card) (hpos : ∀ a ∈ A, 0 < a)
    (hpr : ∀ p ∈ S, Nat.Prime p)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (redSum a b).primeFactors ⊆ S) :
    A.card ≤ 16 * S.card ^ 3 := by
  classical
  obtain ⟨x, hx, z, hz, D, hD, hbound, hfar⟩ := far_endpoints A hc hpos
  let E : Finset ℕ := {x, z}
  have hEA : E ⊆ A := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact hx
    · simpa [Finset.mem_singleton.mp h] using hz
  let pile (e p : ℕ) := A.filter (fun b => Real.log ((2 * D : ℕ) : ℝ) ≤
    8 * (S.card : ℝ) * weight p e b)
  have hcover : A ⊆ E.biUnion (fun e => S.biUnion (pile e)) := by
    intro y hy
    obtain ⟨e, he, hef⟩ := hfar y hy
    have hne : e ≠ y := by
      rintro rfl
      simp only [height_self (hpos e hy), one_pow] at hef
      omega
    obtain ⟨p, hp, hbig⟩ := far_prime S (hpos e (hEA he)) (hpos y hy) hD hef
      (hsmooth e (hEA he) y hy hne)
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hy, hbig⟩⟩⟩
  have hcard (e : ℕ) (he : e ∈ E) (p : ℕ) (hp : p ∈ S) : (pile e p).card ≤ 8 * S.card ^ 2 :=
    pile_card A S _ (H := 2 * D) (by omega) (Finset.filter_subset ..) (hEA he) hp hpr hpos
      hbound hsmooth (fun _ hb => (Finset.mem_filter.mp hb).2)
  calc
    A.card ≤ _ := Finset.card_le_card hcover
    _ ≤ E.card * (S.card * (8 * S.card ^ 2)) := Finset.card_biUnion_le_card_mul _ _ _ fun e he =>
      Finset.card_biUnion_le_card_mul _ _ _ (hcard e he)
    _ ≤ 2 * (S.card * (8 * S.card ^ 2)) := Nat.mul_le_mul_right _ (Finset.card_le_two (a := x) (b := z))
    _ = _ := by ring

/-- Restate the bound using exactly the product of off-diagonal sums, allowing
zero as an element by passing to the positive part. -/
theorem offDiag_bound (A : Finset ℕ) :
    A.card ≤ 16 * ((∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card) ^ 3 + 2 := by
  let P := ∏ x ∈ A.offDiag, (x.1 + x.2)
  let B := A.erase 0
  have hBA : B ⊆ A := Finset.erase_subset ..
  have hpos : ∀ a ∈ B, 0 < a := fun _ ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have hne := (Finset.mem_offDiag.mp hx).2.2
    omega
  have hcard : A.card - 1 ≤ B.card := Finset.pred_card_le_card_erase
  by_cases hc : 2 ≤ B.card
  · have h := card_le_cubic B P.primeFactors hc hpos (fun _ hp => Nat.prime_of_mem_primeFactors hp) (by
      intro a ha b hb hne
      have hg : redSum a b * a.gcd b = a + b := by
        rw [redSum, add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
      have hd : redSum a b ∣ a + b := ⟨a.gcd b, hg.symm⟩
      have hx : (a, b) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hBA ha, hBA hb, hne⟩
      exact Nat.primeFactors_mono (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.1+x.2) hx)) hP)
    change A.card ≤ 16 * P.primeFactors.card ^ 3 + 2
    omega
  · omega

end Erdos126
