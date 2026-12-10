import Submission.LogArithmetic

/-!
# Height witnesses and the cardinality bound

Primitivity supplies a row witness for each supported prime dividing a largest
entry. These witnesses cover its logarithmic height. Cauchy--Schwarz and an
abstract squared-row capacity then give the polynomial cardinality bound.
Witness rows are indexed with multiplicity; they need not be distinct.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- A prime cannot divide every member of a primitive finite set. -/
lemma exists_mem_not_dvd_of_gcd_eq_one {A : Finset ℕ} (hg : A.gcd id = 1)
    {p : ℕ} (hp : p.Prime) : ∃ x ∈ A, ¬p ∣ x := by
  by_contra! h
  have hd : p ∣ A.gcd id := Finset.dvd_gcd_iff.mpr h
  rw [hg] at hd
  exact hp.not_dvd_one hd

/-- Aggregate a finite family of height witnesses using squared-row capacity.
The witness map is not required to be injective. -/
lemma height_witness_sq_aggregation {ι : Type*} [Fintype ι]
    {A B : Finset ℕ} {T C : ℝ} (w : ι → ℕ)
    (hw : ∀ i, w i ∈ A) (hBA : B ⊆ A) (hT : 0 ≤ T)
    (hcover : ∀ b ∈ B, T ≤ ∑ i, pairHeight (w i) b)
    (hrow : ∀ a ∈ A, ∑ b ∈ A, (pairHeight a b) ^ 2 ≤ C) :
    (B.card : ℝ) * T ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * C := by
  classical
  calc
    (B.card : ℝ) * T ^ 2 = ∑ b ∈ B, T ^ 2 := by simp
    _ ≤ ∑ b ∈ B, (Fintype.card ι : ℝ) * ∑ i, (pairHeight (w i) b) ^ 2 := by
      apply Finset.sum_le_sum
      intro b hb
      calc
        T ^ 2 ≤ (∑ i, pairHeight (w i) b) ^ 2 :=
          pow_le_pow_left₀ hT (hcover b hb) 2
        _ ≤ (Fintype.card ι : ℝ) * ∑ i, (pairHeight (w i) b) ^ 2 := by
          simpa using (sq_sum_le_card_mul_sum_sq
            (s := Finset.univ) (f := fun i => pairHeight (w i) b))
    _ = (Fintype.card ι : ℝ) * ∑ i, ∑ b ∈ B, (pairHeight (w i) b) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (Fintype.card ι : ℝ) * ∑ _i : ι, C := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (hrow (w i) (hw i))
      exact Finset.sum_le_sum_of_subset_of_nonneg hBA (fun b _ _ => sq_nonneg _)
    _ = (Fintype.card ι : ℝ) ^ 2 * C := by simp; ring

/-- Cover the largest entry's logarithmic height by a primitive family of rows,
then aggregate the cover using the given row capacity. -/
theorem log_height_sq_card_le_of_row_capacity {A S : Finset ℕ} {H : ℕ} {W : ℝ}
    (hA : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1)
    (hH : H ∈ A) (hmax : ∀ a ∈ A, a ≤ H) (hH2 : 2 ≤ H)
    (hS : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hrow : ∀ a ∈ A, ∑ b ∈ A, (pairHeight a b) ^ 2 ≤ 8 * (S.card : ℝ) * W ^ 2) :
    ((A.card : ℝ) - 1) * Real.log (H : ℝ) ^ 2 ≤
      8 * (S.card : ℝ) * ((S.card : ℝ) + 1) ^ 2 * W ^ 2 := by
  classical
  let P := S.filter (fun p => p ∣ H)
  have hwitness : ∀ p : P, ∃ x ∈ A, ¬(p : ℕ) ∣ x := by
    intro p
    exact exists_mem_not_dvd_of_gcd_eq_one hg
      (hS p (Finset.mem_filter.mp p.property).1)
  choose x hx hpx using hwitness
  let w : Option P → ℕ := fun i => i.elim H x
  have hw : ∀ i, w i ∈ A := by
    intro i
    cases i with
    | none => exact hH
    | some p => exact hx p
  have hcover : ∀ b ∈ A.erase H,
      Real.log (H : ℝ) ≤ ∑ i : Option P, pairHeight (w i) b := by
    intro b hb'
    have hb : b ∈ A := Finset.mem_of_mem_erase hb'
    have hbH : b ≠ H := Finset.ne_of_mem_erase hb'
    have hposH := hA H hH
    have hposb := hA b hb
    have hgsupp : (Nat.gcd H b).primeFactors ⊆ P := by
      intro p hp
      apply Finset.mem_filter.mpr
      have hpg : p ∣ Nat.gcd H b := Nat.dvd_of_mem_primeFactors hp
      refine ⟨?_, hpg.trans (Nat.gcd_dvd_left H b)⟩
      apply hsupp H hH b hb hbH.symm
      exact Nat.primeFactors_mono
        (dvd_add (Nat.gcd_dvd_left H b) (Nat.gcd_dvd_right H b))
        (by omega : H + b ≠ 0) hp
    have hglog : Real.log (Nat.gcd H b : ℝ) =
        ∑ p : P, ((Nat.gcd H b).factorization p : ℝ) * Real.log (p : ℝ) := by
      exact (log_eq_sum_factorization_of_support
        (Nat.gcd_pos_of_pos_left b hposH) hgsupp).trans
        (Finset.sum_coe_sort P (fun p : ℕ =>
          ((Nat.gcd H b).factorization p : ℝ) * Real.log (p : ℝ))).symm
    have hgbound : Real.log (Nat.gcd H b : ℝ) ≤
        ∑ p : P, pairHeight (x p) b := by
      rw [hglog]
      apply Finset.sum_le_sum
      intro p _
      have hp := hS p (Finset.mem_filter.mp p.property).1
      calc
        ((Nat.gcd H b).factorization p : ℝ) * Real.log (p : ℝ) ≤
            (b.factorization p : ℝ) * Real.log (p : ℝ) := by
          apply mul_le_mul_of_nonneg_right _
            (Real.log_nonneg (by exact_mod_cast hp.one_le))
          exact_mod_cast (show (Nat.gcd H b).factorization p ≤ b.factorization p by
            rw [Nat.factorization_gcd hposH.ne' hposb.ne', Finsupp.inf_apply]
            exact min_le_right _ _)
        _ ≤ pairHeight (x p) b :=
          factorization_mul_log_le_pairHeight hp (hpx p) (hA _ (hx p)) hposb
    rw [Fintype.sum_option]
    change Real.log (H : ℝ) ≤ pairHeight H b + ∑ p : P, pairHeight (x p) b
    have hheight : pairHeight H b =
        Real.log (H : ℝ) - Real.log (Nat.gcd H b : ℝ) := by
      rw [pairHeight, max_eq_left (by exact_mod_cast hmax b hb : (b : ℝ) ≤ H)]
    rw [hheight]
    linarith
  have hlog : 0 ≤ Real.log (H : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  have hbound := height_witness_sq_aggregation w hw (Finset.erase_subset H A)
    hlog hcover hrow
  have hcard : (Fintype.card (Option P) : ℝ) ≤ (S.card : ℝ) + 1 := by
    simp only [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one]
    have hP : (P.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le S (fun p => p ∣ H)
    linarith
  have hcardA : 1 ≤ A.card := Finset.card_pos.mpr ⟨H, hH⟩
  have herase : ((A.erase H).card : ℝ) = (A.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hH, Nat.cast_sub hcardA, Nat.cast_one]
  rw [← herase]
  calc
    ((A.erase H).card : ℝ) * Real.log (H : ℝ) ^ 2 ≤
        (Fintype.card (Option P) : ℝ) ^ 2 * (8 * (S.card : ℝ) * W ^ 2) := hbound
    _ ≤ ((S.card : ℝ) + 1) ^ 2 * (8 * (S.card : ℝ) * W ^ 2) := by
      gcongr
    _ = 8 * (S.card : ℝ) * ((S.card : ℝ) + 1) ^ 2 * W ^ 2 := by ring

/-- The final height-witness cardinality bound, assuming abstract row capacity. -/
theorem card_le_of_height_row_capacity {A S : Finset ℕ} {H : ℕ} {W : ℝ}
    (hA : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1)
    (hH : H ∈ A) (hmax : ∀ a ∈ A, a ≤ H) (hH2 : 2 ≤ H)
    (hS : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hW : 0 ≤ W) (hWle : W ≤ 2 * (S.card : ℝ) * Real.log (H : ℝ))
    (hrow : ∀ a ∈ A, ∑ b ∈ A, (pairHeight a b) ^ 2 ≤ 8 * (S.card : ℝ) * W ^ 2) :
    A.card ≤ 1 + 32 * S.card ^ 3 * (S.card + 1) ^ 2 := by
  have hheight := log_height_sq_card_le_of_row_capacity hA hg hH hmax hH2 hS hsupp hrow
  have hlog : 0 < Real.log (H : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have hWsq : W ^ 2 ≤ (2 * (S.card : ℝ) * Real.log (H : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hW hWle 2
  have hscaled : ((A.card : ℝ) - 1) * Real.log (H : ℝ) ^ 2 ≤
      (32 * (S.card : ℝ) ^ 3 * ((S.card : ℝ) + 1) ^ 2) * Real.log (H : ℝ) ^ 2 := by
    calc
      ((A.card : ℝ) - 1) * Real.log (H : ℝ) ^ 2 ≤
          8 * (S.card : ℝ) * ((S.card : ℝ) + 1) ^ 2 * W ^ 2 := hheight
      _ ≤ 8 * (S.card : ℝ) * ((S.card : ℝ) + 1) ^ 2 *
          (2 * (S.card : ℝ) * Real.log (H : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  have hreal : (A.card : ℝ) ≤ 1 + 32 * (S.card : ℝ) ^ 3 * ((S.card : ℝ) + 1) ^ 2 := by
    have hcancel : (A.card : ℝ) - 1 ≤ 32 * (S.card : ℝ) ^ 3 * ((S.card : ℝ) + 1) ^ 2 :=
      (mul_le_mul_iff_left₀ (sq_pos_of_pos hlog)).mp hscaled
    linarith
  exact_mod_cast hreal

end Erdos126Aux
