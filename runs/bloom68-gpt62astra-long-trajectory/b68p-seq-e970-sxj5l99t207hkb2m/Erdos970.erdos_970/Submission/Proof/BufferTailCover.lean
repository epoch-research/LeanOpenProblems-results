import Submission.Proof.BufferTailMeasure
import Submission.Proof.BufferTailRows
import Submission.Proof.CriticalTransfer

/-! # Finite tail cost on any covered interval

We may complete both the small prefix and the near band: a missing prime
need not be charged to the modulus. Beyond the fixed outer cut only actual
labels are counted. The bounds apply to arbitrary integer shifts and lengths.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Tail
open Finset Real
noncomputable section

/-- Only these far primes incur a per-label cost. -/
def farPrimes (P : Finset ℕ) (L D : ℝ) : Finset ℕ := P.filter fun p => cut L D < (p : ℝ)

/-- Finite union bound relative to an arbitrary prime pool. On the near
band the sum may include *all* primes, independently of `P`. -/
theorem split_loss {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (L H D : ℝ) (a : ℤ) (m : ℕ) :
    let s := primePrefix L H
    ((liv s 1 a m).card : ℝ) ≤ ((liv P 1 a m).card : ℝ) +
      ((∑ p ∈ band L H D, ((liv s p a m).card : ℝ)) +
       (∑ p ∈ farPrimes P L D, ((liv s p a m).card : ℝ))) := by
  intro s
  let B := band L H D
  let F := farPrimes P L D
  let row := fun p => liv s p a m
  have hsub : liv s 1 a m ⊆ liv P 1 a m ∪ (B.biUnion row ∪ F.biUnion row) := by
    intro x hx
    obtain ⟨hxI, h₁, hs⟩ := mem_filter.mp hx
    by_cases hall : ∀ p ∈ P, ¬ p ∣ x.natAbs
    · exact mem_union_left _ (mem_filter.mpr ⟨hxI, h₁, hall⟩)
    push Not at hall
    obtain ⟨p, hp, hd⟩ := hall
    have hrow : x ∈ row p := mem_filter.mpr ⟨hxI, hd, hs⟩
    refine mem_union_right _ ?_
    by_cases hpb : (p : ℝ) ≤ cut L D
    · have hz : cut L H < (p : ℝ) := lt_of_not_ge fun hle =>
        hs p (mem_prefix_iff.mpr ⟨hP p hp, hle⟩) hd
      exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_band.mpr ⟨hP p hp, hz, hpb⟩, hrow⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, lt_of_not_ge hpb⟩, hrow⟩)
  have hc : (liv s 1 a m).card ≤ (liv P 1 a m).card +
      ((∑ p ∈ B, (row p).card) + ∑ p ∈ F, (row p).card) :=
    (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left
      ((card_union_le ..).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)) _))
  exact_mod_cast hc

/-- Sum of actual near-row counts on the entire half-open band. -/
theorem near_tail {m : ℕ} {H D : ℝ} (hL : 64 ≤ log m) (hsq : H ^ 2 ≤ log m)
    (hD : 1 ≤ D) (hDH : D ≤ H) (a : ℤ) :
    (∑ p ∈ band (log m) H D, ((liv (primePrefix (log m) H) p a m).card : ℝ)) ≤
      (8 * (H - D) + nearError) * secondaryUnit m := by
  have hm := zero_lt_one.trans ((log_pos_iff m.cast_nonneg).mp (by linarith only [hL]))
  obtain ⟨hn, hb⟩ := near_measure hm hL hD hDH hsq
  apply (sum_le_sum (fun p hp => near_row_cap hL hsq hD hp a)).trans
  rw [sum_add_distrib]
  exact (add_le_add hn hb).trans_eq (by unfold nearError; ring)

/-- The summed common-level far cost, for any `k` labels and without a
largest-prime constraint. -/
theorem far_tail {m k : ℕ} {H D : ℝ} (hL : 64 ≤ log m) (hsq : H ^ 2 ≤ log m)
    (hD : 1 ≤ D) (hDH : D ≤ H) {F : Finset ℕ} (hFk : F.card ≤ k)
    (hF : ∀ p ∈ F, p.Prime ∧ cut (log m) D < (p : ℝ)) (a : ℤ) :
    (∑ p ∈ F, ((liv (primePrefix (log m) H) p a m).card : ℝ)) ≤
      20 * exp D * ((k : ℝ) * log m / sqrt m) * secondaryUnit m := by
  have h := sum_le_sum (s := F) (fun p hp => far_row_cap hL hsq hD hDH (hF p hp).1 (hF p hp).2 a)
  rw [sum_const, nsmul_eq_mul] at h
  have hu : 0 ≤ secondaryUnit m := div_nonneg m.cast_nonneg (sq_nonneg _)
  apply h.trans
  calc
    _ ≤ (k : ℝ) * (20 * exp D * (log m / sqrt m) * secondaryUnit m) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFk) (by positivity [log_natCast_nonneg m])
    _ = _ := by ring

/-- Finite completion even for a partial cover. Only the number of *far*
labels need be at most `k`. The error `nearError` is independent of all cuts. -/
theorem pool_upper {m k : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {H D : ℝ} (hL : 64 ≤ log m) (hsq : H ^ 2 ≤ log m) (hD : 1 ≤ D) (hDH : D ≤ H)
    (hFk : (farPrimes P (log m) D).card ≤ k) (a : ℤ) :
    ((liv (primePrefix (log m) H) 1 a m).card : ℝ) ≤ ((liv P 1 a m).card : ℝ) +
      (8 * (H - D) + nearError + 20 * exp D * ((k : ℝ) * log m / sqrt m)) * secondaryUnit m := by
  apply (split_loss hP (log m) H D a m).trans
  apply add_le_add le_rfl
  rw [add_mul]
  exact add_le_add (near_tail hL hsq hD hDH a) (far_tail hL hsq hD hDH hFk (fun p hp =>
    ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩) a)

private theorem liv_empty {n m : ℕ} {a : ℤ} (hn : 0 < n) (h : Sharp.Covered n a m) :
    liv n.primeFactors 1 a m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxI, -, hav⟩ := mem_filter.mp hx
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hxI
  have he : ((x - a).toNat : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
  have hh := h (x - a).toNat (by omega)
  rw [he, add_sub_cancel] at hh
  obtain ⟨p, hp, hd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact hav p (hp.mem_primeFactors hpn hn.ne') hd

/-- On a full cover the buffered prefix is paid for entirely by the two
tails. `D` can be fixed after the absolute near-band error is known. -/
theorem covered_upper {m k n : ℕ} {a : ℤ} (hn : 0 < n) (hk : n.primeFactors.card ≤ k)
    (h : Sharp.Covered n a m) {H D : ℝ} (hL : 64 ≤ log m) (hsq : H ^ 2 ≤ log m)
    (hD : 1 ≤ D) (hDH : D ≤ H) :
    ((liv (primePrefix (log m) H) 1 a m).card : ℝ) ≤
      (8 * (H - D) + nearError + 20 * exp D * ((k : ℝ) * log m / sqrt m)) * secondaryUnit m := by
  simpa only [liv_empty hn h, card_empty, Nat.cast_zero, zero_add] using
    pool_upper (P := n.primeFactors) (fun _ => Nat.prime_of_mem_primeFactors) hL hsq hD hDH
      ((card_filter_le ..).trans hk) a

end
end Erdos970.Research.Brun.Edge.Buffer.Tail
