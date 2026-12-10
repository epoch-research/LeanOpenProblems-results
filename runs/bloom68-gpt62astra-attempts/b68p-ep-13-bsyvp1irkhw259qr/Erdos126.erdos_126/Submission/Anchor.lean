import Submission.Base

/-! # A height bound relative to an anchor -/

namespace Erdos126

/-- Some other element of `A` has sufficiently large height relative to `H`. -/
theorem exists_far {A S : Finset ℕ} {H : ℕ} (hH : 2 ≤ H) (hm : H ∈ A)
    (hother : ∃ c ∈ A, c ≠ H) (hpos : ∀ x ∈ A, 0 < x)
    (hnop : ∀ p : ℕ, p.Prime → ∃ x ∈ A, ¬ p ∣ x) (hsupp : Supported A S) :
    ∃ b ∈ A, b ≠ H ∧ Real.log (H : ℝ) ≤ ((S.card : ℝ)+1) * Real.log (ht H b : ℝ) := by
  obtain ⟨c, hc, hcH⟩ := hother
  obtain ⟨b, hberase, hmax⟩ := Finset.exists_max_image (A.erase H) (ht H)
    ⟨c, Finset.mem_erase.mpr ⟨hcH, hc⟩⟩
  obtain ⟨hbH, hb⟩ := Finset.mem_erase.mp hberase
  refine ⟨b, hb, hbH, ?_⟩
  have hHpos : 0 < H := by omega
  have hqpos (x : ℕ) : 0 < H / H.gcd x :=
    Nat.div_pos (Nat.gcd_le_left x hHpos) (Nat.gcd_pos_of_pos_left x hHpos)
  have hqle (x : ℕ) : H / H.gcd x ≤ ht H x := Nat.div_le_div_right (le_max_left H x)
  -- The part lost on reducing H/b divides the off-diagonal sum H+b.
  let g := H.gcd b
  have hgH : g ∣ H := Nat.gcd_dvd_left H b
  have hsum : H + b ≠ 0 := (Nat.add_pos_right H (hpos b hb)).ne'
  have hgs : g.primeFactors ⊆ S := Finset.Subset.trans
    (Nat.primeFactors_mono (Nat.dvd_add hgH (Nat.gcd_dvd_right H b)) hsum)
    (hsupp H hm b hb hbH.symm)
  -- Each prime power in g survives reduction against some x missing that prime.
  have hfactor (p : ℕ) (hp : p ∈ g.primeFactors) : p ^ g.factorization p ≤ ht H b := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨x, hx, hpx⟩ := hnop p hprime
    have hxH : x ≠ H := by
      rintro rfl
      exact hpx ((Nat.dvd_of_mem_primeFactors hp).trans hgH)
    have hcop : p.Coprime (H.gcd x) := hprime.coprime_iff_not_dvd.mpr
      fun h => hpx (h.trans (Nat.gcd_dvd_right H x))
    have hdvd : p ^ g.factorization p ∣ H / H.gcd x := by
      apply (hcop.pow_left _).dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left H x)]
      exact (Nat.ordProj_dvd g p).trans hgH
    exact ((Nat.le_of_dvd (hqpos x) hdvd).trans (hqle x)).trans
      (hmax x (Finset.mem_erase.mpr ⟨hxH, hx⟩))
  have hgBound : g ≤ (ht H b) ^ S.card := calc
    g = ∏ p ∈ g.primeFactors, p ^ g.factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.gcd_pos_of_pos_left b hHpos).ne'
    _ ≤ (ht H b) ^ g.primeFactors.card := Finset.prod_le_pow_card _ _ _ hfactor
    _ ≤ _ := Nat.pow_le_pow_right ((hqpos b).trans_le (hqle b)) (Finset.card_le_card hgs)
  have hbound : H ≤ (ht H b) ^ (S.card + 1) := calc
    H = g * (H / g) := (Nat.mul_div_cancel' hgH).symm
    _ ≤ (ht H b) ^ S.card * ht H b := Nat.mul_le_mul hgBound (hqle b)
    _ = _ := (pow_succ _ _).symm
  calc
    Real.log (H : ℝ) ≤ Real.log ((ht H b : ℝ) ^ (S.card + 1)) :=
      Real.log_le_log (by exact_mod_cast hHpos) (by exact_mod_cast hbound)
    _ = _ := by rw [Real.log_pow, Nat.cast_add, Nat.cast_one]

end Erdos126
