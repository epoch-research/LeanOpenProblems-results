import Submission.Base

/-! Selection of distinct Fermat moduli with controlled normalized product. -/

namespace SplitDSS

/-- A nontrivial gcd with `m` can occur at most once, since distinct Fermat
numbers are coprime. Thus beyond some index every Fermat number is coprime to `m`. -/
private theorem coprime_tail (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ t, N ≤ t → Nat.Coprime (Nat.fermatNumber t) m := by
  let d (t : ℕ) := Nat.gcd (Nat.fermatNumber t) m
  let bad : Set ℕ := {t | d t ≠ 1}
  have hfin : bad.Finite := by
    apply (Set.finite_Iic m).of_injOn (f := d)
    · intro t _
      exact Nat.le_of_dvd hm (Nat.gcd_dvd_right _ _)
    · intro i hi j _ hij
      by_contra hne
      have hdj : d i ∣ Nat.fermatNumber j := by
        rw [hij]
        exact Nat.gcd_dvd_left _ _
      exact hi (Nat.eq_one_of_dvd_coprimes (Nat.coprime_fermatNumber_fermatNumber hne)
        (Nat.gcd_dvd_left _ _) hdj)
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 2, by omega, ?_⟩
  intro t ht
  by_contra h
  have : t ≤ M := hM (show t ∈ bad from h)
  omega

/-- The excess of the normalized Fermat number above `1`. -/
private noncomputable def fermatError (t : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 ^ t : ℕ)

private theorem normalized_fermat (t : ℕ) :
    (Nat.fermatNumber t : ℝ) / (2 : ℝ) ^ (2 ^ t : ℕ) = 1 + fermatError t := by
  simp [Nat.fermatNumber, fermatError, add_div]

private theorem fermatError_succ (t : ℕ) : fermatError (t + 1) = fermatError t ^ 2 := by
  simp only [fermatError, pow_succ (2 : ℕ) t, pow_mul]

/-- The identity `(1 - x) * (1 + x) = 1 - x²` telescopes along the block. -/
private theorem telescope_product (N n : ℕ) :
    (1 - fermatError N) * (∏ k ∈ Finset.range n, (1 + fermatError (N + k))) =
      1 - fermatError (N + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.add_succ, fermatError_succ]
    ring

private theorem prod_bound (N n : ℕ) (hN : 2 ≤ N) :
    (∏ k ∈ Finset.range n, (1 + fermatError (N + k))) ≤ 16 / 15 := by
  have hsmall : fermatError N ≤ 1 / 16 := calc
    fermatError N ≤ fermatError 2 := by
      unfold fermatError
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right (by decide) hN)
    _ = _ := by norm_num [fermatError]
  have hnonneg (k : ℕ) : 0 ≤ fermatError k := by unfold fermatError; positivity
  have hprod : 0 ≤ ∏ k ∈ Finset.range n, (1 + fermatError (N + k)) :=
    Finset.prod_nonneg fun k _ => add_nonneg zero_le_one (hnonneg _)
  have h := mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall (1 : ℝ)) hprod
  rw [telescope_product] at h
  linarith [hnonneg (N + n)]

/-- Choose different Fermat indices on a coprime tail, with bounded product of
normalized moduli. -/
theorem choose_moduli {ι : Type*} [Fintype ι] (a : ι → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ t : ι → ℕ, (∀ i, 2 ≤ t i) ∧ Function.Injective t ∧
      (∀ i, Nat.Coprime (Nat.fermatNumber (t i)) (a i)) ∧
      (∏ i, ((Nat.fermatNumber (t i) : ℝ) / (2 : ℝ) ^ (2 ^ (t i) : ℕ))) ≤ 16 / 15 := by
  classical
  obtain ⟨N, hN, hC⟩ := coprime_tail (∏ i, a i) (Finset.prod_pos fun i _ => ha i)
  let e := Fintype.equivFin ι
  let t (i : ι) := N + (e i : ℕ)
  have ht (i : ι) : N ≤ t i := Nat.le_add_right _ _
  refine ⟨t, fun i => hN.trans (ht i), ?_, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Fin.ext (Nat.add_left_cancel hij))
  · exact fun i => (hC (t i) (ht i)).of_dvd_right (Finset.dvd_prod_of_mem a (Finset.mem_univ i))
  · calc
      _ = ∏ j : Fin (Fintype.card ι), (1 + fermatError (N + (j : ℕ))) :=
        Fintype.prod_equiv e _ _ fun i => normalized_fermat (t i)
      _ = ∏ j ∈ Finset.range (Fintype.card ι), (1 + fermatError (N + j)) :=
        Fin.prod_univ_eq_prod_range (fun j => 1 + fermatError (N + j)) _
      _ ≤ _ := prod_bound _ _ hN

end SplitDSS
