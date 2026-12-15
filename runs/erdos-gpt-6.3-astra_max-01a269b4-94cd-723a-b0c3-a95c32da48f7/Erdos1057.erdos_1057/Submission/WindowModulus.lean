import Submission.Modulus

namespace Erdos1057

private lemma window_factor_count {a n R : ℕ} (ha : 10 ≤ a) (hn : 64 ≤ n)
    (hR : 0 < R) (hR' : R ≤ (n ^ n) ^ 2) : R.primeFactors.card ≤ n ^ a := by
  have hcount : R.primeFactors.card ≤ n * n * 2 := by
    apply (Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).mp
    calc
      2 ^ R.primeFactors.card = ∏ _p ∈ R.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ R.primeFactors, p := Finset.prod_le_prod' fun _ hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ R := Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)
      _ ≤ (n ^ n) ^ 2 := hR'
      _ ≤ ((2 ^ n) ^ n) ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
      _ = 2 ^ (n * n * 2) := by rw [pow_mul, pow_mul]
  calc
    R.primeFactors.card ≤ n * n * 2 := hcount
    _ ≤ n * n * n := Nat.mul_le_mul_left _ (by omega)
    _ = n ^ 3 := by ring
    _ ≤ n ^ a := Nat.pow_le_pow_right (by omega) (by omega)

private lemma window_exponent {a n u : ℕ} (ha : 10 ≤ a) (hu : 10 * (a + 3) ≤ u) :
    2 * (a + 3) * a * n ^ a + n * 2 * (a + 3) + u * (3 * n) ≤ 2 * u * a * n ^ a := by
  have hn : n ≤ n ^ a := Nat.le_self_pow (by omega) n
  have hcoeff : 2 * (a + 3) * a + 2 * (a + 3) + 3 * u ≤ 2 * u * a := by
    linarith only [ha, hu, Nat.mul_le_mul_right a hu, Nat.mul_le_mul_right u ha]
  calc
    _ = 2 * (a + 3) * a * n ^ a + 2 * (a + 3) * n + 3 * u * n := by ring
    _ ≤ (2 * (a + 3) * a + 2 * (a + 3) + 3 * u) * n ^ a := by
      rw [add_mul, add_mul]
      gcongr
    _ ≤ _ := Nat.mul_le_mul_right _ hcoeff

/-- Enlarge the factorial modulus by powers of `R` and `n`. Only the first
of these can introduce primes above `n ^ a`. -/
theorem window_modulus {a n u R : ℕ} (ha : 10 ≤ a) (hn : 64 ≤ n)
    (hu : 10 * (a + 16) * (a + 3) ≤ u) (hR : 0 < R) (hR' : R ≤ (n ^ n) ^ 2) :
    ∃ L : ℕ, R ∣ L ∧ n ^ (u * (3 * n)) ≤ L ∧ L ≤ n ^ (2 * u * a * n ^ a) ∧
      Nat.primesLE (n ^ a) ⊆ L.primeFactors ∧ L.primeFactors.card ≤ 2 * n ^ a ∧
      ∀ p ∈ L.primeFactors, n ^ (a + 3) ≤ p ^ L.factorization p := by
  have hu' : 10 * (a + 3) ≤ u := (Nat.mul_le_mul_right _ (show 10 ≤ 10 * (a + 16) by omega)).trans hu
  have hu0 : 0 < u := by omega
  have hn0 : 0 < n := by omega
  have hna : n ≤ n ^ a := Nat.le_self_pow (by omega) n
  obtain ⟨M, hMlo, hMhi, hMsupp, hMpow, -⟩ :=
    factorial_modulus (a := a) (n := n) (u := a + 3) (by omega) (by omega) le_rfl
  let L := M * R ^ (a + 3) * n ^ (u * (3 * n))
  have hM : 0 < M := (Nat.pow_pos hn0).trans_le hMlo
  have hL : L ≠ 0 := by unfold L; positivity
  have hMdiv : M ∣ L := (dvd_mul_right _ _).mul_right _
  have hRdiv : R ^ (a + 3) ∣ L := (dvd_mul_left _ _).mul_right _
  have hsupp : L.primeFactors = Nat.primesLE (n ^ a) ∪ R.primeFactors := by
    have hsub : n.primeFactors ⊆ Nat.primesLE (n ^ a) ∪ R.primeFactors := by
      intro p hp
      exact Finset.mem_union.mpr <| Or.inl <| Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans hna, Nat.prime_of_mem_primeFactors hp⟩
    have hRpow : R ^ (a + 3) ≠ 0 := pow_ne_zero _ hR.ne'
    unfold L
    rw [Nat.primeFactors_mul (mul_ne_zero hM.ne' hRpow) (pow_ne_zero _ hn0.ne'),
      Nat.primeFactors_mul hM.ne' hRpow, Nat.primeFactors_pow R (show a + 3 ≠ 0 by omega),
      Nat.primeFactors_pow n (show u * (3 * n) ≠ 0 by positivity), hMsupp,
      Finset.union_eq_left.mpr hsub]
  refine ⟨L, (dvd_pow_self R (show a + 3 ≠ 0 by omega)).trans hRdiv, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_left _ (by positivity)
  · calc
      L ≤ n ^ (2 * (a + 3) * a * n ^ a) * ((n ^ n) ^ 2) ^ (a + 3) * n ^ (u * (3 * n)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hMhi (Nat.pow_le_pow_left hR' _))
      _ = n ^ (2 * (a + 3) * a * n ^ a + n * 2 * (a + 3) + u * (3 * n)) := by
        rw [← pow_mul n n 2, ← pow_mul, ← pow_add, ← pow_add]
      _ ≤ n ^ (2 * u * a * n ^ a) := Nat.pow_le_pow_right hn0 (window_exponent ha hu')
  · rw [hsupp]
    exact Finset.subset_union_left
  · have hcard : (Nat.primesLE (n ^ a)).card ≤ n ^ a := by
      rw [Nat.primesLE_eq_filter_Ioc_zero]
      exact (Finset.card_filter_le ..).trans (by simp)
    rw [hsupp, two_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add hcard (window_factor_count ha hn hR hR'))
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases hle : p ≤ n ^ a
    · have hpm : p ∈ M.primeFactors := by
        rw [hMsupp]
        exact Nat.mem_primesLE.mpr ⟨hle, hpr⟩
      exact (hMpow p hpm).trans (Nat.pow_le_pow_right hpr.pos
        ((Nat.factorization_le_iff_dvd hM.ne' hL).mpr hMdiv p))
    · rw [hsupp] at hp
      have hpR := (Finset.mem_union.mp hp).resolve_left fun h => hle (Nat.le_of_mem_primesLE h)
      have hpd : p ^ (a + 3) ∣ L :=
        (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hpR) _).trans hRdiv
      exact (Nat.pow_le_pow_left (hna.trans (le_of_not_ge hle)) _).trans
        (Nat.pow_le_pow_right hpr.pos ((hpr.pow_dvd_iff_le_factorization hL).mp hpd))

/-- Discard the small entries and the prime factors of `L` before selecting
an exact-size subset. -/
theorem window_thin {a n u w L : ℕ} (hn : 64 ≤ n) (hu : 10 * (a + 16) * (a + 3) ≤ u)
    (hw : 1 ≤ w) (hL : L.primeFactors.card ≤ 2 * n ^ a) (P : Finset ℕ)
    (hP : n ^ ((u - 1) * w) ≤ P.card) :
    ∃ P' : Finset ℕ, P' ⊆ P ∧ P'.card = n ^ (((u - 1) * w) - 2) ∧
      ∀ p ∈ P', n ^ (((u - 1) * w) - 1) < p ∧ p ∉ L.primeFactors := by
  let k := (u - 1) * w
  have hu' : a + 3 ≤ u := (Nat.le_mul_of_pos_left _ (show 0 < 10 * (a + 16) by omega)).trans hu
  have hk : a + 2 ≤ k := (show a + 2 ≤ u - 1 by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hsmall : n ^ (k - 2) < n ^ (k - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hfactors : L.primeFactors.card ≤ 2 * n ^ (k - 1) :=
    hL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hfour : 4 * n ^ (k - 1) ≤ P.card := calc
    4 * n ^ (k - 1) ≤ n * n ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    _ ≤ P.card := hP
  have hcard : n ^ (k - 2) ≤ (P \ (Finset.range (n ^ (k - 1) + 1) ∪ L.primeFactors)).card := by
    refine le_trans ?_ (Finset.le_card_sdiff _ _)
    have hbad := Finset.card_union_le (Finset.range (n ^ (k - 1) + 1)) L.primeFactors
    rw [Finset.card_range] at hbad
    omega
  obtain ⟨P', hsub, hsize⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨P', hsub.trans Finset.sdiff_subset, hsize, ?_⟩
  intro p hp
  obtain ⟨hlarge, hnot⟩ := Finset.notMem_union.mp (Finset.mem_sdiff.mp (hsub hp)).2
  exact ⟨by simpa using hlarge, hnot⟩

end Erdos1057
