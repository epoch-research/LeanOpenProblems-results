import Submission.SieveCounting

/-!
# Kanold's exponential bound, by an elementary finite sieve

The argument follows the independently reconstructed proof in
`kanold_elementary_report.md`: an exact head--tail count, an elementary rational
pairing estimate, three numerical induction bases, and parity lifting.
This is an exponential partial bound, not the unresolved quadratic assertion.
-/

namespace CoveringInfrastructure

/-- A convenient elementary lower bound for the ordered odd primes.
Skipping the composite number nine is enough for all seven small cases. -/
def oddRank (j : ℕ) : ℕ := if j < 3 then 2 * j + 3 else 2 * j + 5

/-- Ordered distinct odd primes satisfy the elementary rank bound, with nine skipped. -/
theorem odd_prime_rank {k : ℕ} (q : Fin k ↪o ℕ) (hq : ∀ i, Nat.Prime (q i))
    (hodd : ∀ i, q i ≠ 2) (i : Fin k) : oddRank i.val ≤ q i := by
  have h : ∀ j : ℕ, ∀ hj : j < k, oddRank j ≤ q ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
        intro hj
        have hp := (hq ⟨0, hj⟩).two_le
        have ho := hodd ⟨0, hj⟩
        simp only [oddRank, show 0 < 3 by decide, if_true]
        omega
    | succ j ih =>
        intro hj
        have hj' : j < k := by omega
        have hprev := ih hj'
        have hlt := q.strictMono (show (⟨j, hj'⟩ : Fin k) < ⟨j + 1, hj⟩ by simp)
        have ho₁ := (hq ⟨j, hj'⟩).eq_two_or_odd.resolve_left (hodd ⟨j, hj'⟩)
        have ho₂ := (hq ⟨j + 1, hj⟩).eq_two_or_odd.resolve_left (hodd ⟨j + 1, hj⟩)
        have hnine : q ⟨j + 1, hj⟩ ≠ 9 := by
          intro he
          have hp := hq ⟨j + 1, hj⟩
          rw [he] at hp
          norm_num at hp
        simp only [oddRank] at hprev ⊢
        split_ifs at * <;> omega
  exact h i.val i.isLt

/-- The simpler odd-prime lower bound used in the harmonic tail. -/
theorem odd_prime_rank_basic {k : ℕ} (q : Fin k ↪o ℕ) (hq : ∀ i, Nat.Prime (q i))
    (hodd : ∀ i, q i ≠ 2) (i : Fin k) : 2 * i.val + 3 ≤ q i := by
  have h := odd_prime_rank q hq hodd i
  unfold oddRank at h
  split_ifs at h <;> omega

/-- Reflection pairing bounds the entire possible tail without logarithms or
any theorem about the distribution of primes. -/
theorem odd_harmonic_tail (m : ℕ) :
    (∑ j ∈ Finset.Ico m (3 * m + 2), ((2 * j + 3 : ℕ) : ℚ)⁻¹) < 2 / 3 := by
  let f : ℕ → ℚ := fun j ↦ ((2 * j + 3 : ℕ) : ℚ)⁻¹
  let D : ℚ := (2 * (m : ℚ) + 3) * (6 * (m : ℚ) + 5)
  have hD : 0 < D := by dsimp [D]; positivity
  have href := Finset.sum_Ico_reflect f m (m := 3 * m + 2) (n := 4 * m + 1) (by omega)
  have he₁ : 4 * m + 1 + 1 - (3 * m + 2) = m := by omega
  have he₂ : 4 * m + 1 + 1 - m = 3 * m + 2 := by omega
  rw [he₁, he₂] at href
  have hpair : ∀ j ∈ Finset.Ico m (3 * m + 2),
      f j + f (4 * m + 1 - j) ≤ 8 * ((m : ℚ) + 1) / D := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    have hjlo : (m : ℚ) ≤ j := by exact_mod_cast hj'.1
    have hjhi : (j : ℚ) ≤ 3 * m + 1 := by exact_mod_cast (show j ≤ 3 * m + 1 by omega)
    have hjsub : ((4 * m + 1 - j : ℕ) : ℚ) = 4 * (m : ℚ) + 1 - j := by
      rw [Nat.cast_sub (by omega : j ≤ 4 * m + 1)]
      push_cast
      ring
    have hx : (0 : ℚ) < 2 * j + 3 := by positivity
    have hy : (0 : ℚ) < 8 * m + 5 - 2 * j := by linarith
    have hprod : D ≤ (2 * (j : ℚ) + 3) * (8 * m + 5 - 2 * j) := by
      have hmul := mul_nonneg (sub_nonneg.mpr hjlo) (sub_nonneg.mpr hjhi)
      dsimp only [D]
      nlinarith
    calc
      f j + f (4 * m + 1 - j) =
          8 * ((m : ℚ) + 1) / ((2 * (j : ℚ) + 3) * (8 * m + 5 - 2 * j)) := by
        dsimp only [f]
        push_cast
        rw [hjsub]
        have he : 2 * (4 * (m : ℚ) + 1 - j) + 3 = 8 * m + 5 - 2 * j := by ring
        rw [he]
        field_simp
        ring
      _ ≤ 8 * ((m : ℚ) + 1) / D := by gcongr
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, href, Finset.sum_const, Nat.card_Ico,
    show 3 * m + 2 - m = 2 * m + 2 by omega, nsmul_eq_mul] at hsum
  have hstrict : ((2 * m + 2 : ℕ) : ℚ) * (8 * ((m : ℚ) + 1) / D) < 4 / 3 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hD).mpr
    dsimp only [D]
    push_cast
    nlinarith [show (0 : ℚ) ≤ m by positivity]
  change (∑ j ∈ Finset.Ico m (3 * m + 2), f j) < 2 / 3
  linarith

/-- The rational sufficient length from the elementary head--tail argument. -/
def kanoldCertificate (m t : ℕ) : ℚ :=
  3 * (((t : ℚ) + 1) * 2 ^ m * ((m : ℚ) + 2) / 2 + t)

/-- Increasing the total number of primes by three multiplies the certificate
by at most four (whereas the desired interval length is multiplied by eight). -/
theorem kanoldCertificate_step (m t : ℕ) (ht : 6 ≤ t) :
    kanoldCertificate (m + 1) (t + 2) ≤ 4 * kanoldCertificate m t := by
  have htq : (6 : ℚ) ≤ t := by exact_mod_cast ht
  have hmul : 0 ≤ (2 : ℚ) ^ m * (((t : ℚ) - 1) * m + (t - 5)) := by
    apply mul_nonneg (by positivity)
    have htm := mul_nonneg (show (0 : ℚ) ≤ (t : ℚ) - 1 by linarith)
      (show (0 : ℚ) ≤ m by positivity)
    linarith
  simp only [kanoldCertificate, pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  nlinarith

/-- The three exact bases `k = 8,9,10` close all residue classes modulo three. -/
theorem kanoldCertificate_lt (k : ℕ) (hk : 8 ≤ k) :
    kanoldCertificate (k / 3) (k - k / 3) < (2 : ℚ) ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hsmall : k < 11
      · interval_cases k <;> norm_num [kanoldCertificate]
      · let j := k - 3
        have hj : 8 ≤ j := by dsimp [j]; omega
        have hjk : j < k := by dsimp [j]; omega
        have hind := ih j hjk hj
        have hm : k / 3 = j / 3 + 1 := by dsimp [j]; omega
        have ht : k - k / 3 = (j - j / 3) + 2 := by dsimp [j]; omega
        have he : k = j + 3 := by dsimp [j]; omega
        calc
          kanoldCertificate (k / 3) (k - k / 3) =
              kanoldCertificate (j / 3 + 1) (j - j / 3 + 2) := by rw [ht, hm]
          _ ≤ 4 * kanoldCertificate (j / 3) (j - j / 3) :=
            kanoldCertificate_step _ _ (by omega)
          _ < 4 * (2 : ℚ) ^ j := by linarith
          _ ≤ (2 : ℚ) ^ k := by
            rw [he, pow_add]
            norm_num
            nlinarith [pow_pos (by norm_num : (0 : ℚ) < 2) j]

/-- Eight exact finite numerical certificates (including the empty prime set).
For `k=6,7` the weaker denominators `15,17` still give strict inequalities. -/
theorem odd_small_capacity (k : ℕ) (hk : k ≤ 7) :
    (∑ j ∈ Finset.range k, ⌈(2 : ℚ) ^ k / oddRank j⌉) < (2 : ℤ) ^ k := by
  interval_cases k <;> norm_num [Finset.sum_range_succ, oddRank]

/-- The seven small nonempty odd-prime cases follow from individual residue counts. -/
theorem odd_small_sieveCount_pos (P : Finset ℕ) (hP : IsPrimeSet P)
    (hodd : 2 ∉ P) (hk : P.card ≤ 7) (a : ℤ) :
    0 < sieveCount P a (a + (2 ^ P.card : ℕ)) := by
  let q := P.orderEmbOfFin rfl
  have hq : ∀ i, Nat.Prime (q i) := fun i ↦ hP _ (P.orderEmbOfFin_mem rfl i)
  have ho : ∀ i, q i ≠ 2 := fun i he ↦ hodd (he ▸ P.orderEmbOfFin_mem rfl i)
  have hmap : Finset.univ.map q.toEmbedding = P := P.map_orderEmbOfFin_univ rfl
  have heSum := Finset.sum_map (Finset.univ : Finset (Fin P.card)) q.toEmbedding
    (fun p : ℕ ↦ ⌈(2 : ℚ) ^ P.card / p⌉)
  rw [hmap] at heSum
  have hsum : (∑ p ∈ P, ⌈(2 : ℚ) ^ P.card / p⌉) ≤
      ∑ j : Fin P.card, ⌈(2 : ℚ) ^ P.card / oddRank j.val⌉ := by
    rw [heSum]
    apply Finset.sum_le_sum
    intro j hj
    apply Int.ceil_mono
    have hrank := odd_prime_rank q hq ho j
    have hlo : 0 < oddRank j.val := by unfold oddRank; split_ifs <;> omega
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hlo)
      (by exact_mod_cast hrank)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ⌈(2 : ℚ) ^ P.card / oddRank j⌉)] at hsum
  have hlt := hsum.trans_lt (odd_small_capacity P.card hk)
  apply sieveCount_pos_of_sum_ceil_lt P hP a (a + (2 ^ P.card : ℕ)) (le_add_of_nonneg_right (by positivity))
  simpa only [add_sub_cancel_left, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
    Int.cast_pow, Int.cast_ofNat] using hlt

/-- A numerical head--tail certificate suffices for positive count. -/
theorem sieveCount_pos_of_kanoldCertificate (P T : Finset ℕ) (hP : IsPrimeSet P)
    (hT : IsPrimeSet T) (hdisj : Disjoint P T) (hodd : 2 ∉ P)
    (hsigma : (∑ p ∈ T, (p : ℚ)⁻¹) ≤ 2 / 3) (a : ℤ) (L : ℕ)
    (hcert : kanoldCertificate P.card T.card < (L : ℚ)) :
    0 < sieveCount (P ∪ T) a (a + L) := by
  have hδ := sieveDensity_bounds P hP
  have hlo := sieveDensity_lower P 2 (by decide) (fun p hp ↦ by
    have hp2 := (hP p hp).two_le
    have hpne : p ≠ 2 := fun he ↦ hodd (he ▸ hp)
    omega)
  have hlo' : (2 : ℚ) ≤ sieveDensity P * (P.card + 2) := by
    exact (div_le_iff₀ (by positivity)).mp hlo
  have hmul := mul_le_mul_of_nonneg_left hlo'
    (by positivity : (0 : ℚ) ≤ ((T.card : ℚ) + 1) * 2 ^ P.card / 2)
  have hcertmul := mul_lt_mul_of_pos_left hcert hδ.1
  have hsigmul := mul_le_mul_of_nonneg_left
    (show (1 : ℚ) / 3 ≤ 1 - ∑ p ∈ T, (p : ℚ)⁻¹ by linarith)
    (show (0 : ℚ) ≤ sieveDensity P * L from mul_nonneg hδ.1.le (by positivity))
  have hcount := sieveCount_head_tail P T hP hT hdisj a (a + L) (by omega)
  simp only [add_sub_cancel_left, Int.cast_natCast] at hcount
  dsimp only [kanoldCertificate] at hcertmul
  have hposq : (0 : ℚ) < sieveCount (P ∪ T) a (a + L) := by nlinarith
  exact_mod_cast hposq

/-- For at least eight odd primes, split at one third of the ordered support. -/
theorem odd_large_sieveCount_pos (P : Finset ℕ) (hP : IsPrimeSet P)
    (hodd : 2 ∉ P) (hk : 8 ≤ P.card) (a : ℤ) :
    0 < sieveCount P a (a + (2 ^ P.card : ℕ)) := by
  let k := P.card
  let m := k / 3
  have hm : m < k := by dsimp [m, k]; omega
  let q := P.orderEmbOfFin rfl
  let j : Fin k := ⟨m, hm⟩
  let A := (Finset.Iio j).map q.toEmbedding
  let T := (Finset.Ici j).map q.toEmbedding
  have hq : ∀ i, Nat.Prime (q i) := fun i ↦ hP _ (P.orderEmbOfFin_mem rfl i)
  have ho : ∀ i, q i ≠ 2 := fun i he ↦ hodd (he ▸ P.orderEmbOfFin_mem rfl i)
  have hAP : A ⊆ P := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    exact P.orderEmbOfFin_mem rfl i
  have hTP : T ⊆ P := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    exact P.orderEmbOfFin_mem rfl i
  have hA : IsPrimeSet A := fun p hp ↦ hP p (hAP hp)
  have hT : IsPrimeSet T := fun p hp ↦ hP p (hTP hp)
  have hAodd : 2 ∉ A := fun h ↦ hodd (hAP h)
  have hdisj : Disjoint A T := by
    apply (Finset.disjoint_map q.toEmbedding).mpr
    rw [Finset.disjoint_left]
    intro i hi ht
    exact (not_lt_of_ge (Finset.mem_Ici.mp ht)) (Finset.mem_Iio.mp hi)
  have hunion : A ∪ T = P := by
    have hi : Finset.Iio j ∪ Finset.Ici j = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, Finset.mem_univ, iff_true]
      exact lt_or_ge i j
    dsimp only [A, T]
    rw [← Finset.map_union, hi]
    exact P.map_orderEmbOfFin_univ rfl
  have hcardA : A.card = m := by simp [A, j]
  have hcardT : T.card = k - m := by simp [T, j]
  have hsig : (∑ p ∈ T, (p : ℚ)⁻¹) < 2 / 3 := by
    have hle : (∑ p ∈ T, (p : ℚ)⁻¹) ≤
        ∑ i ∈ Finset.Ici j, ((2 * i.val + 3 : ℕ) : ℚ)⁻¹ := by
      dsimp only [T]
      rw [Finset.sum_map]
      apply Finset.sum_le_sum
      intro i hi
      apply inv_anti₀ (by positivity)
      exact_mod_cast odd_prime_rank_basic q hq ho i
    have he : (∑ i ∈ Finset.Ici j, ((2 * i.val + 3 : ℕ) : ℚ)⁻¹) =
        ∑ i ∈ Finset.Ico m k, ((2 * i + 3 : ℕ) : ℚ)⁻¹ := by
      rw [← Fin.map_valEmbedding_Ici j, Finset.sum_map]
      rfl
    rw [he] at hle
    have htail : (∑ i ∈ Finset.Ico m k, ((2 * i + 3 : ℕ) : ℚ)⁻¹) ≤
        ∑ i ∈ Finset.Ico m (3 * m + 2), ((2 * i + 3 : ℕ) : ℚ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have hi' := Finset.mem_Ico.mp hi
        apply Finset.mem_Ico.mpr
        dsimp only [m] at *
        omega
      · intro i hi hnot
        positivity
    exact (hle.trans htail).trans_lt (odd_harmonic_tail m)
  have hcert : kanoldCertificate A.card T.card < ((2 ^ P.card : ℕ) : ℚ) := by
    rw [hcardA, hcardT]
    exact_mod_cast kanoldCertificate_lt k hk
  have hpos := sieveCount_pos_of_kanoldCertificate A T hA hT hdisj hAodd hsig.le
    a (2 ^ P.card) hcert
  rwa [hunion] at hpos

/-- Every interval of `2^|P|` integers has a survivor for an odd prime support. -/
theorem odd_prime_set_survivor (P : Finset ℕ) (hP : IsPrimeSet P) (hodd : 2 ∉ P)
    (a : ℤ) : ∃ i : ℕ, i < 2 ^ P.card ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ a + i := by
  apply exists_position_of_sieveCount_pos
  by_cases hk : P.card ≤ 7
  · exact odd_small_sieveCount_pos P hP hodd hk (a - 1)
  · exact odd_large_sieveCount_pos P hP hodd (by omega) (a - 1)

/-- CRT transports the odd-prime bound to arbitrary prescribed residues. -/
theorem odd_prime_residue_survivor (P : Finset ℕ) (hP : IsPrimeSet P) (hodd : 2 ∉ P)
    (r : ℕ → ℤ) :
    ∃ i : ℕ, i < 2 ^ P.card ∧ ∀ p ∈ P, ¬ Hits p (r p) i := by
  obtain ⟨s, hs, hcrt⟩ := exists_prime_crt_shift P hP r
  obtain ⟨i, hi, havoid⟩ := odd_prime_set_survivor P hP hodd s
  exact ⟨i, hi, fun p hp hh ↦ havoid p hp ((hcrt p hp i).mp hh)⟩

/-- A bound for arbitrary residues of the odd part lifts along one parity class.
This is doubling for the operation of adjoining the prime two, not an assumed
doubling recurrence for adjoining arbitrary primes. -/
theorem parity_lifting (P : Finset ℕ) (hP : IsPrimeSet P) (L : ℕ)
    (hbound : ∀ r : ℕ → ℤ, ∃ j : ℕ, j < L ∧ ∀ p ∈ P, ¬ Hits p (r p) j)
    (a : ℤ) :
    ∃ i : ℕ, i < 2 * L ∧ ∀ p ∈ insert 2 P, ¬ (p : ℤ) ∣ a + i := by
  classical
  let e : ℕ := if (2 : ℤ) ∣ a then 1 else 0
  let b : ℤ := a + e
  have he : e ≤ 1 := by dsimp [e]; split_ifs <;> omega
  have hb : ¬ (2 : ℤ) ∣ b := by
    dsimp only [b, e]
    split_ifs with ha
    · intro hd
      have hone : (2 : ℤ) ∣ 1 := by simpa using hd.sub ha
      norm_num at hone
    · simpa using ha
  let r : ℕ → ℤ := fun p ↦ -b * (((p + 1) / 2 : ℕ) : ℤ)
  obtain ⟨j, hj, havoid⟩ := hbound r
  refine ⟨e + 2 * j, by omega, ?_⟩
  intro p hp hd
  have hd' : (p : ℤ) ∣ b + 2 * (j : ℤ) := by
    simpa only [b, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using hd
  rcases Finset.mem_insert.mp hp with rfl | hp
  · have hmul : (2 : ℤ) ∣ 2 * (j : ℤ) := ⟨j, rfl⟩
    exact hb (by simpa using hd'.sub hmul)
  · by_cases hp2 : p = 2
    · subst p
      have hmul : (2 : ℤ) ∣ 2 * (j : ℤ) := ⟨j, rfl⟩
      exact hb (by simpa using hd'.sub hmul)
    · have hpodd := (hP p hp).eq_two_or_odd.resolve_left hp2
      have hhalfNat : 2 * ((p + 1) / 2) = p + 1 := by omega
      have hhalf : (2 : ℤ) * (((p + 1) / 2 : ℕ) : ℤ) = (p : ℤ) + 1 := by
        exact_mod_cast hhalfNat
      have hsum := hd'.add (show (p : ℤ) ∣ (p : ℤ) * b from ⟨b, rfl⟩)
      have heq : (b + 2 * (j : ℤ)) + (p : ℤ) * b = ((j : ℤ) - r p) * 2 := by
        calc
          (b + 2 * (j : ℤ)) + (p : ℤ) * b = 2 * (j : ℤ) + b * ((p : ℤ) + 1) := by ring
          _ = 2 * (j : ℤ) + b * (2 * (((p + 1) / 2 : ℕ) : ℤ)) := by rw [hhalf]
          _ = ((j : ℤ) - r p) * 2 := by dsimp only [r]; ring
      rw [heq] at hsum
      exact havoid p hp ((prime_dvd_mul_iff Nat.prime_two (hP p hp) hp2 _).mp hsum)

/-- The exponential interval bound for every finite prime support, including two. -/
theorem prime_set_survivor (P : Finset ℕ) (hP : IsPrimeSet P) (a : ℤ) :
    ∃ i : ℕ, i < 2 ^ P.card ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ a + i := by
  by_cases htwo : 2 ∈ P
  · let Q := P.erase 2
    have hQ : IsPrimeSet Q := fun p hp ↦ hP p (Finset.mem_of_mem_erase hp)
    have hQodd : 2 ∉ Q := Finset.notMem_erase 2 P
    obtain ⟨i, hi, havoid⟩ := parity_lifting Q hQ (2 ^ Q.card)
      (odd_prime_residue_survivor Q hQ hQodd) a
    have hcard : P.card = Q.card + 1 := (Finset.card_erase_add_one htwo).symm
    refine ⟨i, ?_, ?_⟩
    · rw [hcard, pow_succ]
      omega
    · simpa only [Q, Finset.insert_erase htwo] using havoid
  · exact odd_prime_set_survivor P hP htwo a

/-- Kanold's uniform bound, with the "at most k distinct prime factors" convention. -/
theorem kanold_bound (k : ℕ) : IsJacobsthalBound k (2 ^ k) := by
  intro n hn hk a
  obtain ⟨i, hi, havoid⟩ := prime_set_survivor n.primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) a
  refine ⟨i, hi.trans_le ?_, ?_⟩
  · gcongr
    norm_num
  · by_contra hcop
    obtain ⟨p, hp, hd⟩ := (not_coprime_iff_primeFactor n hn (a + i)).mp hcop
    exact havoid p hp hd

/-- A rigorous stronger partial result.  No quadratic bound is asserted. -/
theorem H_le_two_pow (k : ℕ) : H k ≤ 2 ^ k :=
  (H_le_iff k _).mpr (kanold_bound k)

/-- No choice of one residue at each of at most `k` primes covers `2^k` positions. -/
theorem no_cover_two_pow (k : ℕ) : ¬ HasCover k (2 ^ k) :=
  (bound_iff_no_cover k _).mp (kanold_bound k)

/-- Every finite prime residue cover has strictly fewer than `2^k` positions. -/
theorem cover_length_lt_two_pow {k m : ℕ} (hc : HasCover k m) : m < 2 ^ k :=
  lt_of_lt_of_le ((hasCover_iff_lt_H k m).mp hc) (H_le_two_pow k)

end CoveringInfrastructure
