import Mathlib

/-!
# Finite prime residue covers and uniform Jacobsthal bounds

This file is independent of `Submission.Spec` and of the research audit.  The only
import is `Mathlib`.  Intervals have positions `0, ..., m - 1`; residues may be
arbitrary integers.  The definitions of `IsJacobsthalBound` and `H` agree with the
ones in the problem, but are in a separate namespace.

The CRT results identify arbitrary choices of one residue per distinct prime
with translated divisibility classes, pointwise (not just in one direction).
The elementary factorial bound makes `H` a genuine minimum.  Prime normalization
preserves a cover's length and prime count, with ceiling `max(p_k, H(k-1))`.
Canonical residues then give an exact, decidable finite-search formulation.

`CoveringInfrastructureAudit.lean` checks boundary cases and prints every public
declaration's axiom dependencies.  No target-conjecture result is claimed.
-/

namespace CoveringInfrastructure

/-- A finite set of distinct primes; distinctness is supplied by `Finset`. -/
def IsPrimeSet (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

/-- Position `x` lies in the residue class `r` modulo `p`. -/
def Hits (p : ℕ) (r x : ℤ) : Prop := (p : ℤ) ∣ x - r

/-- One prescribed residue class at each prime covers `[0,m)`. -/
def Covers (P : Finset ℕ) (r : ℕ → ℤ) (m : ℕ) : Prop :=
  ∀ i : ℕ, i < m → ∃ p ∈ P, Hits p (r p) i

/-- An interval of length `m` is coverable with at most `k` distinct primes. -/
def HasCover (k m : ℕ) : Prop :=
  ∃ P : Finset ℕ, IsPrimeSet P ∧ P.card ≤ k ∧ ∃ r : ℕ → ℤ, Covers P r m

/-- Every integer in `[a,a+m)` fails to be coprime to `n`. -/
def BadInterval (n : ℕ) (a : ℤ) (m : ℕ) : Prop :=
  ∀ i : ℕ, i < m → ¬ (a + i).natAbs.Coprime n

/-- This definition is identical to the problem's definition. -/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/-- The uniform Jacobsthal function, with the problem's natural-infimum convention. -/
noncomputable def H (k : ℕ) : ℕ := sInf {m : ℕ | IsJacobsthalBound k m}

/-- Finite CRT, including a bounded nonnegative shift, for arbitrary integer residues.
This statement only needs nonzero pairwise coprime moduli, not primality. -/
theorem exists_crt_shift (P : Finset ℕ) (r : ℕ → ℤ)
    (hpos : ∀ p ∈ P, p ≠ 0)
    (hcop : Set.Pairwise (↑P : Set ℕ) Nat.Coprime) :
    ∃ a : ℕ, a < ∏ p ∈ P, p ∧ ∀ p ∈ P, (p : ℤ) ∣ (a : ℤ) + r p := by
  let s : ℕ → ℕ := fun p ↦ ((-r p) % (p : ℤ)).toNat
  let a := Nat.chineseRemainderOfFinset s id P hpos hcop
  refine ⟨a.val, Nat.chineseRemainderOfFinset_lt_prod s id hpos hcop, ?_⟩
  intro p hp
  have hs : (s p : ℤ) = (-r p) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hpos p hp))
  have he : Int.ModEq (p : ℤ) (a.val : ℤ) (-r p) :=
    (Int.natCast_modEq_iff.mpr (a.prop p hp)).trans (by
      rw [hs]
      exact Int.mod_modEq _ _)
  simpa only [sub_neg_eq_add] using he.symm.dvd

/-- A CRT shift identifies each individual residue class, at every integer position. -/
theorem exists_prime_crt_shift (P : Finset ℕ) (hP : IsPrimeSet P) (r : ℕ → ℤ) :
    ∃ a : ℕ, a < ∏ p ∈ P, p ∧
      ∀ p ∈ P, ∀ x : ℤ, Hits p (r p) x ↔ (p : ℤ) ∣ (a : ℤ) + x := by
  obtain ⟨a, ha, har⟩ := exists_crt_shift P r
    (fun p hp ↦ (hP p hp).ne_zero)
    (fun p hp q hq hpq ↦ (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  refine ⟨a, ha, ?_⟩
  intro p hp x
  constructor
  · intro hx
    have hd := (har p hp).add hx
    have he : (a : ℤ) + r p + (x - r p) = (a : ℤ) + x := by ring
    rwa [he] at hd
  · intro hx
    have hd := hx.sub (har p hp)
    have he : ((a : ℤ) + x) - ((a : ℤ) + r p) = x - r p := by ring
    rwa [he] at hd

/-- Failure of coprimality is exactly divisibility by a distinct prime factor,
also for negative integers. -/
theorem not_coprime_iff_primeFactor (n : ℕ) (hn : 0 < n) (z : ℤ) :
    ¬ z.natAbs.Coprime n ↔ ∃ p ∈ n.primeFactors, (p : ℤ) ∣ z := by
  constructor
  · intro hc
    obtain ⟨p, hp, hpz, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, ne_of_gt hn⟩, Int.natCast_dvd.mpr hpz⟩
  · rintro ⟨p, hpn, hpz⟩
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactors hpn, Int.natCast_dvd.mp hpz,
        Nat.dvd_of_mem_primeFactors hpn⟩

/-- The squarefree product has exactly the prescribed prime support. -/
theorem prime_product_factors (P : Finset ℕ) (hP : IsPrimeSet P) :
    (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP

/-- The squarefree product is positive, including for the empty prime set. -/
theorem prime_product_pos (P : Finset ℕ) (hP : IsPrimeSet P) :
    0 < ∏ p ∈ P, p := Finset.prod_pos (fun p hp ↦ (hP p hp).pos)

/-- Exact, pointwise CRT correspondence for *any* residue assignment.  The same
shift works at every integer position, and lies in a full period of the product. -/
theorem crt_pointwise (P : Finset ℕ) (hP : IsPrimeSet P) (r : ℕ → ℤ) :
    ∃ a : ℕ, a < ∏ p ∈ P, p ∧ ∀ x : ℤ,
      (∃ p ∈ P, Hits p (r p) x) ↔ ¬ ((a : ℤ) + x).natAbs.Coprime (∏ p ∈ P, p) := by
  obtain ⟨a, ha, har⟩ := exists_prime_crt_shift P hP r
  refine ⟨a, ha, fun x ↦ ?_⟩
  rw [not_coprime_iff_primeFactor _ (prime_product_pos P hP), prime_product_factors P hP]
  exact exists_congr fun p ↦ and_congr_right fun hp ↦ har p hp x

/-- For fixed arbitrary residues the CRT shift preserves coverage at all lengths. -/
theorem crt_cover_equivalence (P : Finset ℕ) (hP : IsPrimeSet P) (r : ℕ → ℤ) :
    ∃ a : ℕ, a < ∏ p ∈ P, p ∧ ∀ m : ℕ,
      Covers P r m ↔ BadInterval (∏ p ∈ P, p) a m := by
  obtain ⟨a, ha, har⟩ := crt_pointwise P hP r
  exact ⟨a, ha, fun m ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦ har i⟩

/-- Conversely a bad coprimality interval has residues `-a` on its prime factors. -/
theorem badInterval_iff_cover_primeFactors (n : ℕ) (hn : 0 < n) (a : ℤ) (m : ℕ) :
    BadInterval n a m ↔ Covers n.primeFactors (fun _ ↦ -a) m := by
  unfold BadInterval Covers
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [not_coprime_iff_primeFactor n hn]
  simp only [Hits, sub_neg_eq_add, add_comm]

/-- Exact CRT equivalence at a fixed prime support. -/
theorem exists_cover_iff_badInterval (P : Finset ℕ) (hP : IsPrimeSet P) (m : ℕ) :
    (∃ r : ℕ → ℤ, Covers P r m) ↔ ∃ a : ℤ, BadInterval (∏ p ∈ P, p) a m := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨a, _, ha⟩ := crt_cover_equivalence P hP r
    exact ⟨a, (ha m).mp hr⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun _ ↦ -a, ?_⟩
    have hc := (badInterval_iff_cover_primeFactors _ (prime_product_pos P hP) a m).mp ha
    rwa [prime_product_factors P hP] at hc

/-- Arbitrary finite residue covers and failures of the uniform bound coincide. -/
theorem hasCover_iff_not_bound (k m : ℕ) : HasCover k m ↔ ¬ IsJacobsthalBound k m := by
  classical
  constructor
  · rintro ⟨P, hP, hk, r, hr⟩ hb
    obtain ⟨a, ha⟩ := (exists_cover_iff_badInterval P hP m).mp ⟨r, hr⟩
    obtain ⟨i, hi, hcop⟩ := hb (∏ p ∈ P, p) (prime_product_pos P hP)
      (by rwa [prime_product_factors P hP]) a
    exact ha i hi hcop
  · intro hb
    simp only [IsJacobsthalBound, not_forall, not_exists, not_and] at hb
    obtain ⟨n, hn, hk, a, ha⟩ := hb
    exact ⟨n.primeFactors, (fun p hp ↦ Nat.prime_of_mem_primeFactors hp), hk,
      fun _ ↦ -a, (badInterval_iff_cover_primeFactors n hn a m).mp ha⟩

/-! ## An elementary finite bound

The following elementary factorial argument is rechecked here, independently of
`JacobsthalAudit.lean`: among `k+1` points congruent to 1 modulo `k!`, each prime
factor that could obstruct coprimality is greater than `k` and obstructs at most
one point.  No exponential or quadratic bound is claimed.
-/

theorem bound_pos {k m : ℕ} (hb : IsJacobsthalBound k m) : 0 < m := by
  obtain ⟨i, hi, _⟩ := hb 1 (by omega) (by simp) 0
  omega

theorem bound_mono {k m M : ℕ} (hb : IsJacobsthalBound k m) (hm : m ≤ M) :
    IsJacobsthalBound k M := by
  intro n hn hk a
  obtain ⟨i, hi, hcop⟩ := hb n hn hk a
  exact ⟨i, lt_of_lt_of_le hi hm, hcop⟩

theorem bound_antitone_k {k K m : ℕ} (hK : k ≤ K) (hb : IsJacobsthalBound K m) :
    IsJacobsthalBound k m := by
  intro n hn hk a
  exact hb n hn (hk.trans hK) a

theorem bound_zero_iff (m : ℕ) : IsJacobsthalBound 0 m ↔ 0 < m := by
  constructor
  · exact bound_pos
  · intro hm n hn hk a
    have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hn1 : n = 1 := (Nat.primeFactors_eq_empty.mp he).resolve_left (ne_of_gt hn)
    subst n
    exact ⟨0, hm, by simp⟩

/-- A deliberately weak elementary bound, sufficient to make the natural infimum genuine. -/
theorem factorial_bound (k : ℕ) : IsJacobsthalBound k (k + 1).factorial := by
  classical
  intro n hn hk a
  let Q : ℕ := k.factorial
  have hQ : 0 < Q := Nat.factorial_pos k
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  let r : ℕ := ((1 - a) % (Q : ℤ)).toNat
  have hr_cast : (r : ℤ) = (1 - a) % (Q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hQz))
  have hr : r < Q := by
    have hrz : (r : ℤ) < Q := by
      rw [hr_cast]
      exact Int.emod_lt_of_pos _ hQz
    exact_mod_cast hrz
  let f : Fin (k + 1) → ℤ := fun j ↦ a + r + (j.val : ℤ) * Q
  have hfQ : ∀ j, (Q : ℤ) ∣ f j - 1 := by
    intro j
    refine ⟨(j.val : ℤ) - (1 - a) / (Q : ℤ), ?_⟩
    dsimp only [f]
    rw [hr_cast]
    have he := Int.emod_add_ediv_mul (1 - a) (Q : ℤ)
    nlinarith
  have hex : ∃ j, (f j).natAbs.Coprime n := by
    by_contra hnone
    have hbad : ∀ j, ¬ (f j).natAbs.Coprime n := by simpa using hnone
    choose p hpPrime hpDiv hpN using
      fun j ↦ Nat.Prime.not_coprime_iff_dvd.mp (hbad j)
    have hpMem : ∀ j, p j ∈ n.primeFactors := fun j ↦
      Nat.mem_primeFactors.mpr ⟨hpPrime j, hpN j, ne_of_gt hn⟩
    have hpInt : ∀ j, (p j : ℤ) ∣ f j := fun j ↦ Int.natCast_dvd.mpr (hpDiv j)
    have hpQ : ∀ j, ¬ p j ∣ Q := by
      intro j hdiv
      have hd : (p j : ℤ) ∣ f j - 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hdiv) (hfQ j)
      have h1 : (p j : ℤ) ∣ 1 := by
        simpa using (hpInt j).sub hd
      have hp1 : p j ∣ 1 := by exact_mod_cast h1
      exact (hpPrime j).ne_one (Nat.dvd_one.mp hp1)
    have hlarge : ∀ j, k < p j := by
      intro j
      exact lt_of_not_ge (fun hle ↦ hpQ j ((hpPrime j).dvd_factorial.mpr hle))
    have hinj : Function.Injective p := by
      intro i j heq
      have hd : (p i : ℤ) ∣ f i - f j :=
        (hpInt i).sub (by simpa only [heq] using hpInt j)
      have hdiff : f i - f j = ((i.val : ℤ) - j.val) * Q := by
        dsimp only [f]
        ring
      rw [hdiff] at hd
      have hdNat := Int.natCast_dvd.mp hd
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hdNat
      have hdp : p i ∣ ((i.val : ℤ) - j.val).natAbs :=
        ((hpPrime i).dvd_mul.mp hdNat).resolve_right (hpQ i)
      have hsmall : ((i.val : ℤ) - j.val).natAbs < p i := by
        have hi := i.isLt
        have hj := j.isLt
        have hp := hlarge i
        omega
      have hz : ((i.val : ℤ) - j.val).natAbs = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdp hsmall
      apply Fin.ext
      exact Int.natCast_inj.mp (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
    have hc : (Finset.univ : Finset (Fin (k + 1))).card ≤ n.primeFactors.card :=
      Finset.card_le_card_of_injOn p (fun j _ ↦ hpMem j) hinj.injOn
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨r + j.val * Q, ?_, ?_⟩
  · rw [Nat.factorial_succ]
    change r + j.val * Q < (k + 1) * Q
    calc
      r + j.val * Q < Q + j.val * Q := Nat.add_lt_add_right hr _
      _ ≤ Q + k * Q := Nat.add_le_add_left (Nat.mul_le_mul_right Q (by omega : j.val ≤ k)) _
      _ = (k + 1) * Q := by ring
  · simpa only [f, Nat.cast_add, Nat.cast_mul, add_assoc] using hj

theorem admissible_nonempty (k : ℕ) : {m : ℕ | IsJacobsthalBound k m}.Nonempty :=
  ⟨(k + 1).factorial, factorial_bound k⟩

theorem H_spec (k : ℕ) : IsJacobsthalBound k (H k) :=
  Nat.sInf_mem (admissible_nonempty k)

theorem H_le_iff (k m : ℕ) : H k ≤ m ↔ IsJacobsthalBound k m := by
  constructor
  · exact bound_mono (H_spec k)
  · intro hb
    exact Nat.sInf_le (show m ∈ {m : ℕ | IsJacobsthalBound k m} from hb)

theorem H_pos (k : ℕ) : 0 < H k := bound_pos (H_spec k)

theorem H_le_factorial (k : ℕ) : H k ≤ (k + 1).factorial :=
  (H_le_iff k _).mpr (factorial_bound k)

theorem H_mono : Monotone H := by
  intro k K hK
  exact (H_le_iff k _).mpr (bound_antitone_k hK (H_spec K))

theorem H_zero : H 0 = 1 := by
  have hp := H_pos 0
  have hl := H_le_factorial 0
  norm_num at hl
  omega

/-- The covering formulation of a valid bound. -/
theorem bound_iff_no_cover (k m : ℕ) :
    IsJacobsthalBound k m ↔ ¬ HasCover k m := by
  rw [hasCover_iff_not_bound, not_not]

/-- The natural infimum is genuine: a cover exists precisely below it. -/
theorem hasCover_iff_lt_H (k m : ℕ) : HasCover k m ↔ m < H k := by
  rw [hasCover_iff_not_bound, ← H_le_iff, not_le]

/-- Uniform elementary finite bound for arbitrary prime residue covers. -/
theorem cover_length_lt_factorial {k m : ℕ} (hc : HasCover k m) :
    m < (k + 1).factorial :=
  lt_of_lt_of_le ((hasCover_iff_lt_H k m).mp hc) (H_le_factorial k)

/-! ## Removing large primes from a cover -/

/-- Two hits at a modulus larger than a valid `(k-1)`-prime bound would leave
an intervening interval of that bound's length covered by the other primes. -/
theorem large_prime_no_two_hits {P : Finset ℕ} {r : ℕ → ℤ} {k m B p i j : ℕ}
    (hP : IsPrimeSet P) (hk : P.card ≤ k) (hc : Covers P r m)
    (hB : IsJacobsthalBound (k - 1) B) (hp : p ∈ P) (hlarge : B < p)
    (hij : i < j) (hjm : j < m) (hi : Hits p (r p) i) (hj : Hits p (r p) j) : False := by
  have hdiv : (p : ℤ) ∣ (j : ℤ) - i := by
    have hd := hj.sub hi
    have he : ((j : ℤ) - r p) - ((i : ℤ) - r p) = (j : ℤ) - i := by ring
    rwa [he] at hd
  have hgap : (p : ℤ) ≤ (j : ℤ) - i :=
    Int.le_of_dvd (by omega) hdiv
  have hcard : (P.erase p).card ≤ k - 1 := by
    have := Finset.card_erase_add_one hp
    omega
  have hc' : Covers (P.erase p) (fun q ↦ r q - ((i : ℤ) + 1)) B := by
    intro t ht
    have htm : i + 1 + t < m := by omega
    obtain ⟨q, hq, hqt⟩ := hc (i + 1 + t) htm
    have hqp : q ≠ p := by
      intro heq
      subst q
      have hd : (p : ℤ) ∣ (t : ℤ) + 1 := by
        have hd := hqt.sub hi
        have he : (((i + 1 + t : ℕ) : ℤ) - r p) - ((i : ℤ) - r p) = (t : ℤ) + 1 := by
          push_cast
          ring
        rwa [he] at hd
      have hle := Int.le_of_dvd (by omega : (0 : ℤ) < (t : ℤ) + 1) hd
      omega
    refine ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, ?_⟩
    change (q : ℤ) ∣ (t : ℤ) - (r q - ((i : ℤ) + 1))
    have he : (t : ℤ) - (r q - ((i : ℤ) + 1)) = ((i + 1 + t : ℕ) : ℤ) - r q := by
      push_cast
      ring
    rw [he]
    exact hqt
  exact (hasCover_iff_not_bound (k - 1) B).mp
    ⟨P.erase p, (fun q hq ↦ hP q (Finset.mem_of_mem_erase hq)), hcard, _, hc'⟩ hB

/-- A prime above a valid previous bound hits at most one position of a cover. -/
theorem large_prime_unique_hit {P : Finset ℕ} {r : ℕ → ℤ} {k m B p : ℕ}
    (hP : IsPrimeSet P) (hk : P.card ≤ k) (hc : Covers P r m)
    (hB : IsJacobsthalBound (k - 1) B) (hp : p ∈ P) (hlarge : B < p) :
    ∀ i < m, Hits p (r p) i → ∀ j < m, Hits p (r p) j → i = j := by
  intro i hi hiHit j hj hjHit
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (large_prime_no_two_hits hP hk hc hB hp hlarge hij hj hiHit hjHit).elim
  · exact hij
  · exact (large_prime_no_two_hits hP hk hc hB hp hlarge hij hi hjHit hiHit).elim

/-- Pure covering surgery: a class hitting at most one position can be replaced
by a class at any unused modulus, without changing the interval length. -/
theorem replace_single_hit {P : Finset ℕ} {r : ℕ → ℤ} {m p q : ℕ}
    (hc : Covers P r m) (hq : q ∉ P.erase p)
    (hunique : ∀ i < m, Hits p (r p) i → ∀ j < m, Hits p (r p) j → i = j) :
    ∃ s : ℕ → ℤ, Covers (insert q (P.erase p)) s m := by
  classical
  by_cases hex : ∃ i : ℕ, i < m ∧ Hits p (r p) i
  · obtain ⟨i, hi, hiHit⟩ := hex
    refine ⟨Function.update r q (i : ℤ), ?_⟩
    intro j hj
    obtain ⟨t, ht, htHit⟩ := hc j hj
    by_cases htp : t = p
    · subst t
      have hji : j = i := hunique j hj htHit i hi hiHit
      refine ⟨q, Finset.mem_insert_self _ _, ?_⟩
      simp [Hits, hji]
    · have ht' : t ∈ P.erase p := Finset.mem_erase.mpr ⟨htp, ht⟩
      have htq : t ≠ q := by rintro rfl; exact hq ht'
      refine ⟨t, Finset.mem_insert_of_mem ht', ?_⟩
      simpa [Function.update_of_ne htq] using htHit
  · refine ⟨r, ?_⟩
    intro j hj
    obtain ⟨t, ht, htHit⟩ := hc j hj
    have htp : t ≠ p := by
      rintro rfl
      exact hex ⟨j, hj, htHit⟩
    exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨htp, ht⟩), htHit⟩

/-- Prime normalization with an abstract previous bound and a finite reserve.

The reserve supplies at least `k` distinct primes, all at most `b`.  Every cover
by at most `k` primes can be replaced by one with the *same number* of primes,
all at most `max b B`.  Neither extremality nor irredundancy is assumed.
-/
theorem normalize_cover_with_reserve {k m B b : ℕ} (R : Finset ℕ)
    (hR : IsPrimeSet R) (hRcard : k ≤ R.card) (hRsmall : ∀ q ∈ R, q ≤ b)
    (hB : IsJacobsthalBound (k - 1) B)
    {P : Finset ℕ} {r : ℕ → ℤ} (hP : IsPrimeSet P) (hk : P.card ≤ k)
    (hc : Covers P r m) :
    ∃ Q : Finset ℕ, IsPrimeSet Q ∧ Q.card = P.card ∧
      (∀ q ∈ Q, q ≤ max b B) ∧ ∃ s : ℕ → ℤ, Covers Q s m := by
  classical
  let D := max b B
  have main : ∀ t : ℕ, ∀ P : Finset ℕ, ∀ r : ℕ → ℤ,
      (P.filter fun p ↦ D < p).card = t → IsPrimeSet P → P.card ≤ k → Covers P r m →
      ∃ Q : Finset ℕ, IsPrimeSet Q ∧ Q.card = P.card ∧
        (∀ q ∈ Q, q ≤ D) ∧ ∃ s : ℕ → ℤ, Covers Q s m := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro P r ht hP hk hc
      by_cases hsmall : ∀ p ∈ P, p ≤ D
      · exact ⟨P, hP, rfl, hsmall, r, hc⟩
      · push Not at hsmall
        obtain ⟨p, hp, hlarge⟩ := hsmall
        have hlt : (P.erase p).card < R.card :=
          (Finset.card_erase_lt_of_mem hp).trans_le (hk.trans hRcard)
        obtain ⟨q, hq, hqnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hqsmall : q ≤ D := (hRsmall q hq).trans (le_max_left b B)
        let P' := insert q (P.erase p)
        have hcard : P'.card = P.card := by
          dsimp [P']
          rw [Finset.card_insert_of_notMem hqnot, Finset.card_erase_add_one hp]
        have hP' : IsPrimeSet P' := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hR _ hq
          · exact hP u (Finset.mem_of_mem_erase hu)
        obtain ⟨s, hs⟩ := replace_single_hit hc hqnot
          (large_prime_unique_hit hP hk hc hB hp ((le_max_right b B).trans_lt hlarge))
        have hdefect : (P'.filter fun u ↦ D < u).card < t := by
          dsimp [P']
          rw [Finset.filter_insert, if_neg (not_lt.mpr hqsmall), Finset.filter_erase, ← ht]
          exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hp, hlarge⟩)
        obtain ⟨Q, hQ, hQcard, hQsmall, s', hc'⟩ :=
          ih _ hdefect P' s rfl hP' (hcard.trans_le hk) hs
        exact ⟨Q, hQ, hQcard.trans hcard, hQsmall, s', hc'⟩
  exact main _ P r rfl hP hk hc

/-- The first `k` primes, using Mathlib's zero-based enumeration. -/
noncomputable def firstPrimes (k : ℕ) : Finset ℕ := (Finset.range k).image (Nat.nth Nat.Prime)

theorem firstPrimes_prime (k : ℕ) : IsPrimeSet (firstPrimes k) := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact Nat.prime_nth_prime j

theorem firstPrimes_card (k : ℕ) : (firstPrimes k).card = k := by
  rw [firstPrimes, Finset.card_image_of_injective _
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective, Finset.card_range]

/-- For `k > 0`, `Nat.nth Nat.Prime (k-1)` is the usual `k`th prime.
For `k = 0` the set on the left is empty. -/
theorem firstPrimes_le (k : ℕ) :
    ∀ p ∈ firstPrimes k, p ≤ Nat.nth Nat.Prime (k - 1) := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have := Finset.mem_range.mp hj
  omega

/-- The classical finite prime ceiling `max(p_k, H(k-1))`. -/
noncomputable def primeCeiling (k : ℕ) : ℕ :=
  max (Nat.nth Nat.Prime (k - 1)) (H (k - 1))

/-- Unconditional prime normalization at `max(p_k, H(k-1))`, preserving both
interval length and the exact number of primes. -/
theorem normalize_cover {P : Finset ℕ} {r : ℕ → ℤ} {k m : ℕ}
    (hP : IsPrimeSet P) (hk : P.card ≤ k) (hc : Covers P r m) :
    ∃ Q : Finset ℕ, IsPrimeSet Q ∧ Q.card = P.card ∧
      (∀ q ∈ Q, q ≤ primeCeiling k) ∧ ∃ s : ℕ → ℤ, Covers Q s m :=
  normalize_cover_with_reserve (firstPrimes k) (firstPrimes_prime k)
    (by rw [firstPrimes_card]) (firstPrimes_le k) (H_spec (k - 1)) hP hk hc

/-- Cover existence is unchanged by imposing the finite prime ceiling. -/
theorem hasCover_iff_bounded_primes (k m : ℕ) :
    HasCover k m ↔ ∃ P : Finset ℕ, IsPrimeSet P ∧ P.card ≤ k ∧
      (∀ p ∈ P, p ≤ primeCeiling k) ∧ ∃ r : ℕ → ℤ, Covers P r m := by
  constructor
  · rintro ⟨P, hP, hk, r, hc⟩
    obtain ⟨Q, hQ, hcard, hsmall, s, hs⟩ := normalize_cover hP hk hc
    exact ⟨Q, hQ, hcard.trans_le hk, hsmall, s, hs⟩
  · rintro ⟨P, hP, hk, _, r, hc⟩
    exact ⟨P, hP, hk, r, hc⟩

/-! ## Canonical residues and a genuinely finite search space -/

/-- Reducing a residue modulo its modulus does not change any of its hits. -/
theorem hits_mod_residue (p : ℕ) (r x : ℤ) :
    Hits p (r % (p : ℤ)) x ↔ Hits p r x := by
  simp only [Hits, ← Int.modEq_iff_dvd, Int.ModEq, Int.emod_emod]

/-- Integer residues have representatives in `[0,p)`, preserving all hits. -/
theorem canonical_residues (P : Finset ℕ) (hP : IsPrimeSet P) (r : ℕ → ℤ) :
    ∃ s : ℕ → ℕ, (∀ p ∈ P, s p < p) ∧
      ∀ p ∈ P, ∀ x : ℤ, Hits p (s p) x ↔ Hits p (r p) x := by
  let s : ℕ → ℕ := fun p ↦ (r p % (p : ℤ)).toNat
  have hcast : ∀ p ∈ P, (s p : ℤ) = r p % (p : ℤ) := fun p hp ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hP p hp).ne_zero))
  refine ⟨s, ?_, ?_⟩
  · intro p hp
    have hz : (s p : ℤ) < p := by
      rw [hcast p hp]
      exact Int.emod_lt_of_pos _ (by exact_mod_cast (hP p hp).pos)
    exact_mod_cast hz
  · intro p hp x
    rw [hcast p hp]
    exact hits_mod_residue p (r p) x

/-- A finite search space: a subset of the primes at most `D`, one element of
`Fin p` for each selected prime, and finitely many interval positions. -/
def FiniteCover (k m D : ℕ) : Prop :=
  ∃ P : (Nat.primesLE D).powerset, P.val.card ≤ k ∧
    ∃ r : (p : P.val) → Fin p.val,
      ∀ i : Fin m, ∃ p : P.val, Hits p.val ((r p).val : ℤ) (i.val : ℤ)

/-- All quantifiers in `FiniteCover` are over explicit finite types. -/
instance finiteCoverDecidable (k m D : ℕ) : Decidable (FiniteCover k m D) := by
  unfold FiniteCover Hits
  infer_instance

/-- The finite search datatype is exactly the bounded-prime residue formulation. -/
theorem finiteCover_iff (k m D : ℕ) :
    FiniteCover k m D ↔ ∃ P : Finset ℕ, IsPrimeSet P ∧ P.card ≤ k ∧
      (∀ p ∈ P, p ≤ D) ∧ ∃ r : ℕ → ℤ, Covers P r m := by
  classical
  constructor
  · rintro ⟨P, hk, r, hr⟩
    have hsub : P.val ⊆ Nat.primesLE D := Finset.mem_powerset.mp P.property
    let s : ℕ → ℤ := fun p ↦ if hp : p ∈ P.val then ((r ⟨p, hp⟩).val : ℤ) else 0
    refine ⟨P.val, (fun p hp ↦ Nat.prime_of_mem_primesLE (hsub hp)), hk,
      (fun p hp ↦ Nat.le_of_mem_primesLE (hsub hp)), s, ?_⟩
    intro i hi
    obtain ⟨p, hp⟩ := hr ⟨i, hi⟩
    refine ⟨p.val, p.property, ?_⟩
    simpa only [s, dif_pos p.property] using hp
  · rintro ⟨P, hP, hk, hsmall, r, hc⟩
    obtain ⟨s, hs, he⟩ := canonical_residues P hP r
    let P' : (Nat.primesLE D).powerset :=
      ⟨P, Finset.mem_powerset.mpr (fun p hp ↦ Nat.mem_primesLE.mpr ⟨hsmall p hp, hP p hp⟩)⟩
    refine ⟨P', hk, (fun p ↦ ⟨s p.val, hs p.val p.property⟩), ?_⟩
    intro i
    obtain ⟨p, hp, hhit⟩ := hc i.val i.isLt
    exact ⟨⟨p, hp⟩, (he p hp i.val).mpr hhit⟩

/-- Any certified previous bound makes arbitrary covers equivalent to a finite
search.  This isolates the only bound-dependent input to the normalization. -/
theorem hasCover_iff_finiteCover_of_previous_bound {k m B : ℕ}
    (hB : IsJacobsthalBound (k - 1) B) :
    HasCover k m ↔ FiniteCover k m (max (Nat.nth Nat.Prime (k - 1)) B) := by
  rw [finiteCover_iff]
  constructor
  · rintro ⟨P, hP, hk, r, hc⟩
    obtain ⟨Q, hQ, hcard, hsmall, s, hs⟩ :=
      normalize_cover_with_reserve (firstPrimes k) (firstPrimes_prime k)
        (by rw [firstPrimes_card]) (firstPrimes_le k) hB hP hk hc
    exact ⟨Q, hQ, hcard.trans_le hk, hsmall, s, hs⟩
  · rintro ⟨P, hP, hk, _, r, hc⟩
    exact ⟨P, hP, hk, r, hc⟩

/-- The sharp-in-this-reduction prime ceiling gives an exact finite search. -/
theorem hasCover_iff_finiteCover (k m : ℕ) :
    HasCover k m ↔ FiniteCover k m (primeCeiling k) :=
  hasCover_iff_finiteCover_of_previous_bound (H_spec (k - 1))

/-- The elementary previous bound, with the zero case included explicitly. -/
theorem previous_factorial_bound (k : ℕ) : IsJacobsthalBound (k - 1) k.factorial := by
  cases k with
  | zero => simpa using factorial_bound 0
  | succ k => simpa using factorial_bound k

/-- An explicit finite-search ceiling independent of the unknown values of `H`. -/
theorem hasCover_iff_finiteCover_factorial (k m : ℕ) :
    HasCover k m ↔ FiniteCover k m (max (Nat.nth Nat.Prime (k - 1)) k.factorial) :=
  hasCover_iff_finiteCover_of_previous_bound (previous_factorial_bound k)

/-- A uniform bound can be certified by ruling out a completely finite search.
This is an exact reduction, not an assertion of a quadratic or exponential bound. -/
theorem bound_iff_finite_search (k m : ℕ) :
    IsJacobsthalBound k m ↔
      ¬ FiniteCover k m (max (Nat.nth Nat.Prime (k - 1)) k.factorial) := by
  rw [bound_iff_no_cover, hasCover_iff_finiteCover_factorial]

end CoveringInfrastructure
