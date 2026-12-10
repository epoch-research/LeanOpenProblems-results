import Submission.Covering

/-!
# Elementary counting bounds for the uniform Jacobsthal function

This file is independent of `Submission.Spec`.  All interval endpoints are integers;
`(a,b]` is used internally, including when `a` is negative.  The deletion identity
retains the exact quotient-interval phases.  No asymptotic quadratic bound is claimed.
-/

namespace CoveringInfrastructure

/-- Integers in `(a,b]` avoiding all primes in `P`. -/
noncomputable def sifted (P : Finset ℕ) (a b : ℤ) : Finset ℤ :=
  (Finset.Ioc a b).filter (fun x ↦ ∀ p ∈ P, ¬ (p : ℤ) ∣ x)

/-- The exact number of surviving integers in `(a,b]`. -/
noncomputable def sieveCount (P : Finset ℕ) (a b : ℤ) : ℕ := (sifted P a b).card

/-- The density of the residue classes avoiding `P`. -/
def sieveDensity (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 - (p : ℚ)⁻¹)

/-- Exact integer-interval residue count, with no restriction on the sign of the endpoints. -/
theorem residue_count (a b r : ℤ) (p : ℕ) (hp : 0 < p) (hab : a ≤ b) :
    (((Finset.Ioc a b).filter (fun x ↦ (p : ℤ) ∣ x - r)).card : ℤ) =
      (b - r) / (p : ℤ) - (a - r) / (p : ℤ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have he : (fun x : ℤ ↦ (p : ℤ) ∣ x - r) = (fun x ↦ x ≡ r [ZMOD (p : ℤ)]) := by
    funext x
    apply propext
    exact (Int.modEq_comm.trans Int.modEq_iff_dvd).symm
  simp only [he]
  rw [Int.Ioc_filter_modEq_card _ _ hpz]
  simp only [Int.cast_natCast, ← Int.cast_sub, Rat.floor_intCast_div_natCast]
  exact max_eq_left (sub_nonneg.mpr (Int.ediv_le_ediv hpz (by omega)))

/-- The difference of two quotient endpoints has discrepancy strictly less than one. -/
theorem quotient_length_error (a b : ℤ) (p : ℕ) :
    |((b / (p : ℤ) - a / (p : ℤ) : ℤ) : ℚ) - ((b - a : ℤ) : ℚ) / p| < 1 := by
  have ha := Int.floor_le ((a : ℚ) / p)
  have ha' := Int.lt_floor_add_one ((a : ℚ) / p)
  have hb := Int.floor_le ((b : ℚ) / p)
  have hb' := Int.lt_floor_add_one ((b : ℚ) / p)
  simp only [Rat.floor_intCast_div_natCast] at ha ha' hb hb'
  rw [abs_lt]
  push_cast
  rw [sub_div]
  constructor <;> linarith

/-- Distinct prime factors are unaffected by multiplication by another prime. -/
theorem prime_dvd_mul_iff {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hqp : q ≠ p) (x : ℤ) : (q : ℤ) ∣ x * p ↔ (q : ℤ) ∣ x := by
  simp only [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, hq.dvd_mul]
  have hnot : ¬ q ∣ p := fun h ↦ hqp ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one)
  simp [hnot]

/-- Exact change of variables on a prime's multiples, after imposing the head sieve. -/
theorem sifted_dvd_eq (P : Finset ℕ) (hP : IsPrimeSet P) {p : ℕ}
    (hp : Nat.Prime p) (hpP : p ∉ P) (a b : ℤ) :
    (sifted P a b).filter (fun x ↦ (p : ℤ) ∣ x) =
      (sifted P (a / p) (b / p)).map
        ⟨(fun x ↦ x * (p : ℤ)), mul_left_injective₀ (by exact_mod_cast hp.ne_zero)⟩ := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  unfold sifted
  rw [Finset.filter_comm, Int.Ioc_filter_dvd_eq _ _ hpz, Finset.filter_map]
  simp only [Int.cast_natCast, Rat.floor_intCast_div_natCast]
  congr 1
  apply Finset.filter_congr
  intro x hx
  simp only [Function.comp_apply, Function.Embedding.coeFn_mk]
  exact forall_congr' fun q ↦ forall_congr' fun hq ↦
    not_congr (prime_dvd_mul_iff hp (hP q hq) (by intro he; subst q; exact hpP hq) x)

/-- Exact two-branch deletion identity.  Quotient phases are not estimated or discarded. -/
theorem sieveCount_insert (P : Finset ℕ) (hP : IsPrimeSet P) {p : ℕ}
    (hp : Nat.Prime p) (hpP : p ∉ P) (a b : ℤ) :
    sieveCount (insert p P) a b + sieveCount P (a / p) (b / p) = sieveCount P a b := by
  have he : sifted (insert p P) a b =
      (sifted P a b).filter (fun x ↦ ¬ (p : ℤ) ∣ x) := by
    ext x
    simp only [sifted, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
    tauto
  unfold sieveCount
  have hecard := congrArg Finset.card (sifted_dvd_eq P hP hp hpP a b)
  rw [Finset.card_map] at hecard
  rw [he, ← hecard]
  simpa only [not_not] using
    (Finset.card_filter_add_card_filter_not (s := sifted P a b) (fun x ↦ ¬ (p : ℤ) ∣ x))

/-- The sieve density lies between zero and one. -/
theorem sieveDensity_bounds (P : Finset ℕ) (hP : IsPrimeSet P) :
    0 < sieveDensity P ∧ sieveDensity P ≤ 1 := by
  constructor
  · apply Finset.prod_pos
    intro p hp
    have hp' : (1 : ℚ) < p := by exact_mod_cast (hP p hp).one_lt
    exact sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hp')
  · apply Finset.prod_le_one
    · intro p hp
      have hp' : (1 : ℚ) < p := by exact_mod_cast (hP p hp).one_lt
      exact (sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hp')).le
    · intro p hp
      exact sub_le_self _ (by positivity)

/-- Elementary finite inclusion--exclusion discrepancy, proved by the exact deletion identity. -/
theorem sieveCount_discrepancy (P : Finset ℕ) (hP : IsPrimeSet P) (a b : ℤ)
    (hab : a ≤ b) :
    |(sieveCount P a b : ℚ) - sieveDensity P * ((b - a : ℤ) : ℚ)| ≤
      (2 : ℚ) ^ P.card - 1 := by
  induction P using Finset.induction_on generalizing a b with
  | empty =>
      simp only [sieveCount, sifted, Finset.notMem_empty, IsEmpty.forall_iff,
        implies_true, Finset.filter_true, Int.card_Ioc, sieveDensity, Finset.prod_empty,
        Finset.card_empty, pow_zero, one_mul, sub_self]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hab)]
      simp
  | @insert p P hpP ih =>
      have hp : Nat.Prime p := hP p (Finset.mem_insert_self _ _)
      have hP' : IsPrimeSet P := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
      have hd := sieveCount_insert P hP' hp hpP a b
      have hdq : (sieveCount (insert p P) a b : ℚ) +
          sieveCount P (a / p) (b / p) = sieveCount P a b := by exact_mod_cast hd
      have h₁ := ih hP' a b hab
      have h₂ := ih hP' (a / p) (b / p) (Int.ediv_le_ediv hpz hab)
      have h₃ := (quotient_length_error a b p).le
      have hδ := sieveDensity_bounds P hP'
      have hm : |sieveDensity P *
          (((b / (p : ℤ) - a / (p : ℤ) : ℤ) : ℚ) - ((b - a : ℤ) : ℚ) / p)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hδ.1]
        exact (mul_le_mul_of_nonneg_left h₃ hδ.1.le).trans (by simpa using hδ.2)
      rw [abs_le] at h₁ h₂ hm ⊢
      have heδ : sieveDensity (insert p P) = (1 - (p : ℚ)⁻¹) * sieveDensity P := by
        simp [sieveDensity, hpP]
      rw [heδ, Finset.card_insert_of_notMem hpP, pow_succ]
      rw [div_eq_mul_inv] at hm
      constructor <;> nlinarith

/-- The exact head--tail union bound: the tail is counted only among head survivors. -/
theorem sieveCount_head_tail_exact (P T : Finset ℕ) (hP : IsPrimeSet P)
    (hT : IsPrimeSet T) (hdisj : Disjoint P T) (a b : ℤ) :
    sieveCount P a b ≤ sieveCount (P ∪ T) a b +
      ∑ p ∈ T, sieveCount P (a / p) (b / p) := by
  classical
  let A := sifted P a b
  let B := fun p : ℕ ↦ A.filter (fun x ↦ (p : ℤ) ∣ x)
  have hsub : A ⊆ sifted (P ∪ T) a b ∪ T.biUnion B := by
    intro x hx
    by_cases ht : ∃ p ∈ T, (p : ℤ) ∣ x
    · obtain ⟨p, hp, hpx⟩ := ht
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_filter.mpr ⟨hx, hpx⟩⟩)
    · apply Finset.mem_union_left
      have hxa := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxa.1, ?_⟩
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hxa.2 p hp
      · exact fun hd ↦ ht ⟨p, hp, hd⟩
  have hcard (p : ℕ) (hp : p ∈ T) : (B p).card = sieveCount P (a / p) (b / p) := by
    have hpP : p ∉ P := fun h ↦ Finset.disjoint_left.mp hdisj h hp
    dsimp only [B, A, sieveCount]
    rw [sifted_dvd_eq P hP (hT p hp) hpP, Finset.card_map]
  calc
    sieveCount P a b ≤ (sifted (P ∪ T) a b ∪ T.biUnion B).card :=
      Finset.card_le_card hsub
    _ ≤ sieveCount (P ∪ T) a b + (T.biUnion B).card := Finset.card_union_le _ _
    _ ≤ sieveCount (P ∪ T) a b + ∑ p ∈ T, (B p).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ = _ := by rw [Finset.sum_congr rfl hcard]

/-- Explicit, uniform head--tail count estimate, valid at arbitrary integer endpoints. -/
theorem sieveCount_head_tail (P T : Finset ℕ) (hP : IsPrimeSet P)
    (hT : IsPrimeSet T) (hdisj : Disjoint P T) (a b : ℤ) (hab : a ≤ b) :
    sieveDensity P * ((b - a : ℤ) : ℚ) * (1 - ∑ p ∈ T, (p : ℚ)⁻¹) -
        ((T.card : ℚ) + 1) * ((2 : ℚ) ^ P.card - 1) - sieveDensity P * T.card ≤
      (sieveCount (P ∪ T) a b : ℚ) := by
  have hδ := sieveDensity_bounds P hP
  have hhead := (abs_le.mp (sieveCount_discrepancy P hP a b hab)).1
  have hsum : (∑ p ∈ T, (sieveCount P (a / p) (b / p) : ℚ)) ≤
      ∑ p ∈ T, (sieveDensity P * ((b - a : ℤ) : ℚ) * (p : ℚ)⁻¹ +
        sieveDensity P + ((2 : ℚ) ^ P.card - 1)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hpz : (0 : ℤ) < p := by exact_mod_cast (hT p hp).pos
    have hupper := (abs_le.mp (sieveCount_discrepancy P hP (a / p) (b / p)
      (Int.ediv_le_ediv hpz hab))).2
    have hlen := (abs_le.mp (quotient_length_error a b p).le).2
    have hm := mul_le_mul_of_nonneg_left hlen hδ.1.le
    rw [div_eq_mul_inv] at hm
    nlinarith
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hexact : (sieveCount P a b : ℚ) ≤ (sieveCount (P ∪ T) a b : ℚ) +
      ∑ p ∈ T, (sieveCount P (a / p) (b / p) : ℚ) := by
    exact_mod_cast sieveCount_head_tail_exact P T hP hT hdisj a b
  nlinarith

/-- A telescoping lower bound for the density of any set of distinct integers above `l`.
Primality is not needed for this numerical estimate. -/
theorem sieveDensity_lower (P : Finset ℕ) (l : ℕ) (hl : 0 < l)
    (hsmall : ∀ p ∈ P, l + 1 ≤ p) :
    (l : ℚ) / (P.card + l) ≤ sieveDensity P := by
  induction P using Finset.induction_on_min generalizing l with
  | empty =>
      simp only [Finset.card_empty, Nat.cast_zero, zero_add, sieveDensity, Finset.prod_empty]
      rw [div_self (by exact_mod_cast (ne_of_gt hl))]
  | @insert p P hmin ih =>
      have hpP : p ∉ P := fun hp ↦ (hmin p hp).false
      have hpl := hsmall p (Finset.mem_insert_self p P)
      have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
      have hl0 : (0 : ℚ) < l := by exact_mod_cast hl
      have hnext := ih (l + 1) (by omega) (fun q hq ↦ by have := hmin q hq; omega)
      have hfac : (l : ℚ) / (l + 1) ≤ 1 - (p : ℚ)⁻¹ := by
        have hinv : (p : ℚ)⁻¹ ≤ ((l : ℚ) + 1)⁻¹ := by
          apply inv_anti₀ (by positivity)
          exact_mod_cast hpl
        have he : (l : ℚ) / (l + 1) = 1 - ((l : ℚ) + 1)⁻¹ := by
          field_simp
          ring
        rw [he]
        linarith
      have hfac0 : (0 : ℚ) ≤ 1 - (p : ℚ)⁻¹ := (by positivity : (0 : ℚ) ≤ (l : ℚ) / (l + 1)).trans hfac
      rw [show sieveDensity (insert p P) = (1 - (p : ℚ)⁻¹) * sieveDensity P by
        simp [sieveDensity, hpP], Finset.card_insert_of_notMem hpP]
      calc
        (l : ℚ) / ((P.card + 1 : ℕ) + l) =
            ((l : ℚ) / (l + 1)) * ((l + 1 : ℕ) / (P.card + (l + 1) : ℕ) : ℚ) := by
          push_cast
          field_simp
          ring
        _ ≤ (1 - (p : ℚ)⁻¹) * sieveDensity P :=
          mul_le_mul hfac (by simpa only [Nat.cast_add] using hnext) (by positivity) hfac0

/-- A positive sifted count yields a position in the original `[a,a+L)` convention. -/
theorem exists_position_of_sieveCount_pos (P : Finset ℕ) (a : ℤ) (L : ℕ)
    (hpos : 0 < sieveCount P (a - 1) (a - 1 + L)) :
    ∃ i : ℕ, i < L ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ a + i := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hx' := Finset.mem_filter.mp hx
  have hxab := Finset.mem_Ioc.mp hx'.1
  have hnonneg : 0 ≤ x - a := by omega
  refine ⟨(x - a).toNat, ?_, ?_⟩
  · have hcast := Int.toNat_of_nonneg hnonneg
    omega
  · simpa only [Int.toNat_of_nonneg hnonneg, add_sub_cancel] using hx'.2

/-- The full elementary discrepancy estimate already improves the factorial bound
uniformly to `(k+1) 2^k`. -/
theorem elementary_exponential_bound (k : ℕ) :
    IsJacobsthalBound k ((k + 1) * 2 ^ k) := by
  intro n hn hk a
  let P := n.primeFactors
  have hP : IsPrimeSet P := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  let c := P.card
  let L := (c + 1) * 2 ^ c
  have hδ := sieveDensity_lower P 1 (by decide) (fun p hp ↦ (hP p hp).two_le)
  have hδ' : (1 : ℚ) ≤ sieveDensity P * ((c : ℚ) + 1) := by
    simpa only [Nat.cast_one, c] using (div_le_iff₀ (by positivity : (0 : ℚ) < P.card + 1)).mp hδ
  have hmain : (2 : ℚ) ^ c ≤ sieveDensity P * (L : ℚ) := by
    have hm := mul_le_mul_of_nonneg_right hδ' (by positivity : (0 : ℚ) ≤ 2 ^ c)
    dsimp only [L]
    push_cast
    nlinarith
  have herr := (abs_le.mp (sieveCount_discrepancy P hP (a - 1) (a - 1 + L)
    (by omega))).1
  have hlength : (((a - 1 + L) - (a - 1) : ℤ) : ℚ) = L := by push_cast; ring
  rw [hlength] at herr
  have hpos : 0 < sieveCount P (a - 1) (a - 1 + L) := by
    have hposq : (0 : ℚ) < sieveCount P (a - 1) (a - 1 + L) := by
      change -(2 ^ c - 1) ≤ _ at herr
      linarith
    exact_mod_cast hposq
  obtain ⟨i, hi, havoid⟩ := exists_position_of_sieveCount_pos P a L hpos
  refine ⟨i, hi.trans_le ?_, ?_⟩
  · dsimp only [L, c, P]
    gcongr
    norm_num
  · by_contra hcop
    obtain ⟨p, hp, hd⟩ := (not_coprime_iff_primeFactor n hn (a + i)).mp hcop
    exact havoid p hp hd

/-- An explicit stronger partial bound; this is not the quadratic conjecture. -/
theorem H_le_elementary_exponential (k : ℕ) : H k ≤ (k + 1) * 2 ^ k :=
  (H_le_iff k _).mpr (elementary_exponential_bound k)

/-- The empty sieve counts the integer interval exactly. -/
theorem sieveCount_empty (a b : ℤ) (hab : a ≤ b) :
    (sieveCount ∅ a b : ℤ) = b - a := by
  simp only [sieveCount, sifted, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, Finset.filter_true, Int.card_Ioc]
  exact Int.toNat_of_nonneg (sub_nonneg.mpr hab)

/-- The integer quotient-interval length is at most the rational ceiling. -/
theorem quotient_length_le_ceil (a b : ℤ) (p : ℕ) :
    b / (p : ℤ) - a / (p : ℤ) ≤ ⌈((b - a : ℤ) : ℚ) / p⌉ := by
  have herr := (abs_lt.mp (quotient_length_error a b p)).2
  have hceil := Int.le_ceil (((b - a : ℤ) : ℚ) / p)
  have hltq : ((b / (p : ℤ) - a / (p : ℤ) : ℤ) : ℚ) <
      (⌈((b - a : ℤ) : ℚ) / p⌉ : ℚ) + 1 := by linarith
  have hlt : b / (p : ℤ) - a / (p : ℤ) < ⌈((b - a : ℤ) : ℚ) / p⌉ + 1 := by
    exact_mod_cast hltq
  omega

/-- A strict sum-of-ceilings certificate implies a surviving integer. -/
theorem sieveCount_pos_of_sum_ceil_lt (P : Finset ℕ) (hP : IsPrimeSet P)
    (a b : ℤ) (hab : a ≤ b)
    (hsum : (∑ p ∈ P, ⌈((b - a : ℤ) : ℚ) / p⌉) < b - a) :
    0 < sieveCount P a b := by
  have he : (sieveCount ∅ a b : ℤ) ≤ (sieveCount P a b : ℤ) +
      ∑ p ∈ P, (sieveCount ∅ (a / p) (b / p) : ℤ) := by
    have hh := sieveCount_head_tail_exact ∅ P (by simp [IsPrimeSet]) hP
      (by simp) a b
    simp only [Finset.empty_union] at hh
    exact_mod_cast hh
  rw [sieveCount_empty a b hab] at he
  have hupper : (∑ p ∈ P, (sieveCount ∅ (a / p) (b / p) : ℤ)) ≤
      ∑ p ∈ P, ⌈((b - a : ℤ) : ℚ) / p⌉ := by
    apply Finset.sum_le_sum
    intro p hp
    rw [sieveCount_empty _ _ (Int.ediv_le_ediv (by exact_mod_cast (hP p hp).pos) hab)]
    exact quotient_length_le_ceil a b p
  omega

end CoveringInfrastructure
