import FormalConjecturesUtil

/-!
# S-Units, p-adic Valuations, and S-GCD Normalization

Elementary utilities on finite sets of primes `S`, `S`-units in `ℕ`, the `S`-valuation `uS`,
ultrametric properties of `padicValNat` (valid uniformly for `p = 2` and odd primes),
and `gcdS` normalization of finite subsets of `ℕ`.
-/

namespace Erdos126

/-- Every element of `S` is a prime natural number. -/
def IsPrimeSet (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, Nat.Prime p

/-- A positive integer `n` is an `S`-unit (in `ℕ`) if all its prime factors lie in `S`. -/
def IsSUnit (S : Finset ℕ) (n : ℕ) : Prop :=
  n ≠ 0 ∧ n.primeFactors ⊆ S

lemma IsSUnit.pos {S : Finset ℕ} {n : ℕ} (hn : IsSUnit S n) : 0 < n :=
  Nat.pos_of_ne_zero hn.1

lemma IsSUnit.of_dvd {S : Finset ℕ} {m n : ℕ} (hn : IsSUnit S n) (hdvd : m ∣ n) (hm : m ≠ 0) :
    IsSUnit S m :=
  ⟨hm, (Nat.primeFactors_mono hdvd hn.1).trans hn.2⟩

/-- Pairwise coprimality of prime powers for distinct primes. -/
lemma coprime_pow_of_prime_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (a b : ℕ) : Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr hne).pow a b

/-- If pairwise coprime numbers each divide `n`, their product over a `Finset` divides `n`. -/
lemma prod_dvd_of_coprime_prime_pow {S : Finset ℕ} (hS : IsPrimeSet S) (e : ℕ → ℕ) {n : ℕ}
    (hdvd : ∀ p ∈ S, p ^ e p ∣ n) : (∏ p ∈ S, p ^ e p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpNotMem ih =>
    rw [Finset.prod_insert hpNotMem]
    have hT : IsPrimeSet T := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hdvdT : (∏ q ∈ T, q ^ e q) ∣ n :=
      ih hT (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hdvdP : p ^ e p ∣ n := hdvd p (Finset.mem_insert_self p T)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ T, q ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact coprime_pow_of_prime_ne hp (hT q hq) (fun h => hpNotMem (h ▸ hq)) (e p) (e q)
    exact hcop.mul_dvd_of_dvd_of_dvd hdvdP hdvdT

lemma prod_pow_padicValNat_dvd {S : Finset ℕ} (hS : IsPrimeSet S) (n : ℕ) :
    (∏ p ∈ S, p ^ padicValNat p n) ∣ n :=
  prod_dvd_of_coprime_prime_pow hS (fun p => padicValNat p n) (fun _ _ => pow_padicValNat_dvd)

lemma prod_pow_padicValNat_pos {S : Finset ℕ} (hS : IsPrimeSet S) (e : ℕ → ℕ) :
    0 < ∏ p ∈ S, p ^ e p := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (hS p hp).pos (e p)

lemma prod_pow_padicValNat_le {S : Finset ℕ} (hS : IsPrimeSet S) {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ S, p ^ padicValNat p n) ≤ n :=
  Nat.le_of_dvd hn (prod_pow_padicValNat_dvd hS n)

lemma IsSUnit.prod_pow_padicValNat {S : Finset ℕ} (hS : IsPrimeSet S) {n : ℕ}
    (hn : IsSUnit S n) : (∏ p ∈ S, p ^ padicValNat p n) = n := by
  have hfact := Nat.prod_factorization_pow_eq_self hn.1
  rw [Finsupp.prod] at hfact
  have hsupp : n.factorization.support ⊆ S := by
    rw [Nat.support_factorization]
    exact hn.2
  have hsub : (∏ p ∈ n.factorization.support, p ^ n.factorization p) =
      ∏ p ∈ S, p ^ n.factorization p := by
    apply Finset.prod_subset hsupp
    intro p _ hpNotMem
    have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpNotMem
    rw [hzero, pow_zero]
  rw [hsub] at hfact
  calc
    (∏ p ∈ S, p ^ padicValNat p n) = ∏ p ∈ S, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_def n (hS p hp)]
    _ = n := hfact

lemma isSUnit_prod_pow {S : Finset ℕ} (hS : IsPrimeSet S) (e : ℕ → ℕ) :
    IsSUnit S (∏ p ∈ S, p ^ e p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [IsSUnit]
  | @insert p T hpNotMem ih =>
    rw [Finset.prod_insert hpNotMem]
    have hT : IsPrimeSet T := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have ihT := ih hT
    have hppos : p ^ e p ≠ 0 := (pow_pos hp.pos (e p)).ne'
    refine ⟨mul_ne_zero hppos ihT.1, ?_⟩
    rw [Nat.primeFactors_mul hppos ihT.1]
    apply Finset.union_subset
    · intro q hq
      have hqp : q = p := by
        have hqprime := Nat.prime_of_mem_primeFactors hq
        have hqdvd := Nat.dvd_of_mem_primeFactors hq
        exact (Nat.Prime.dvd_iff_eq hp hqprime.ne_one).mp (hqprime.dvd_of_dvd_pow hqdvd) |>.symm
      rw [hqp]
      exact Finset.mem_insert_self p T
    · exact ihT.2.trans (Finset.subset_insert p T)

/-- Logarithmic `S`-valuation `u_S(n) = ∑_{p ∈ S} ν_p(n) log p`. -/
noncomputable def uS (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, (padicValNat p n : ℝ) * Real.log (p : ℝ)

lemma uS_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ uS S n := by
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma uS_eq_log_prod {S : Finset ℕ} (hS : IsPrimeSet S) (n : ℕ) :
    uS S n = Real.log ((∏ p ∈ S, p ^ padicValNat p n : ℕ) : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  · simp_rw [uS, Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast (pow_pos (hS p hp).pos (padicValNat p n)).ne'

lemma uS_le_log {S : Finset ℕ} (hS : IsPrimeSet S) {n : ℕ} (hn : 0 < n) :
    uS S n ≤ Real.log (n : ℝ) := by
  rw [uS_eq_log_prod hS n]
  apply Real.log_le_log
  · exact_mod_cast prod_pow_padicValNat_pos hS (fun p => padicValNat p n)
  · exact_mod_cast prod_pow_padicValNat_le hS hn

lemma uS_eq_log {S : Finset ℕ} (hS : IsPrimeSet S) {n : ℕ} (hn : IsSUnit S n) :
    uS S n = Real.log (n : ℝ) := by
  rw [uS_eq_log_prod hS n, hn.prod_pow_padicValNat hS]

lemma uS_erase {S : Finset ℕ} [DecidableEq ℕ] {p : ℕ} (hp : p ∈ S) (n : ℕ) :
    uS (S.erase p) n = uS S n - (padicValNat p n : ℝ) * Real.log (p : ℝ) := by
  unfold uS
  rw [← Finset.add_sum_erase S (fun q => (padicValNat q n : ℝ) * Real.log (q : ℝ)) hp]
  ring

/- Ultrametric properties of `padicValNat` -/

lemma padicValNat_dvd_iff_le {p k a : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) :
    p ^ k ∣ a ↔ k ≤ padicValNat p a := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  simpa [ha] using padicValNat_dvd_iff k a

lemma padicValNat_add_eq_left_of_lt {p a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0)
    (hab : padicValNat p a < padicValNat p b) :
    padicValNat p (a + b) = padicValNat p a := by
  have hb : b ≠ 0 := by
    intro hb0
    subst hb0
    simp at hab
  have hab0 : a + b ≠ 0 := Nat.add_pos_left (Nat.pos_of_ne_zero ha) b |>.ne'
  set d := padicValNat p a
  apply le_antisymm
  · by_contra hgt
    have hgt' : d + 1 ≤ padicValNat p (a + b) := Nat.lt_of_not_ge hgt
    have hd1_ab : p ^ (d + 1) ∣ a + b := (padicValNat_dvd_iff_le hp hab0).mpr hgt'
    have hd1_b : p ^ (d + 1) ∣ b := (padicValNat_dvd_iff_le hp hb).mpr hab
    have hd1_a : p ^ (d + 1) ∣ a := by
      have := Nat.dvd_sub hd1_ab hd1_b
      simpa using this
    have hle : d + 1 ≤ d := (padicValNat_dvd_iff_le hp ha).mp hd1_a
    omega
  · have hd_a : p ^ d ∣ a := pow_padicValNat_dvd
    have hd_b : p ^ d ∣ b := (padicValNat_dvd_iff_le hp hb).mpr (Nat.le_of_lt hab)
    exact (padicValNat_dvd_iff_le hp hab0).mp (Nat.dvd_add hd_a hd_b)

lemma padicValNat_eq_of_lt_add {p a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : min (padicValNat p a) (padicValNat p b) < padicValNat p (a + b)) :
    padicValNat p a = padicValNat p b := by
  rcases lt_trichotomy (padicValNat p a) (padicValNat p b) with hlt | heq | hgt
  · rw [padicValNat_add_eq_left_of_lt hp ha hlt, min_eq_left (le_of_lt hlt)] at hab
    exact False.elim (lt_irrefl _ hab)
  · exact heq
  · rw [add_comm, padicValNat_add_eq_left_of_lt hp hb hgt, min_eq_right (le_of_lt hgt)] at hab
    exact False.elim (lt_irrefl _ hab)

/-- Valid identically for `p = 2` and odd primes `p`: if `ν_p(z + y) > min(ν_p(2z), ν_p(2y))`,
then `ν_p(2y) = ν_p(2z)`. -/
lemma padicValNat_two_mul_eq_of_lt_sum {p z y : ℕ} (hp : Nat.Prime p) (hz : z ≠ 0) (hy : y ≠ 0)
    (h : min (padicValNat p (2 * z)) (padicValNat p (2 * y)) < padicValNat p (z + y)) :
    padicValNat p (2 * y) = padicValNat p (2 * z) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hzy : z + y ≠ 0 := (Nat.add_pos_left (Nat.pos_of_ne_zero hz) y).ne'
  have h2 : padicValNat p (z + y) ≤ padicValNat p (2 * z + 2 * y) := by
    rw [← mul_add 2 z y, padicValNat.mul (by decide) hzy]
    omega
  exact (padicValNat_eq_of_lt_add hp (mul_ne_zero (by decide) hz)
    (mul_ne_zero (by decide) hy) (lt_of_lt_of_le h h2)).symm

/-- Valid identically for `p = 2` and odd primes `p`: if `ν_p(2y₁) = ν_p(2y₂) = d < e` and
`p^e ∣ |y₁ - y₂|`, then `ν_p(y₁ + y₂) = d`. -/
lemma padicValNat_sum_eq_two_mul_of_dvd_sub {p y₁ y₂ d e : ℕ} (hp : Nat.Prime p)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hne : y₁ ≠ y₂)
    (hd₁ : padicValNat p (2 * y₁) = d) (hd₂ : padicValNat p (2 * y₂) = d)
    (hde : d < e) (hsub : p ^ e ∣ max y₁ y₂ - min y₁ y₂) :
    padicValNat p (y₁ + y₂) = d := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff_eq : max y₁ y₂ - min y₁ y₂ = y₂ - y₁ := by
      rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]
    rw [hdiff_eq] at hsub
    have hdiff_ne : y₂ - y₁ ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    have he_le : e ≤ padicValNat p (y₂ - y₁) := (padicValNat_dvd_iff_le hp hdiff_ne).mp hsub
    have hsum_eq : y₁ + y₂ = 2 * y₁ + (y₂ - y₁) := by omega
    rw [hsum_eq, padicValNat_add_eq_left_of_lt hp (mul_ne_zero (by decide) hy₁.ne')]
    · exact hd₁
    · omega
  · have hdiff_eq : max y₁ y₂ - min y₁ y₂ = y₁ - y₂ := by
      rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]
    rw [hdiff_eq] at hsub
    have hdiff_ne : y₁ - y₂ ≠ 0 := Nat.sub_ne_zero_of_lt hgt
    have he_le : e ≤ padicValNat p (y₁ - y₂) := (padicValNat_dvd_iff_le hp hdiff_ne).mp hsub
    have hsum_eq : y₁ + y₂ = 2 * y₂ + (y₁ - y₂) := by omega
    rw [hsum_eq, padicValNat_add_eq_left_of_lt hp (mul_ne_zero (by decide) hy₂.ne')]
    · exact hd₂
    · omega

/- `S`-GCD and normalization of finite sets -/

/-- The `S`-part of the greatest common divisor of `B`. -/
def gcdS (S : Finset ℕ) (B : Finset ℕ) (hB : B.Nonempty) : ℕ :=
  ∏ p ∈ S, p ^ B.inf' hB (fun x => padicValNat p x)

lemma gcdS_pos {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty) :
    0 < gcdS S B hB :=
  prod_pow_padicValNat_pos hS _

lemma gcdS_isSUnit {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty) :
    IsSUnit S (gcdS S B hB) :=
  isSUnit_prod_pow hS _

lemma gcdS_dvd {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty)
    {x : ℕ} (hx : x ∈ B) (hx0 : x ≠ 0) : gcdS S B hB ∣ x := by
  apply prod_dvd_of_coprime_prime_pow hS
  intro p hp
  exact (padicValNat_dvd_iff_le (hS p hp) hx0).mpr (Finset.inf'_le (fun y => padicValNat p y) hx)

lemma padicValNat_gcdS {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty)
    {p : ℕ} (hp : p ∈ S) :
    padicValNat p (gcdS S B hB) = B.inf' hB (fun x => padicValNat p x) := by
  classical
  unfold gcdS
  rw [← Finset.mul_prod_erase S (fun q => q ^ B.inf' hB (fun x => padicValNat q x)) hp]
  have hpPrime : Nat.Prime p := hS p hp
  have : Fact (Nat.Prime p) := ⟨hpPrime⟩
  have hrest_pos : (∏ q ∈ S.erase p, q ^ B.inf' hB (fun x => padicValNat q x)) ≠ 0 := by
    apply (Finset.prod_pos _).ne'
    intro q hq
    exact pow_pos (hS q (Finset.mem_of_mem_erase hq)).pos _
  have hnotdvd : ¬ p ∣ ∏ q ∈ S.erase p, q ^ B.inf' hB (fun x => padicValNat q x) := by
    have hcop : Nat.Coprime p (∏ q ∈ S.erase p, q ^ B.inf' hB (fun x => padicValNat q x)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
      simpa using coprime_pow_of_prime_ne hpPrime (hS q (Finset.mem_of_mem_erase hq))
        hne 1 (B.inf' hB (fun x => padicValNat q x))
    intro hdvd
    exact hpPrime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
  rw [padicValNat.mul (pow_pos hpPrime.pos _).ne' hrest_pos, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnotdvd, add_zero]

/-- Normalize `B` by dividing every element by `gcdS S B hB`. -/
def normSet (S : Finset ℕ) (B : Finset ℕ) (hB : B.Nonempty) : Finset ℕ :=
  B.image (fun x => x / gcdS S B hB)

lemma normSet_nonempty {S : Finset ℕ} {B : Finset ℕ} (hB : B.Nonempty) :
    (normSet S B hB).Nonempty :=
  hB.image _

lemma card_normSet {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty)
    (hpos : ∀ x ∈ B, 0 < x) : (normSet S B hB).card = B.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  dsimp at hxy
  have hdx : gcdS S B hB ∣ x := gcdS_dvd hS hB hx (hpos x hx).ne'
  have hdy : gcdS S B hB ∣ y := gcdS_dvd hS hB hy (hpos y hy).ne'
  calc
    x = gcdS S B hB * (x / gcdS S B hB) := (Nat.mul_div_cancel' hdx).symm
    _ = gcdS S B hB * (y / gcdS S B hB) := by rw [hxy]
    _ = y := Nat.mul_div_cancel' hdy

lemma pos_of_mem_normSet {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty)
    (hpos : ∀ x ∈ B, 0 < x) {z : ℕ} (hz : z ∈ normSet S B hB) : 0 < z := by
  rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
  have hdx : gcdS S B hB ∣ x := gcdS_dvd hS hB hx (hpos x hx).ne'
  exact Nat.div_pos (Nat.le_of_dvd (hpos x hx) hdx) (gcdS_pos hS hB)

lemma exists_not_dvd_normSet {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty)
    (hpos : ∀ x ∈ B, 0 < x) {p : ℕ} (hp : p ∈ S) :
    ∃ w ∈ normSet S B hB, ¬ p ∣ w := by
  have hpPrime : Nat.Prime p := hS p hp
  have : Fact (Nat.Prime p) := ⟨hpPrime⟩
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_mem_eq_inf' hB (fun y => padicValNat p y)
  set q := x / gcdS S B hB
  refine ⟨q, Finset.mem_image_of_mem _ hx, ?_⟩
  have hdx : gcdS S B hB ∣ x := gcdS_dvd hS hB hx (hpos x hx).ne'
  have hmul : gcdS S B hB * q = x := Nat.mul_div_cancel' hdx
  have hq0 : q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (hpos x hx) hdx) (gcdS_pos hS hB)).ne'
  have hval : padicValNat p x = padicValNat p (gcdS S B hB) + padicValNat p q := by
    conv_lhs => rw [← hmul]
    exact padicValNat.mul (gcdS_pos hS hB).ne' hq0
  rw [padicValNat_gcdS hS hB hp, hxmin] at hval
  have hzero : padicValNat p q = 0 := by omega
  intro hdvd
  have hle : 1 ≤ padicValNat p q :=
    (padicValNat_dvd_iff_le hpPrime hq0).mp (by simpa using hdvd)
  omega

lemma isSUnit_add_normSet {S : Finset ℕ} (hS : IsPrimeSet S) {B : Finset ℕ} (hB : B.Nonempty)
    (hpos : ∀ x ∈ B, 0 < x)
    (hsum : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → IsSUnit S (x + y))
    {z₁ z₂ : ℕ} (hz₁ : z₁ ∈ normSet S B hB) (hz₂ : z₂ ∈ normSet S B hB) (hne : z₁ ≠ z₂) :
    IsSUnit S (z₁ + z₂) := by
  rcases Finset.mem_image.mp hz₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨x₂, hx₂, rfl⟩
  have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
  have hd₁ : gcdS S B hB ∣ x₁ := gcdS_dvd hS hB hx₁ (hpos x₁ hx₁).ne'
  have hd₂ : gcdS S B hB ∣ x₂ := gcdS_dvd hS hB hx₂ (hpos x₂ hx₂).ne'
  have hmul : gcdS S B hB * (x₁ / gcdS S B hB + x₂ / gcdS S B hB) = x₁ + x₂ := by
    rw [mul_add, Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]
  have h1 : 0 < x₁ / gcdS S B hB :=
    pos_of_mem_normSet hS hB hpos (Finset.mem_image_of_mem _ hx₁)
  have hqpos : x₁ / gcdS S B hB + x₂ / gcdS S B hB ≠ 0 :=
    (Nat.add_pos_left h1 _).ne'
  exact (hsum x₁ hx₁ x₂ hx₂ hxne).of_dvd ⟨gcdS S B hB, hmul.symm.trans (mul_comm _ _)⟩ hqpos

end Erdos126
