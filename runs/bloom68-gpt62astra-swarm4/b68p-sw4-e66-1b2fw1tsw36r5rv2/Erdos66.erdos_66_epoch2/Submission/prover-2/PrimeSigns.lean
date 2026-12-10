import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Independent Legendre signs on a run of consecutive slopes

An elementary CRT and quadratic reciprocity construction. The modulus and the slopes do not
need to change with the sign assignment. No theorem about primes in progressions is used.
-/

set_option autoImplicit false

namespace PrimeSigns
open Finset

/-- Each slope has an odd prime divisor of multiplicity one that divides no other slope. -/
structure PrivatePrimes {ι : Type*} (a ℓ : ι → ℕ) : Prop where
  prime : ∀ j, (ℓ j).Prime
  ne_two : ∀ j, ℓ j ≠ 2
  valuation : ∀ j, (a j).factorization (ℓ j) = 1
  exclusive : ∀ {i j}, i ≠ j → ¬ ℓ i ∣ a j

namespace PrivatePrimes
variable {ι : Type*} {a ℓ : ι → ℕ} (h : PrivatePrimes a ℓ)
include h

theorem ne_zero (j : ι) : a j ≠ 0 := by
  intro he
  simpa [he] using h.valuation j

theorem dvd (j : ι) : ℓ j ∣ a j :=
  ((h.prime j).dvd_iff_one_le_factorization (h.ne_zero j)).mpr (h.valuation j).ge

theorem injective : Function.Injective ℓ := by
  intro i j hij
  by_contra hne
  exact h.exclusive hne (hij ▸ h.dvd j)

end PrivatePrimes

/-- The residue `p` modulo `p²` witnesses multiplicity exactly one. -/
theorem factorization_one_of_modEq {p n : ℕ} (hp : p.Prime) (h : n ≡ p [MOD p ^ 2]) :
    n.factorization p = 1 := by
  have hd : p ∣ n := Nat.modEq_zero_iff_dvd.mp <|
    (h.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))).trans Nat.modulus_modEq_zero
  have hnd : ¬ p ^ 2 ∣ n := by
    intro hh
    have hd' : p ^ 2 ∣ p := Nat.modEq_zero_iff_dvd.mp (h.symm.trans hh.modEq_zero_nat)
    have := Nat.le_of_dvd hp.pos hd'
    nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]
  have hn : n ≠ 0 := fun he => hnd (he ▸ dvd_zero _)
  have hl := hp.factorization_pos_of_dvd hn hd
  have hu := mt (hp.pow_dvd_iff_le_factorization hn).mpr hnd
  omega

/-- Construct a run of consecutive positive slopes with private primes.  The primes themselves
can be taken to be distinct primes above `m`, regardless of the lower bound `B`. -/
theorem exists_private_slopes (m B : ℕ) :
    ∃ A ≥ B, ∃ ℓ : Fin m → ℕ,
      (∀ j, m < ℓ j) ∧ (∀ j, A + j.val ≡ ℓ j [MOD (ℓ j) ^ 2]) ∧
      PrivatePrimes (fun j => A + j.val) ℓ := by
  classical
  let ℓ (j : Fin m) := Nat.nth Nat.Prime (m + j.val + 3)
  have hprime (j : Fin m) : (ℓ j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hlarge (j : Fin m) : m + j.val + 3 ≤ ℓ j :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  have hinj : Function.Injective ℓ := by
    intro i j he
    have h' := Nat.nth_injective Nat.infinite_setOfPred_prime he
    apply Fin.ext
    omega
  let d (j : Fin m) := (ℓ j) ^ 2
  have hn (j : Fin m) : d j ≠ 0 := pow_ne_zero _ (hprime j).ne_zero
  let k := Nat.chineseRemainderOfFinset (fun j => ℓ j - j.val) d univ
    (fun i _ => hn i) (fun i _ j _ hij =>
      ((Nat.coprime_primes (hprime i) (hprime j)).mpr (hinj.ne hij)).pow 2 2)
  let D := ∏ j, d j
  have hD : 0 < D := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i _ => hn i))
  let A := D * (B+1) + k.val
  have hB : B ≤ A := by
    dsimp only [A]
    have := Nat.le_mul_of_pos_left (B+1) hD
    omega
  have hcon (j : Fin m) : A + j.val ≡ ℓ j [MOD d j] := by
    have hj : d j ∣ D := dvd_prod_of_mem d (mem_univ j)
    have hAk : A ≡ k.val [MOD D] := Nat.ModEq.modulus_mul_add
    have := ((hAk.of_dvd hj).trans (k.property j (mem_univ j))).add_right j.val
    rwa [Nat.sub_add_cancel (by have := hlarge j; omega : j.val ≤ ℓ j)] at this
  have hval (j : Fin m) := factorization_one_of_modEq (hprime j) (hcon j)
  refine ⟨A, hB, ℓ, fun j => by have := hlarge j; omega, hcon,
    ⟨hprime, fun j => by have := hlarge j; omega, hval, ?_⟩⟩
  intro i j hij hdj
  have hdi : ℓ i ∣ A + i.val := Nat.modEq_zero_iff_dvd.mp <|
    ((hcon i).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans Nat.modulus_modEq_zero
  have h' := (hdi.modEq_zero_nat.trans hdj.modEq_zero_nat.symm).add_left_cancel' A
  apply hij (Fin.ext (h'.eq_of_lt_of_lt ?_ ?_)) <;> have := hlarge i <;> omega

/-- A reduced residue class with prescribed Legendre signs at all its primes. -/
structure SignClass {ι : Type*} (a : ι → ℕ) (σ : ι → ℤ) (M r : ℕ) : Prop where
  lt_modulus : r < M
  coprime : r.Coprime M
  mod_eight : r ≡ 3 [MOD 8]
  prime_values : ∀ (q : ℕ) (hq : q.Prime), q ≡ r [MOD M] →
    q % 4 = 3 ∧ ∀ j, @legendreSym q ⟨hq⟩ (a j) = σ j

/-- For `q ≡ 3 (mod 4)`, reciprocity absorbs its sign into the numerator `-q`. -/
theorem reciprocity_neg {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q % 4 = 3) :
    legendreSym q p = legendreSym p (-(q : ℤ)) := by
  rw [legendreSym.quadratic_reciprocity' hp (by omega), legendreSym.at_neg hp,
    Nat.mul_comm (p / 2) (q / 2), pow_mul, ZMod.neg_one_pow_div_two_of_three_mod_four hq,
    ZMod.χ₄_eq_neg_one_pow ((Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp)]

private theorem exists_residue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (s : ℤ)
    (hs : s = 1 ∨ s = -1) : ∃ c : ℕ, c.Coprime p ∧ (s = 1 → p ∣ c + 1) ∧
      ∀ (q : ℕ) (hq : q.Prime), q % 4 = 3 → q ≡ c [MOD p] → @legendreSym q ⟨hq⟩ p = s := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : ∃ x : ZMod p, x ≠ 0 ∧ quadraticChar (ZMod p) x = s ∧ (s = 1 → x = 1) := by
    rcases hs with rfl | rfl
    · exact ⟨1, one_ne_zero, map_one _, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
      exact ⟨x.val, x.ne_zero, hx, by norm_num⟩
  obtain ⟨x, h0, hx, h1⟩ := hx
  refine ⟨(-x).val, ?_, ?_, ?_⟩
  · apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr h0)
  · intro hs1
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [h1 hs1]
  · intro q hq hq3 hqc
    let : Fact q.Prime := ⟨hq⟩
    have hneg : (q : ZMod p) = -x :=
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hqc).trans (ZMod.natCast_zmod_val _)
    rw [reciprocity_neg hp2 hq3, legendreSym, Int.cast_neg, Int.cast_natCast, hneg, neg_neg]
    exact hx

/-- The common CRT modulus for a finite set of odd primes. -/
def modulus (P : Finset ℕ) := 8 * ∏ p ∈ P, p

/-- Realize arbitrary signs on a finite set of odd primes. A requested positive sign uses
residue `-1` at that prime (expressed as `p ∣ r + 1`). -/
theorem exists_class_on_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (s : ℕ → ℤ) (hs : ∀ p ∈ P, s p = 1 ∨ s p = -1) :
    ∃ r, SignClass (fun p : P => p.val) (fun p : P => s p.val) (modulus P) r ∧
      ∀ p ∈ P, s p = 1 → p ∣ r + 1 := by
  classical
  choose! c hc hneg hsym using fun p (hp : p ∈ P) =>
    exists_residue (hP p hp).1 (hP p hp).2 (s p) (hs p hp)
  let D := ∏ p ∈ P, p
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hd (p : ℕ) (hp : p ∈ P) : p ∣ D := dvd_prod_of_mem id hp
  have h8 : Nat.Coprime 8 D := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((Nat.coprime_primes Nat.prime_two (hP p hp).1).mpr (hP p hp).2.symm).pow_left 3
  let k := Nat.chineseRemainderOfFinset c id P (fun p hp => (hP p hp).1.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
  let r := Nat.chineseRemainder h8 3 k.val
  have hr (p : ℕ) (hp : p ∈ P) : r.val ≡ c p [MOD p] :=
    (r.property.2.of_dvd (hd p hp)).trans (k.property p hp)
  have hr8 : r.val.Coprime 8 := r.property.1.gcd_eq.trans (by decide)
  have hrD : r.val.Coprime D := Nat.coprime_prod_right_iff.mpr fun p hp =>
    (hr p hp).gcd_eq.trans (hc p hp)
  refine ⟨r.val, ⟨Nat.chineseRemainder_lt_mul h8 _ _ (by decide) hD, hr8.mul_right hrD,
    r.property.1, ?_⟩, ?_⟩
  · intro q hq hqr
    have hq8 : q ≡ 3 [MOD 8] := (hqr.of_dvd (dvd_mul_right 8 D)).trans r.property.1
    have hq4 : q % 4 = 3 := hq8.of_dvd (by decide : 4 ∣ 8)
    refine ⟨hq4, fun p => hsym p.val p.property q hq hq4 ?_⟩
    exact (hqr.of_dvd ((hd p.val p.property).trans (dvd_mul_left D 8))).trans (hr p.val p.property)
  · intro p hp hs1
    exact Nat.modEq_zero_iff_dvd.mp <|
      ((hr p hp).add_right 1).trans (hneg p hp hs1).modEq_zero_nat

/-- All odd prime divisors appearing in a finite family of slopes. -/
def oddPrimeDivisors {ι : Type*} [Fintype ι] (a : ι → ℕ) : Finset ℕ :=
  (univ.biUnion (fun j => (a j).primeFactors)).erase 2

theorem mem_oddPrimeDivisors {ι : Type*} [Fintype ι] {a : ι → ℕ} {p : ℕ} :
    p ∈ oddPrimeDivisors a ↔ p ≠ 2 ∧ ∃ j, p ∈ (a j).primeFactors := by
  simp [oddPrimeDivisors]

theorem prime_of_mem_oddPrimeDivisors {ι : Type*} [Fintype ι] {a : ι → ℕ} {p : ℕ}
    (hp : p ∈ oddPrimeDivisors a) : p.Prime ∧ p ≠ 2 := by
  obtain ⟨hp2, j, hj⟩ := mem_oddPrimeDivisors.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hj, hp2⟩

private theorem legendre_factorization {q n : ℕ} [Fact q.Prime] {T : Finset ℕ} (hn : n ≠ 0)
    (hT : n.primeFactors ⊆ T) :
    legendreSym q n = ∏ p ∈ T, legendreSym q p ^ n.factorization p := by
  let f : ℕ →* ℤ := (legendreSym.hom q).toMonoidHom.comp (Nat.castRingHom ℤ).toMonoidHom
  change f n = ∏ p ∈ T, f p ^ n.factorization p
  calc
    f n = f (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
      congrArg f (Nat.prod_primeFactors_pow_factorization hn)
    _ = ∏ p ∈ n.primeFactors, f p ^ n.factorization p := by simp only [map_prod, map_pow]
    _ = _ := prod_subset hT fun p _ hp => by
      have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [he]

private theorem legendre_two {q : ℕ} [Fact q.Prime] (hq : q ≡ 3 [MOD 8]) :
    legendreSym q 2 = -1 := by
  have h : q % 8 = 3 := hq
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h]
  rfl

/-- Any family with private primes admits all profiles with modulus
`8 * ∏ p ∈ oddPrimeDivisors a, p`.  Outside the private primes the residue is always `-1`.
The factor at 2 in each slope is accounted for even if it has odd valuation. -/
theorem PrivatePrimes.exists_sign_class {ι : Type*} [Fintype ι] {a ℓ : ι → ℕ}
    (h : PrivatePrimes a ℓ) (σ : ι → ℤ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    ∃ r, SignClass a σ (modulus (oddPrimeDivisors a)) r ∧
      ∀ p ∈ oddPrimeDivisors a, (∀ j, ℓ j ≠ p) → p ∣ r + 1 := by
  classical
  let P := oddPrimeDivisors a
  have hℓ (j : ι) : ℓ j ∈ P := mem_oddPrimeDivisors.mpr
    ⟨h.ne_two j, j, (h.prime j).mem_primeFactors (h.dvd j) (h.ne_zero j)⟩
  have h2 : 2 ∉ P := notMem_erase _ _
  have hsubset (j : ι) : (a j).primeFactors ⊆ insert 2 P := by
    intro p hp
    rcases eq_or_ne p 2 with rfl | hne
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_oddPrimeDivisors.mpr ⟨hne, j, hp⟩)
  -- The desired symbol at the private prime cancels the factor from 2.
  let t (j : ι) := (-1 : ℤ) ^ (a j).factorization 2 * σ j
  have ht (j : ι) : t j = 1 ∨ t j = -1 := by
    rcases hσ j with hs | hs <;> rcases neg_one_pow_eq_or ℤ ((a j).factorization 2) with he | he <;>
      simp [t, he, hs]
  let s := Function.extend ℓ t (fun _ => (1 : ℤ))
  have hon (j : ι) : s (ℓ j) = t j := h.injective.extend_apply ..
  have hoff (p : ℕ) (hn : ¬∃ j, ℓ j = p) : s p = 1 := Function.extend_apply' _ _ _ hn
  have hs (p : ℕ) : s p = 1 ∨ s p = -1 := by
    by_cases hp : ∃ j, ℓ j = p
    · obtain ⟨j, rfl⟩ := hp; rw [hon]; exact ht j
    · exact Or.inl (hoff p hp)
  obtain ⟨r, hr, hminus⟩ := exists_class_on_primes P (fun _ hp => prime_of_mem_oddPrimeDivisors hp)
    s (fun p _ => hs p)
  refine ⟨r, ⟨hr.lt_modulus, hr.coprime, hr.mod_eight, ?_⟩,
    fun p hp hn => hminus p hp (hoff p (by simpa using hn))⟩
  intro q hq hqr
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq4, hpr⟩ := hr.prime_values q hq hqr
  have hq8 : q ≡ 3 [MOD 8] := (hqr.of_dvd (dvd_mul_right 8 _)).trans hr.mod_eight
  have hchar (p : ℕ) (hp : p ∈ P) : legendreSym q p = s p := hpr ⟨p, hp⟩
  refine ⟨hq4, ?_⟩
  intro j
  have hprod : ∏ p ∈ P, legendreSym q p ^ (a j).factorization p = t j := by
    rw [prod_eq_single_of_mem (ℓ j) (hℓ j), hchar _ (hℓ j), hon, h.valuation, pow_one]
    intro p hp hne
    by_cases hmem : ∃ i, ℓ i = p
    · obtain ⟨i, rfl⟩ := hmem
      have he := Nat.factorization_eq_zero_of_not_dvd (h.exclusive (fun hij => hne (congrArg ℓ hij)))
      simp [he]
    · rw [hchar p hp, hoff p hmem, one_pow]
  rw [legendre_factorization (h.ne_zero j) (hsubset j), prod_insert h2, Nat.cast_ofNat, legendre_two hq8, hprod]
  rcases neg_one_pow_eq_or ℤ ((a j).factorization 2) with he | he <;> simp [t, he]

/-- For arbitrarily large offsets, there is a run of `m` consecutive slopes realizing every
sign profile. Both `A` and the positive modulus `M` are chosen *before* the profile. This theorem
constructs reduced residue classes, not primes in those classes. -/
theorem exists_consecutive_sign_classes (m B : ℕ) :
    ∃ A ≥ B, ∃ M > 0, 8 ∣ M ∧ ∀ σ : Fin m → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) →
      ∃ r, SignClass (fun j => A + j.val) σ M r := by
  obtain ⟨A, hA, ℓ, _, _, h⟩ := exists_private_slopes m B
  let P := oddPrimeDivisors (fun j : Fin m => A + j.val)
  have hpos : 0 < ∏ p ∈ P, p := Nat.pos_of_ne_zero <|
    prod_ne_zero_iff.mpr fun _ hp => (prime_of_mem_oddPrimeDivisors hp).1.ne_zero
  refine ⟨A, hA, modulus P, Nat.mul_pos (by decide) hpos, dvd_mul_right 8 _, fun σ hσ => ?_⟩
  exact (h.exists_sign_class σ hσ).imp fun _ hr => hr.1

/-- The literal two-element subtype of sign values. -/
abbrev Sign := {z : ℤ // z = 1 ∨ z = -1}

/-- Subtype version for profiles whose signs are certified by their type. -/
theorem exists_consecutive_sign_classes_subtype (m B : ℕ) :
    ∃ A ≥ B, ∃ M > 0, 8 ∣ M ∧ ∀ σ : Fin m → Sign,
      ∃ r, SignClass (fun j => A + j.val) (fun j => (σ j).val) M r := by
  obtain ⟨A, hA, M, hM, h8, H⟩ := exists_consecutive_sign_classes m B
  exact ⟨A, hA, M, hM, h8, fun σ => H _ fun j => (σ j).property⟩

end PrimeSigns
