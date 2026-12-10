import Submission.PolynomialCongruences

/-!
# Algebraic structure of polynomial congruence root counts

This file uses the integer-divisibility count from `PolynomialCongruences`.
In particular it does not discard negative polynomial values. The finite
`ZMod` interpretation requires a nonzero modulus, whereas multiplicativity
and translation invariance also respect the convention `rootCount f 0 = 0`.
The finite Hensel results give `rootCount f (p^k) = rootCount f p` for `k > 0`
when every root modulo `p` has nonzero derivative. The discriminant corollary
for arbitrary integer polynomials excludes primes dividing
`f.leadingCoeff * f.discr`; for monic polynomials it excludes only `f.discr`.
No root-mean asymptotic or estimate at singular primes is asserted here.

The sharper discriminant-only criterion for a general primitive, nonmonic
polynomial when its degree drops modulo `p` is not proved in this file. The
resultant identity has a leading-coefficient factor, so that case needs a
separate discriminant-under-degree-drop argument, not an application of CRT
or Hensel lifting.
-/

open Finset

namespace Erdos975.RootArithmetic

open PolynomialCongruences

/-- The actual roots in the residue ring, including roots of the zero polynomial.
Unlike `Polynomial.roots`, this definition works over a composite modulus. -/
abbrev RootsMod (f : Polynomial ℤ) (q : ℕ) :=
  {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).eval x = 0}

/-- Representatives in the defining finite count and roots in `ZMod q` are equivalent. -/
def rootResiduesEquiv (f : Polynomial ℤ) (q : ℕ) [NeZero q] :
    ↥((range q).filter fun r : ℕ => (q : ℤ) ∣ f.eval (r : ℤ)) ≃ RootsMod f q where
  toFun r := ⟨(r.val : ZMod q), by
    simpa only [Int.cast_natCast] using
      (dvd_eval_iff_eval_map_zmod_eq_zero f q (r.val : ℤ)).mp
        (mem_filter.mp r.property).2⟩
  invFun x := ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr x.val.val_lt, by
    apply (dvd_eval_iff_eval_map_zmod_eq_zero f q (x.val.val : ℤ)).mpr
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using x.property⟩⟩
  left_inv r := by
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp r.property).1)
  right_inv x := by
    apply Subtype.ext
    exact ZMod.natCast_zmod_val x.val

/-- The representative count is the cardinality of the residue-ring root type. -/
theorem rootCount_eq_card_rootsMod (f : Polynomial ℤ) (q : ℕ) [NeZero q] :
    rootCount f q = Fintype.card (RootsMod f q) := by
  rw [← Fintype.card_congr (rootResiduesEquiv f q), Fintype.card_coe]
  rfl

/-- A finite-set version of the residue-ring interpretation. -/
theorem rootCount_eq_card_filter_zmod (f : Polynomial ℤ) (q : ℕ) [NeZero q] :
    rootCount f q =
      (univ.filter fun x : ZMod q => (f.map (Int.castRingHom (ZMod q))).eval x = 0).card := by
  rw [rootCount_eq_card_rootsMod, Fintype.card_subtype]

/-- Integer-polynomial evaluation commutes with every ring homomorphism. -/
theorem map_eval_int {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : Polynomial ℤ) (x : R) :
    φ ((f.map (Int.castRingHom R)).eval x) =
      (f.map (Int.castRingHom S)).eval (φ x) := by
  have h : φ.comp (Int.castRingHom R) = Int.castRingHom S := Subsingleton.elim _ _
  simpa only [Polynomial.map_map, h] using
    (Polynomial.eval_map_apply (p := f.map (Int.castRingHom R)) φ x).symm

/-- CRT restricts to an equivalence on polynomial roots. No degree or primitivity
assumption is needed, and even the ring equivalence allows a zero modulus. -/
def rootsModCRTEq (f : Polynomial ℤ) {m n : ℕ} (h : m.Coprime n) :
    RootsMod f (m * n) ≃ RootsMod f m × RootsMod f n := by
  let e := ZMod.chineseRemainder h
  have heval (x : ZMod (m * n)) :
      e ((f.map (Int.castRingHom (ZMod (m * n)))).eval x) =
        ((f.map (Int.castRingHom (ZMod m))).eval (e x).1,
         (f.map (Int.castRingHom (ZMod n))).eval (e x).2) := by
    apply Prod.ext
    · exact map_eval_int ((RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom) f x
    · exact map_eval_int ((RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom) f x
  refine (e.toEquiv.subtypeEquiv (p := fun x =>
      (f.map (Int.castRingHom (ZMod (m * n)))).eval x = 0)
    (q := fun y => (f.map (Int.castRingHom (ZMod m))).eval y.1 = 0 ∧
      (f.map (Int.castRingHom (ZMod n))).eval y.2 = 0) ?_).trans
        (Equiv.subtypeProdEquivProd
          (p := fun x : ZMod m => (f.map (Int.castRingHom (ZMod m))).eval x = 0)
          (q := fun x : ZMod n => (f.map (Int.castRingHom (ZMod n))).eval x = 0))
  intro x
  constructor
  · intro hx
    have hh := congrArg e hx
    rw [heval, map_zero] at hh
    exact Prod.mk.inj hh
  · intro hx
    apply e.injective
    rw [heval, map_zero]
    exact Prod.ext hx.1 hx.2

/-- Multiplicativity of the root count at coprime moduli. Positivity is not needed
in this formulation: the empty count at modulus zero makes those cases valid too. -/
theorem rootCount_mul_coprime (f : Polynomial ℤ) {m n : ℕ} (h : m.Coprime n) :
    rootCount f (m * n) = rootCount f m * rootCount f n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  rw [rootCount_eq_card_rootsMod, rootCount_eq_card_rootsMod,
    rootCount_eq_card_rootsMod, Fintype.card_congr (rootsModCRTEq f h), Fintype.card_prod]

/-- Translating the input of a polynomial permutes its roots in every residue ring. -/
def rootsModTranslateEquiv (f : Polynomial ℤ) (a : ℤ) (q : ℕ) :
    RootsMod (f.comp (Polynomial.X + Polynomial.C a)) q ≃ RootsMod f q := by
  refine (Equiv.addRight (a : ZMod q)).subtypeEquiv ?_
  intro x
  simp [Polynomial.map_comp, Polynomial.eval_comp, Equiv.addRight]

/-- The root count is invariant under every integer translation, also negative ones. -/
theorem rootCount_comp_X_add_C (f : Polynomial ℤ) (a : ℤ) (q : ℕ) :
    rootCount (f.comp (Polynomial.X + Polynomial.C a)) q = rootCount f q := by
  by_cases hq : q = 0
  · simp [hq]
  let : NeZero q := ⟨hq⟩
  rw [rootCount_eq_card_rootsMod, rootCount_eq_card_rootsMod]
  exact Fintype.card_congr (rootsModTranslateEquiv f a q)

/-- Translation invariance in Mathlib's Taylor-polynomial notation. -/
theorem rootCount_taylor (f : Polynomial ℤ) (a : ℤ) (q : ℕ) :
    rootCount (Polynomial.taylor a f) q = rootCount f q := by
  rw [Polynomial.taylor_apply]
  exact rootCount_comp_X_add_C f a q

/-- Over a prime modulus, a nonzero reduction has at most its degree many roots. -/
theorem rootCount_prime_le_natDegree_map (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    rootCount f p ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  rw [rootCount_eq_card_filter_zmod]
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hf).mpr (mem_filter.mp hx).2

/-- In particular the original integer degree bounds the prime root count. -/
theorem rootCount_prime_le_natDegree (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hf : f.map (Int.castRingHom (ZMod p)) ≠ 0) :
    rootCount f p ≤ f.natDegree :=
  (rootCount_prime_le_natDegree_map f hp hf).trans Polynomial.natDegree_map_le

/-- A primitive integer polynomial cannot become the zero polynomial modulo a prime. -/
theorem map_zmod_ne_zero_of_isPrimitive (f : Polynomial ℤ) (hf : f.IsPrimitive)
    {p : ℕ} (hp : p.Prime) : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hzero
  have hdiv : Polynomial.C (p : ℤ) ∣ f := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff i) p).mp
    have hi := congrArg (fun g : Polynomial (ZMod p) => g.coeff i) hzero
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] using hi
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ hdiv)

/-- The prime root bound for primitive integer polynomials, with no irreducibility
or positive-degree hypothesis. -/
theorem rootCount_prime_le_natDegree_of_isPrimitive (f : Polynomial ℤ)
    (hf : f.IsPrimitive) {p : ℕ} (hp : p.Prime) : rootCount f p ≤ f.natDegree :=
  rootCount_prime_le_natDegree f hp (map_zmod_ne_zero_of_isPrimitive f hf hp)

/-- The root count as an arithmetic function, for use with Mathlib's multiplicative
function and prime-factorization APIs. -/
def rootCountingFunction (f : Polynomial ℤ) : ArithmeticFunction ℕ where
  toFun := rootCount f
  map_zero' := rootCount_zero f

@[simp] theorem rootCountingFunction_apply (f : Polynomial ℤ) (q : ℕ) :
    rootCountingFunction f q = rootCount f q := rfl

theorem rootCountingFunction_isMultiplicative (f : Polynomial ℤ) :
    (rootCountingFunction f).IsMultiplicative :=
  ⟨rootCount_one f, fun h => rootCount_mul_coprime f h⟩

/-- Root counts multiply over any finite family of pairwise coprime moduli. -/
theorem rootCount_prod (f : Polynomial ℤ) {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hs : (s : Set ι).Pairwise (fun i j => (g i).Coprime (g j))) :
    rootCount f (∏ i ∈ s, g i) = ∏ i ∈ s, rootCount f (g i) :=
  ArithmeticFunction.IsMultiplicative.map_prod g (rootCountingFunction_isMultiplicative f) s hs

/-- Nonvanishing of the derivative at every root modulo `p`, expressed by integer
divisibility. For prime `p`, this means that all roots are simple. For composite
moduli it does not assert that the derivative is a unit. Polynomials with no
roots are allowed; splitting is not assumed. -/
def HasSimpleRootsMod (f : Polynomial ℤ) (p : ℕ) : Prop :=
  ∀ a : ℤ, (p : ℤ) ∣ f.eval a → ¬ (p : ℤ) ∣ f.derivative.eval a

/-- The integer simple-root condition is exactly the residue-ring condition. -/
theorem hasSimpleRootsMod_iff (f : Polynomial ℤ) (p : ℕ) :
    HasSimpleRootsMod f p ↔
      ∀ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval x = 0 →
        (f.derivative.map (Int.castRingHom (ZMod p))).eval x ≠ 0 := by
  constructor
  · intro h x hx hd
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    exact h a ((dvd_eval_iff_eval_map_zmod_eq_zero f p a).mpr hx)
      ((dvd_eval_iff_eval_map_zmod_eq_zero f.derivative p a).mpr hd)
  · intro h a ha hd
    exact h (a : ZMod p) ((dvd_eval_iff_eval_map_zmod_eq_zero f p a).mp ha)
      ((dvd_eval_iff_eval_map_zmod_eq_zero f.derivative p a).mp hd)

/-- A polynomial whose roots are all simple cannot be identically zero modulo the modulus. -/
theorem map_zmod_ne_zero_of_hasSimpleRootsMod (f : Polynomial ℤ) {p : ℕ}
    (hs : HasSimpleRootsMod f p) : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro hf
  have h := (hasSimpleRootsMod_iff f p).mp hs 0 (by simp only [hf, Polynomial.eval_zero])
  apply h
  rw [← Polynomial.derivative_map, hf, Polynomial.derivative_zero, Polynomial.eval_zero]

/-- A separable reduction has only simple roots. -/
theorem hasSimpleRootsMod_of_separable (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hf : (f.map (Int.castRingHom (ZMod p))).Separable) : HasSimpleRootsMod f p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [hasSimpleRootsMod_iff]
  intro x hx
  have h := hf.eval₂_derivative_ne_zero (RingHom.id (ZMod p)) (by simpa using hx)
  simpa only [Polynomial.eval₂_id, Polynomial.derivative_map] using h

/-- The uniqueness part of finite Hensel lifting: two roots modulo `p^k` which
agree modulo `p` agree modulo `p^k`, if the derivative is nonzero modulo `p`. -/
theorem prime_pow_dvd_sub_of_simple_root (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) {a b : ℤ} (ha : (p : ℤ) ^ k ∣ f.eval a)
    (hb : (p : ℤ) ^ k ∣ f.eval b) (hab : (p : ℤ) ∣ b - a)
    (hd : ¬ (p : ℤ) ∣ f.derivative.eval a) : (p : ℤ) ^ k ∣ b - a := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (b - a)
  have heq : (b - a) * (c * (b - a) + f.derivative.eval a) = f.eval b - f.eval a := by
    rw [add_sub_cancel] at hc
    linear_combination hc
  have hfactor : ¬ (p : ℤ) ∣ c * (b - a) + f.derivative.eval a := by
    intro h
    apply hd
    simpa only [add_sub_cancel_left] using dvd_sub h (dvd_mul_of_dvd_right hab c)
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right k hfactor
  rw [heq]
  exact dvd_sub hb ha

/-- Existence of one step of finite Hensel lifting, for any integer polynomial.
The exponent must be positive so that the quadratic remainder vanishes modulo
the next power. The new root agrees with the old one modulo `p^k`. -/
theorem exists_root_lift_succ (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    {k : ℕ} (hk : 0 < k) (a : ℤ) (ha : (p : ℤ) ^ k ∣ f.eval a)
    (hd : ¬ (p : ℤ) ∣ f.derivative.eval a) :
    ∃ b : ℤ, (p : ℤ) ^ (k + 1) ∣ f.eval b ∧ (p : ℤ) ^ k ∣ b - a := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := ha
  have hd' : ((f.derivative.eval a : ℤ) : ZMod p) ≠ 0 := by
    exact fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective
    (-(u : ZMod p) / ((f.derivative.eval a : ℤ) : ZMod p))
  have hcorr : (p : ℤ) ∣ f.derivative.eval a * t + u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ht]
    field_simp
    ring
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a ((p : ℤ) ^ k * t)
  refine ⟨a + (p : ℤ) ^ k * t, ?_, by simp⟩
  have hpterm : (p : ℤ) ∣ c * (p : ℤ) ^ k * t ^ 2 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') c) _
  have hsum := dvd_add hpterm hcorr
  rw [pow_succ, ← hc, hu]
  convert! mul_dvd_mul_left ((p : ℤ) ^ k) hsum using 1
  ring

/-- A simple root modulo a prime lifts to every positive prime power. -/
theorem exists_root_prime_pow (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    {a : ℤ} (ha : (p : ℤ) ∣ f.eval a) (hd : ¬ (p : ℤ) ∣ f.derivative.eval a)
    {k : ℕ} (hk : 0 < k) :
    ∃ b : ℤ, (p : ℤ) ^ k ∣ f.eval b ∧ (p : ℤ) ∣ b - a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k with
  | zero => exact ⟨a, by simpa, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, hba⟩ := ih
    have hdb : ¬ (p : ℤ) ∣ f.derivative.eval b := by
      intro hbad
      exact hd ((eval_modEq f.derivative (Int.modEq_iff_dvd.mpr hba)).dvd_iff.mpr hbad)
    obtain ⟨c, hc, hcb⟩ := exists_root_lift_succ f hp (Nat.succ_pos k) b hb hdb
    refine ⟨c, hc, ?_⟩
    have hbc := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans hcb
    convert! dvd_add hbc hba using 1
    ring

/-- Reduction from roots modulo `n` to roots modulo a divisor `m`. -/
def rootsModReduce (f : Polynomial ℤ) {m n : ℕ} (h : m ∣ n) :
    RootsMod f n → RootsMod f m := fun x =>
  ⟨ZMod.castHom h (ZMod m) x.val, by
    rw [← map_eval_int, x.property, map_zero]⟩

/-- Reduction of prime-power roots is injective when all roots modulo `p` are simple. -/
theorem rootsModReduce_injective (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hs : HasSimpleRootsMod f p) {k : ℕ} (hk : 0 < k) :
    Function.Injective (rootsModReduce f (dvd_pow_self p hk.ne')) := by
  intro x y hxy
  let a : ℤ := ZMod.cast x.val
  let b : ℤ := ZMod.cast y.val
  have ha : (p : ℤ) ^ k ∣ f.eval a := by
    simpa only [Nat.cast_pow] using
      (dvd_eval_iff_eval_map_zmod_eq_zero f (p ^ k) a).mpr
        (by simpa only [a, ZMod.intCast_zmod_cast] using x.property)
  have hb : (p : ℤ) ^ k ∣ f.eval b := by
    simpa only [Nat.cast_pow] using
      (dvd_eval_iff_eval_map_zmod_eq_zero f (p ^ k) b).mpr
        (by simpa only [b, ZMod.intCast_zmod_cast] using y.property)
  have hab : (p : ℤ) ∣ b - a := by
    apply Int.modEq_iff_dvd.mp
    apply (ZMod.intCast_eq_intCast_iff a b p).mp
    simpa only [rootsModReduce, ZMod.castHom_apply, a, b, ZMod.intCast_cast] using
      congrArg Subtype.val hxy
  have hpk := prime_pow_dvd_sub_of_simple_root f hp k ha hb hab
    (hs a ((dvd_pow_self _ hk.ne').trans ha))
  apply Subtype.ext
  have h := (ZMod.intCast_eq_intCast_iff a b (p ^ k)).mpr
    (Int.modEq_iff_dvd.mpr (by simpa only [Nat.cast_pow] using hpk))
  simpa only [a, b, ZMod.intCast_zmod_cast] using h

/-- Reduction of prime-power roots is surjective when all roots modulo `p` are simple. -/
theorem rootsModReduce_surjective (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hs : HasSimpleRootsMod f p) {k : ℕ} (hk : 0 < k) :
    Function.Surjective (rootsModReduce f (dvd_pow_self p hk.ne')) := by
  intro x
  let a : ℤ := ZMod.cast x.val
  have ha : (p : ℤ) ∣ f.eval a :=
    (dvd_eval_iff_eval_map_zmod_eq_zero f p a).mpr
      (by simpa only [a, ZMod.intCast_zmod_cast] using x.property)
  obtain ⟨b, hb, hba⟩ := exists_root_prime_pow f hp ha (hs a ha) hk
  refine ⟨⟨(b : ZMod (p ^ k)),
    (dvd_eval_iff_eval_map_zmod_eq_zero f (p ^ k) b).mp
      (by simpa only [Nat.cast_pow] using hb)⟩, ?_⟩
  apply Subtype.ext
  change ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (b : ZMod (p ^ k)) = x.val
  rw [map_intCast]
  have h := (ZMod.intCast_eq_intCast_iff a b p).mpr (Int.modEq_iff_dvd.mpr hba)
  simpa only [a, ZMod.intCast_zmod_cast] using h.symm

/-- The finite Hensel equivalence, reducing each prime-power root modulo `p`. -/
noncomputable def rootsModPrimePowEquiv (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hs : HasSimpleRootsMod f p) {k : ℕ} (hk : 0 < k) :
    RootsMod f (p ^ k) ≃ RootsMod f p :=
  Equiv.ofBijective (rootsModReduce f (dvd_pow_self p hk.ne'))
    ⟨rootsModReduce_injective f hp hs hk, rootsModReduce_surjective f hp hs hk⟩

/-- All positive prime powers have the same root count if every root modulo `p`
is simple. This asserts equality, not just a bound. -/
theorem rootCount_prime_pow_eq (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hs : HasSimpleRootsMod f p) {k : ℕ} (hk : 0 < k) :
    rootCount f (p ^ k) = rootCount f p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [rootCount_eq_card_rootsMod, rootCount_eq_card_rootsMod]
  exact Fintype.card_congr (rootsModPrimePowEquiv f hp hs hk)

/-- The degree bound at all positive prime powers with simple roots.
Neither monicity nor primitivity is required. -/
theorem rootCount_prime_pow_le_natDegree (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hs : HasSimpleRootsMod f p) {k : ℕ} (hk : 0 < k) :
    rootCount f (p ^ k) ≤ f.natDegree := by
  rw [rootCount_prime_pow_eq f hp hs hk]
  exact rootCount_prime_le_natDegree f hp (map_zmod_ne_zero_of_hasSimpleRootsMod f hs)

/-- A separable reduction gives a uniform degree bound at every positive prime power. -/
theorem rootCount_prime_pow_le_natDegree_of_separable (f : Polynomial ℤ)
    {p : ℕ} (hp : p.Prime) (hf : (f.map (Int.castRingHom (ZMod p))).Separable)
    {k : ℕ} (hk : 0 < k) : rootCount f (p ^ k) ≤ f.natDegree := by
  exact rootCount_prime_pow_le_natDegree f hp (hasSimpleRootsMod_of_separable f hp hf) hk

/-- A nonzero resultant modulo `p` rules out a common root of `f` and `f'`.
The degree restriction avoids the degenerate resultant of two constants. -/
theorem hasSimpleRootsMod_of_not_dvd_resultant (f : Polynomial ℤ) (p : ℕ)
    (hf : 0 < f.natDegree)
    (hr : ¬ (p : ℤ) ∣ f.resultant f.derivative f.natDegree (f.natDegree - 1)) :
    HasSimpleRootsMod f p := by
  obtain ⟨u, v, _, _, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl f.natDegree_derivative_le (Or.inl hf.ne')
  intro a ha hda
  apply hr
  have heval := congrArg (Polynomial.eval a) huv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at heval
  rw [← heval]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hda _)

/-- A sufficient good-modulus criterion, valid for arbitrary integer polynomials.
It excludes divisors of the leading coefficient as well as of the discriminant;
thus it does not silently assume that the degree survives reduction. Constants
are covered too. -/
theorem hasSimpleRootsMod_of_not_dvd_leadingCoeff_mul_discr (f : Polynomial ℤ) (p : ℕ)
    (hgood : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) : HasSimpleRootsMod f p := by
  by_cases hdeg : f.natDegree = 0
  · intro a ha _
    apply hgood
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at ha ⊢
    simpa only [Polynomial.eval_C, Polynomial.leadingCoeff_C, Polynomial.discr_C, mul_one]
      using ha
  · apply hasSimpleRootsMod_of_not_dvd_resultant f p (Nat.pos_of_ne_zero hdeg)
    rw [Polynomial.resultant_deriv
      (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)), mul_assoc]
    exact fun h => hgood ((IsUnit.pow _ (isUnit_neg_one : IsUnit (-1 : ℤ))).dvd_mul_left.mp h)

/-- Good primes have a constant root count along their positive powers. The
explicit excluded integer is `leadingCoeff * discr`; no irreducibility is needed. -/
theorem rootCount_prime_pow_eq_of_not_dvd_leadingCoeff_mul_discr (f : Polynomial ℤ)
    {p : ℕ} (hp : p.Prime) (hgood : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr)
    {k : ℕ} (hk : 0 < k) : rootCount f (p ^ k) = rootCount f p :=
  rootCount_prime_pow_eq f hp
    (hasSimpleRootsMod_of_not_dvd_leadingCoeff_mul_discr f p hgood) hk

/-- The uniform prime-power degree bound outside the explicit leading-coefficient
and discriminant exceptional primes. -/
theorem rootCount_prime_pow_le_natDegree_of_not_dvd_leadingCoeff_mul_discr
    (f : Polynomial ℤ) {p : ℕ} (hp : p.Prime)
    (hgood : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) {k : ℕ} (hk : 0 < k) :
    rootCount f (p ^ k) ≤ f.natDegree :=
  rootCount_prime_pow_le_natDegree f hp
    (hasSimpleRootsMod_of_not_dvd_leadingCoeff_mul_discr f p hgood) hk

/-- For a monic polynomial, excluding divisors of the discriminant alone suffices. -/
theorem hasSimpleRootsMod_of_monic_of_not_dvd_discr (f : Polynomial ℤ) (hf : f.Monic)
    (p : ℕ) (hd : ¬ (p : ℤ) ∣ f.discr) : HasSimpleRootsMod f p :=
  hasSimpleRootsMod_of_not_dvd_leadingCoeff_mul_discr f p
    (by simpa only [hf.leadingCoeff, one_mul] using hd)

/-- Monic integer polynomials have at most their degree many roots modulo every
positive power of a prime not dividing the discriminant. -/
theorem rootCount_prime_pow_le_natDegree_of_monic_of_not_dvd_discr (f : Polynomial ℤ)
    (hf : f.Monic) {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ f.discr)
    {k : ℕ} (hk : 0 < k) : rootCount f (p ^ k) ≤ f.natDegree :=
  rootCount_prime_pow_le_natDegree f hp
    (hasSimpleRootsMod_of_monic_of_not_dvd_discr f hf p hd) hk

/-- Rational separability implies a nonzero integer discriminant. This also covers
constant polynomials, whose discriminant is `1` in Mathlib. -/
theorem discr_ne_zero_of_separable_rat (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : f.discr ≠ 0 := by
  by_cases hdeg : f.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.discr_C]
    exact one_ne_zero
  have hφ : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hr := Polynomial.resultant_ne_zero (f.map (Int.castRingHom ℚ))
    (f.map (Int.castRingHom ℚ)).derivative hf
  intro hd
  apply hr
  rw [Polynomial.derivative_map]
  simp only [Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.natDegree_derivative]
  rw [Polynomial.resultant_map_map, Polynomial.resultant_deriv
    (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)), hd, mul_zero, map_zero]

/-- Every irreducible integer polynomial has nonzero discriminant. The constant
case is separated before applying Gauss's lemma and characteristic-zero separability. -/
theorem discr_ne_zero_of_irreducible (f : Polynomial ℤ) (hf : Irreducible f) :
    f.discr ≠ 0 := by
  by_cases hdeg : f.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.discr_C]
    exact one_ne_zero
  apply discr_ne_zero_of_separable_rat
  exact ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hf.isPrimitive hdeg)).mp hf).separable

/-- The integer defining the exceptional primes is nonzero for an irreducible
polynomial; hence its prime divisors are an explicit finite exceptional set. -/
theorem leadingCoeff_mul_discr_ne_zero_of_irreducible (f : Polynomial ℤ)
    (hf : Irreducible f) : f.leadingCoeff * f.discr ≠ 0 :=
  mul_ne_zero (fun h => hf.ne_zero (Polynomial.leadingCoeff_eq_zero.mp h))
    (discr_ne_zero_of_irreducible f hf)

/-- For an irreducible integer polynomial, all positive prime powers outside
an explicit finite set have at most the degree many roots. This is a local
arithmetic bound, not a root-mean theorem. -/
theorem rootCount_prime_pow_le_natDegree_outside_finite_set (f : Polynomial ℤ)
    (hf : Irreducible f) {p : ℕ} (hp : p.Prime)
    (hgood : p ∉ (f.leadingCoeff * f.discr).natAbs.primeFactors)
    {k : ℕ} (hk : 0 < k) : rootCount f (p ^ k) ≤ f.natDegree := by
  apply rootCount_prime_pow_le_natDegree_of_not_dvd_leadingCoeff_mul_discr f hp _ hk
  intro hdiv
  apply hgood
  exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hdiv,
    fun hz => leadingCoeff_mul_discr_ne_zero_of_irreducible f hf (Int.natAbs_eq_zero.mp hz)⟩

end Erdos975.RootArithmetic
