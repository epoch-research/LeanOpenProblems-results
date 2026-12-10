import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Fourth-power congruences on unit classes

We count natural representatives in `[0,k)` of `m^4 ≡ n^4 [MOD k]`, for
`n` coprime to `k`. At an odd prime power the unit group is cyclic. At a
power of two we use the order of `5` to bound the fourth-power kernel by `8`.

The main bounds are `rootCount_le_primeFactors` (`2 * 4 ^ ω(k)`),
`rootCount_le_divisors` (`τ(k)^3`), and `rootCount_subpower` (uniform in `n`).
`card_Icc_le` counts hits in `[0,Y]` at the cost of `1 + Y / k` per root.
-/

namespace E773.AxisGcd.Fourth

open Finset

/-- The solutions in the standard complete residue system. -/
def residues (k n : ℕ) : Finset ℕ :=
  (range k).filter (fun m => m^4 ≡ n^4 [MOD k])

/-- Number of roots in one complete residue system. -/
def rootCount (k n : ℕ) : ℕ := (residues k n).card

@[simp] theorem mem_residues {m k n : ℕ} :
    m ∈ residues k n ↔ m < k ∧ m^4 ≡ n^4 [MOD k] := by
  simp only [residues, mem_filter, mem_range]

theorem rootCount_le_modulus (k n : ℕ) : rootCount k n ≤ k := by
  simpa [rootCount, residues] using
    (card_filter_le (range k) (fun m => m^4 ≡ n^4 [MOD k]))

private abbrev fourthHom (k : ℕ) : (ZMod k)ˣ →* (ZMod k)ˣ := powMonoidHom 4

/-- Divide each solution by the unit `n` to inject it into the fourth-power kernel. -/
private theorem le_kernel {k n : ℕ} [NeZero k] (hn : n.Coprime k) :
    rootCount k n ≤ Nat.card (fourthHom k).ker := by
  let S := residues k n
  have hm (m : S) := (mem_residues.mp m.property).2
  have hc (m : S) : m.val.Coprime k :=
    (Nat.coprime_pow_left_iff (by decide : 0 < 4) _ _).mp
      ((hm m).gcd_eq.trans (hn.pow_left 4).gcd_eq_one)
  let f (m : S) : (fourthHom k).ker :=
    ⟨ZMod.unitOfCoprime m.val (hc m) / ZMod.unitOfCoprime n hn, by
      apply MonoidHom.mem_ker.mpr
      rw [fourthHom, powMonoidHom_apply, div_pow, div_eq_one]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff ..).2 (hm m)⟩
  have hf : Function.Injective f := by
    intro x y h
    have he : ZMod.unitOfCoprime x.val (hc x) = ZMod.unitOfCoprime y.val (hc y) :=
      div_left_inj.mp (congrArg Subtype.val h)
    have hxy : (x.val : ZMod k) = (y.val : ZMod k) := congrArg Units.val he
    apply Subtype.ext
    exact ((ZMod.natCast_eq_natCast_iff ..).1 hxy).eq_of_lt_of_lt
      (mem_residues.mp x.property).1 (mem_residues.mp y.property).1
  simpa only [Nat.card_eq_finsetCard, S, rootCount] using Nat.card_le_card_of_injective f hf

/-- Uniform in the exponent: for an odd prime-power modulus there are at most four roots. -/
theorem rootCount_odd_prime_pow {p e n : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hn : n.Coprime (p^e)) : rootCount (p^e) n ≤ 4 := by
  let : NeZero (p^e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let := ZMod.isCyclic_units_of_prime_pow p hp hp₂ e
  refine (le_kernel hn).trans ?_
  rw [fourthHom, IsCyclic.card_powMonoidHom_ker]
  exact Nat.gcd_le_right _ (by decide)

/-- At a power of two there are at most eight roots. For modulus `2^(d+4)`,
`5^4` generates a subgroup of order `2^d` in the fourth-power image. -/
theorem rootCount_two_pow (e n : ℕ) (hn : n.Coprime (2^e)) : rootCount (2^e) n ≤ 8 := by
  by_cases he : e < 4
  · refine (rootCount_le_modulus ..).trans ?_
    interval_cases e <;> decide
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 4 := ⟨e - 4, by omega⟩
  let k := 2^(d+4)
  let φ := fourthHom k
  let u : (ZMod k)ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right _)
  have hu : orderOf u = 2^d * 4 := calc
    orderOf u = orderOf (5 : ZMod k) := (orderOf_units (y := u)).symm
    _ = 2^(d+2) := ZMod.orderOf_five (d+2)
    _ = 2^d * 4 := by rw [pow_add]; rfl
  have hu' : orderOf (u^4) = 2^d := by
    rw [orderOf_pow_of_dvd (x := u) (by decide : 4 ≠ 0) (by rw [hu]; exact dvd_mul_left ..), hu]
    exact Nat.mul_div_cancel _ (by decide)
  have hr : 2^d ≤ Nat.card φ.range := calc
    2^d = orderOf (u^4) := hu'.symm
    _ = orderOf (φ.rangeRestrict u) := Subgroup.orderOf_coe (φ.rangeRestrict u)
    _ ≤ _ := orderOf_le_card
  have hcard : Nat.card (ZMod k)ˣ = 8 * 2^d := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
    simp [pow_add, mul_comm]
  apply (le_kernel hn).trans
  apply Nat.le_of_mul_le_mul_right (c := 2^d) _ (by positivity)
  calc
    Nat.card φ.ker * 2^d ≤ Nat.card φ.ker * Nat.card φ.range := Nat.mul_le_mul_left _ hr
    _ = Nat.card (ZMod k)ˣ := by rw [← Subgroup.index_ker, Subgroup.card_mul_index]
    _ = 8 * 2^d := hcard

/-- The CRT map into the two residue sets is injective for coprime moduli. -/
theorem rootCount_mul_le {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    rootCount (a*b) n ≤ rootCount a n * rootCount b n := by
  unfold rootCount
  rw [← card_product]
  apply card_le_card_of_injOn (fun x : ℕ => (x % a, x % b))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hab).2 (mem_residues.mp hx).2
    exact mem_product.mpr ⟨mem_residues.mpr ⟨Nat.mod_lt _ ha, ((Nat.mod_modEq x a).pow 4).trans h₁⟩,
      mem_residues.mpr ⟨Nat.mod_lt _ hb, ((Nat.mod_modEq x b).pow 4).trans h₂⟩⟩
  · intro x hx y hy hxy
    have h : x ≡ y [MOD (a*b)] := (Nat.modEq_and_modEq_iff_modEq_mul hab).1
      ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩
    exact h.eq_of_lt_of_lt (mem_residues.mp hx).1 (mem_residues.mp hy).1

/-- Product of the local bounds; the exceptional factor `8` occurs at most once. -/
theorem rootCount_le_prod {k n : ℕ} (hk : 0 < k) (hn : n.Coprime k) :
    rootCount k n ≤ ∏ p ∈ k.primeFactors, (if p = 2 then 8 else 4) := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    rw [Nat.primeFactors_prime_pow he.ne' hp, prod_singleton]
    split_ifs with h
    · subst p; exact rootCount_two_pow e n hn
    · exact rootCount_odd_prime_pow hp h hn
  | zero => omega
  | one => simpa using rootCount_le_modulus 1 n
  | coprime a b ha hb hab iha ihb =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    have ⟨hna,hnb⟩ := Nat.coprime_mul_iff_right.mp hn
    rw [Nat.primeFactors_mul ha'.ne' hb'.ne', prod_union hab.disjoint_primeFactors]
    exact (rootCount_mul_le ha' hb' hab).trans (Nat.mul_le_mul (iha ha' hna) (ihb hb' hnb))

/-- In particular there are at most `2 * 4 ^ ω(k)` roots. -/
theorem rootCount_le_primeFactors {k n : ℕ} (hk : 0 < k) (hn : n.Coprime k) :
    rootCount k n ≤ 2 * 4 ^ k.primeFactors.card := by
  refine (rootCount_le_prod hk hn).trans ?_
  have h (p : ℕ) : (if p = 2 then 8 else 4 : ℕ) = (if p = 2 then 2 else 1) * 4 := by
    split <;> rfl
  simp_rw [h]
  rw [prod_mul_distrib, prod_const, prod_ite_eq']
  apply Nat.mul_le_mul_right
  split <;> decide

/-- A divisor-function bound with no implicit constant. -/
theorem rootCount_le_divisors {k n : ℕ} (hk : 0 < k) (hn : n.Coprime k) :
    rootCount k n ≤ k.divisors.card ^ 3 := by
  refine (rootCount_le_prod hk hn).trans ?_
  rw [Nat.card_divisors hk.ne', ← prod_pow]
  apply prod_le_prod'
  intro p hpk
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpk
  have he := hp.factorization_pos_of_dvd hk.ne' hd
  calc
    (if p = 2 then 8 else 4 : ℕ) ≤ 8 := by split <;> decide
    _ = 2^3 := rfl
    _ ≤ (k.factorization p + 1)^3 := Nat.pow_le_pow_left (by omega) _

/-- A modulus fiber contains at most `1 + Y / k` numbers in `[0,Y]`:
inject into (quotient, allowed remainder). -/
theorem card_le_mod_fibers {k Y : ℕ} {B R : Finset ℕ} (hY : ∀ m ∈ B, m ≤ Y)
    (hR : ∀ m ∈ B, m % k ∈ R) : B.card ≤ (1 + Y/k) * R.card := by
  calc
    B.card ≤ ((range (1 + Y/k)) ×ˢ R).card := by
      apply card_le_card_of_injOn (fun m : ℕ => (m/k, m%k))
      · intro m hm
        have h := Nat.div_le_div_right (c := k) (hY m hm)
        exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), hR m hm⟩
      · intro x _ y _ h
        have hq : x/k = y/k := congrArg Prod.fst h
        have hr : x%k = y%k := congrArg Prod.snd h
        calc
          x = x % k + k * (x / k) := (Nat.mod_add_div ..).symm
          _ = y % k + k * (y / k) := by rw [hq, hr]
          _ = y := Nat.mod_add_div ..
    _ = (1 + Y/k) * R.card := by rw [card_product, card_range]

/-- Interval version, with natural division and the inclusive endpoints. No coprimality needed. -/
theorem card_Icc_le (k n Y : ℕ) (hk : 0 < k) :
    ((Icc 0 Y).filter (fun m => m^4 ≡ n^4 [MOD k])).card ≤ (1 + Y/k) * rootCount k n := by
  apply card_le_mod_fibers (R := residues k n)
  · exact fun m hm => (mem_Icc.mp (mem_filter.mp hm).1).2
  · intro m hm
    exact mem_residues.mpr ⟨Nat.mod_lt _ hk, ((Nat.mod_modEq m k).pow 4).trans (mem_filter.mp hm).2⟩

/-- Genuine uniform subpower bound. For `p` above a threshold depending only on `ε`,
`4 ≤ p^ε`; small prime divisors cost one bounded factor each. -/
theorem rootCount_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n : ℕ}, 0 < k → n.Coprime k →
      (rootCount k n : ℝ) ≤ C * (k : ℝ)^ε := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ p : ℕ, T ≤ p → 4 ≤ (p : ℝ)^ε :=
    Filter.eventually_atTop.mp (((tendsto_rpow_atTop hε).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4)
  refine ⟨2 * 4^T, by positivity, ?_⟩
  intro k n hk hn
  let w (p : ℕ) : ℝ := if p < T then 4 else 1
  have hw (p : ℕ) (hp : p ∈ k.primeFactors) : 4 ≤ w p * (p : ℝ)^ε := by
    by_cases h : p < T
    · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      simpa [w, h] using le_mul_of_one_le_right (a := (4:ℝ)) (by norm_num) (Real.one_le_rpow hp' hε.le)
    · simpa [w, h] using hT p (by omega)
  have hsmall : (∏ p ∈ k.primeFactors, w p) ≤ (4:ℝ)^T := by
    dsimp [w]
    rw [← prod_filter (fun p => p < T) (fun _ => (4 : ℝ)), prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa only [card_range] using card_le_card (show k.primeFactors.filter (· < T) ⊆ range T from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have hrad : (∏ p ∈ k.primeFactors, (p : ℝ)) ≤ k := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
  calc
    (rootCount k n : ℝ) ≤ 2 * 4 ^ k.primeFactors.card := by exact_mod_cast rootCount_le_primeFactors hk hn
    _ = 2 * ∏ _p ∈ k.primeFactors, (4:ℝ) := by rw [prod_const]
    _ ≤ 2 * ∏ p ∈ k.primeFactors, (w p * (p:ℝ)^ε) :=
      mul_le_mul_of_nonneg_left (prod_le_prod (by intros; norm_num) hw) (by norm_num)
    _ = 2 * ((∏ p ∈ k.primeFactors, w p) * (∏ p ∈ k.primeFactors, (p:ℝ))^ε) := by
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (by intros; positivity)]
    _ ≤ 2 * ((4:ℝ)^T * (k:ℝ)^ε) := by
      gcongr
    _ = _ := (mul_assoc ..).symm

/-- Coefficient-one version for all sufficiently large moduli, simultaneously for all unit classes. -/
theorem eventually_rootCount_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ n : ℕ, n.Coprime k → (rootCount k n : ℝ) ≤ (k : ℝ)^ε := by
  have hh := half_pos hε
  obtain ⟨C, _, hc⟩ := rootCount_subpower (ε/2) hh
  have hlarge := ((tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C
  filter_upwards [Filter.eventually_ge_atTop 1, hlarge] with k hk hC
  intro n hn
  have hk' : 0 < k := hk
  calc
    (rootCount k n : ℝ) ≤ C * (k : ℝ)^(ε/2) := hc hk' hn
    _ ≤ (k : ℝ)^(ε/2) * (k : ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [← Real.rpow_add (Nat.cast_pos.mpr hk'), add_halves]

/-- The interval estimate with a single constant uniform in `k`, `n` and `Y`.
Here, unlike in `card_Icc_le`, division on the right is real division. -/
theorem card_Icc_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k n Y : ℕ}, 0 < k → n.Coprime k →
      (((Icc 0 Y).filter (fun m => m^4 ≡ n^4 [MOD k])).card : ℝ) ≤
        (1 + (Y:ℝ)/k) * (C * (k:ℝ)^ε) := by
  obtain ⟨C, hC, hc⟩ := rootCount_subpower ε hε
  refine ⟨C, hC, ?_⟩
  intro k n Y hk hn
  calc
    _ ≤ (1 + ((Y/k : ℕ) : ℝ)) * (rootCount k n : ℝ) := by exact_mod_cast card_Icc_le k n Y hk
    _ ≤ _ := mul_le_mul (add_le_add_right (Nat.cast_div_le (α := ℝ)) 1) (hc hk hn)
      (by positivity) (by positivity)

end E773.AxisGcd.Fourth
