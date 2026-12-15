import Submission.ExploreAP

/-!
# A step-modulus power-residue obstruction

A hypothetical primitive progression with coprime length and exponent has
its start in the exponent's power-residue class modulo the step. This gives
an unconditional family of exclusions, but does not settle Erdős 672.
-/

open scoped BigOperators
namespace Erdos672StepRoot

/-- Coprime exponents extract a power root in any commutative group. -/
theorem coprime_power_root {G : Type*} [CommGroup G] (x y : G) (k l : ℕ)
    (hkl : k.Coprime l) (hxy : x^k=y^l) : ∃ z : G, z^l=x := by
  let a : ℤ := k.gcdA l
  let b : ℤ := k.gcdB l
  have hab : (k : ℤ)*a+(l : ℤ)*b=1 := by
    have h := Nat.gcd_eq_gcd_ab k l
    rw [hkl.gcd_eq_one] at h
    exact h.symm
  refine ⟨y^a*x^b, ?_⟩
  calc
    (y^a*x^b)^l = (y^l)^a * (x^l)^b := by
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      rw [mul_comm a (l : ℤ), mul_comm b (l : ℤ)]
      simp only [zpow_mul, zpow_natCast]
    _ = (x^k)^a*(x^l)^b := by rw [← hxy]
    _ = x^((k : ℤ)*a+(l : ℤ)*b) := by
      rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = x := by rw [hab]; simp


/-- Without coprimality of the exponents, their gcd power has an `l`th root. -/
theorem gcd_power_root {G : Type*} [CommGroup G] (x y : G) (k l : ℕ)
    (hxy : x^k=y^l) : ∃ z : G, z^l=x^(k.gcd l) := by
  let a : ℤ := k.gcdA l
  let b : ℤ := k.gcdB l
  have hab : (k : ℤ)*a+(l : ℤ)*b=(k.gcd l : ℕ) := (Nat.gcd_eq_gcd_ab k l).symm
  refine ⟨y^a*x^b, ?_⟩
  calc
    (y^a*x^b)^l = (y^l)^a * (x^l)^b := by
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      rw [mul_comm a (l : ℤ), mul_comm b (l : ℤ)]
      simp only [zpow_mul, zpow_natCast]
    _ = (x^k)^a*(x^l)^b := by rw [← hxy]
    _ = x^((k : ℤ)*a+(l : ℤ)*b) := by
      rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = x^(k.gcd l) := by rw [hab, zpow_natCast]

/-- For arbitrary length and positive exponent, the gcd power of the start
must be an `l`th power modulo the step. -/
theorem gcd_power_is_power_mod_step {k l n d q : ℕ} (hd : 0 < d) (hl : 0 < l)
    (hcop : n.Coprime d)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ∃ r : ℕ, r^l ≡ n^(k.gcd l) [MOD d] := by
  letI : NeZero d := ⟨by omega⟩
  have hPd : (∏ i ∈ Finset.range k, (n+i*d)).Coprime d := by
    apply Nat.Coprime.prod_left
    intro i hi
    exact (Nat.coprime_add_mul_right_left n d i).mpr hcop
  have hqpow : (q^l).Coprime d := by rw [← hp]; exact hPd
  have hqcop : q.Coprime d := (Nat.coprime_pow_left_iff hl q d).mp hqpow
  have hxy : ((n : ZMod d)^k) = (q : ZMod d)^l := by
    have h := congrArg (fun x : ℕ => (x : ZMod d)) hp
    simpa only [Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, add_zero, Finset.prod_const, Finset.card_range] using h
  let x : (ZMod d)ˣ := ZMod.unitOfCoprime n hcop
  let y : (ZMod d)ˣ := ZMod.unitOfCoprime q hqcop
  have hunit : x^k=y^l := by
    apply Units.ext
    simpa [x,y] using hxy
  obtain ⟨z,hz⟩ := gcd_power_root x y k l hunit
  refine ⟨(z : ZMod d).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ((z : ZMod d).val^l) (n^(k.gcd l)) d).mp
  have hc := congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) hz
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, x,
    ZMod.coe_unitOfCoprime] using hc

/-- A nonresidue for the gcd power at any divisor of the step excludes an
`l`th-power product, for arbitrary length and positive exponent. -/
theorem range_ne_power_of_gcd_nonresidue {k l n d m : ℕ}
    (hd : 0 < d) (hl : 0 < l) (hcop : n.Coprime d) (hmd : m ∣ d)
    (hno : ∀ r : ℕ, ¬ r^l ≡ n^(k.gcd l) [MOD m]) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  intro hp
  obtain ⟨r,hr⟩ := gcd_power_is_power_mod_step hd hl hcop hp
  exact hno r (hr.of_dvd hmd)

/-- When length and exponent are coprime, an exact primitive power product
forces the start to be an `l`th power modulo the step. -/
theorem start_is_power_mod_step {k l n d q : ℕ} (hd : 0 < d) (hl : 0 < l)
    (hcop : n.Coprime d) (hkl : k.Coprime l)
    (hp : (∏ i ∈ Finset.range k, (n+i*d)) = q^l) :
    ∃ r : ℕ, r^l ≡ n [MOD d] := by
  letI : NeZero d := ⟨by omega⟩
  have hPd : (∏ i ∈ Finset.range k, (n+i*d)).Coprime d := by
    apply Nat.Coprime.prod_left
    intro i hi
    exact (Nat.coprime_add_mul_right_left n d i).mpr hcop
  have hqpow : (q^l).Coprime d := by rw [← hp]; exact hPd
  have hqcop : q.Coprime d := (Nat.coprime_pow_left_iff hl q d).mp hqpow
  have hxy : ((n : ZMod d)^k) = (q : ZMod d)^l := by
    have h := congrArg (fun x : ℕ => (x : ZMod d)) hp
    simpa only [Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      mul_zero, add_zero, Finset.prod_const, Finset.card_range] using h
  let x : (ZMod d)ˣ := ZMod.unitOfCoprime n hcop
  let y : (ZMod d)ˣ := ZMod.unitOfCoprime q hqcop
  have hunit : x^k=y^l := by
    apply Units.ext
    simpa [x,y] using hxy
  obtain ⟨z,hz⟩ := coprime_power_root x y k l hkl hunit
  refine ⟨(z : ZMod d).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ((z : ZMod d).val^l) n d).mp
  have hc := congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) hz
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, x,
    ZMod.coe_unitOfCoprime] using hc

/-- If the start is not an `l`th power modulo the step, the progression
product cannot be an `l`th power. -/
theorem range_ne_power_of_start_nonresidue {k l n d : ℕ}
    (hd : 0 < d) (hl : 0 < l) (hcop : n.Coprime d) (hkl : k.Coprime l)
    (hno : ∀ r : ℕ, ¬ r^l ≡ n [MOD d]) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  intro hp
  obtain ⟨r,hr⟩ := start_is_power_mod_step hd hl hcop hkl hp
  exact hno r hr


/-- It suffices to detect a nonresidue modulo any divisor of the step. -/
theorem range_ne_power_of_nonresidue_mod_divisor {k l n d m : ℕ}
    (hd : 0 < d) (hl : 0 < l) (hcop : n.Coprime d) (hkl : k.Coprime l)
    (hmd : m ∣ d) (hno : ∀ r : ℕ, ¬ r^l ≡ n [MOD m]) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^l := by
  apply range_ne_power_of_start_nonresidue hd hl hcop hkl _ q
  intro r hr
  exact hno r (hr.of_dvd hmd)

/-- `2` is not an eleventh-power residue modulo `23`.  This gives an
unbounded odd-exponent family, including the first unverified lengths. -/
theorem no_eleventh_power_with_step_divisible_23 {k n d : ℕ}
    (hd : 0 < d) (hcop : n.Coprime d) (hkl : k.Coprime 11)
    (h23 : 23 ∣ d) (hn : n%23=2) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ q^11 := by
  apply range_ne_power_of_nonresidue_mod_divisor hd (by decide : 0<11) hcop hkl h23 _ q
  intro r hr
  have hnmod : n ≡ 2 [MOD 23] := by
    change n%23 = 2%23
    simpa using hn
  have hrmod : r^11 ≡ 2 [MOD 23] := hr.trans hnmod
  have hc := (ZMod.natCast_eq_natCast_iff (r^11) 2 23).mpr hrmod
  have hz : ((r : ZMod 23)^11) = 2 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc
  have hno : ∀ z : ZMod 23, z^11 ≠ 2 := by decide
  exact hno (r : ZMod 23) hz

/-- A concrete application at length 35 and exponent 11. -/
theorem no_35_term_eleventh_power_with_step_23 (q : ℕ) :
    (∏ i ∈ Finset.range 35, (2+i*23)) ≠ q^11 := by
  exact no_eleventh_power_with_step_divisible_23 (by decide) (by decide)
    (by decide) (by decide) (by decide) q

/-- The same obstruction for the specification's finite-set AP. -/
theorem finset_ne_power_of_start_nonresidue {s : Finset ℕ} {k l n d : ℕ}
    (hd : 0 < d) (hl : 0 < l) (hcop : n.Coprime d) (hkl : k.Coprime l)
    (hno : ∀ r : ℕ, ¬ r^l ≡ n [MOD d])
    (hap : Set.IsAPOfLengthWith (s : Set ℕ) k n d) (q : ℕ) :
    (∏ i ∈ s, i) ≠ q^l := by
  have heq : s = ExploreAP.ap k n d := ((ExploreAP.ap_spec_iff s k n d).mp hap).2
  rw [heq, ExploreAP.ap_prod k n d hd]
  exact range_ne_power_of_start_nonresidue hd hl hcop hkl hno q

#print axioms coprime_power_root
#print axioms gcd_power_root
#print axioms gcd_power_is_power_mod_step
#print axioms range_ne_power_of_gcd_nonresidue
#print axioms start_is_power_mod_step
#print axioms range_ne_power_of_start_nonresidue
#print axioms range_ne_power_of_nonresidue_mod_divisor
#print axioms no_eleventh_power_with_step_divisible_23
#print axioms no_35_term_eleventh_power_with_step_23
#print axioms finset_ne_power_of_start_nonresidue
end Erdos672StepRoot
