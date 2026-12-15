import Submission.Erdos672StepRoot

/-!
# A second-order midpoint power-residue obstruction

For odd length, the full product agrees with the middle term raised to the
length modulo the square of the step. This gives partial exclusions only.
-/

namespace Erdos672MidpointRoot
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem prod_one_add_sq_zero {ι R : Type*} [CommRing R] (s : Finset ι)
    (t : R) (ht : t*t=0) (f : ι → R) :
    (∏ i ∈ s, (1+f i*t)) = 1 + (∑ i ∈ s, f i)*t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    calc
      (1+f a*t)*(1+(∑ i ∈ s, f i)*t) =
          1+(f a+∑ i ∈ s, f i)*t + f a*(∑ i ∈ s, f i)*(t*t) := by ring
      _ = 1+(f a+∑ i ∈ s, f i)*t := by rw [ht]; ring

theorem index_sum (m : ℕ) :
    (∑ i ∈ Finset.range (2*m+1), i) = (2*m+1)*m := by
  have h := Finset.sum_range_id_mul_two (2*m+1)
  have hsub : 2*m+1-1=2*m := by omega
  rw [hsub] at h
  nlinarith

theorem index_sum_ring {R : Type*} [CommRing R] (m : ℕ) :
    (∑ i ∈ Finset.range (2*m+1), ((i:R)-(m:R))) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ i ∈ Finset.range (2*m+1), (i:R)) = (((2*m+1)*m : ℕ) : R) := by
    rw [← Nat.cast_sum, index_sum]
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem midpoint_product (m n d : ℕ) (hd : 0<d) (hcop : n.Coprime d) :
    (∏ i ∈ Finset.range (2*m+1), ((n+i*d : ℕ) : ZMod (d^2))) =
      ((n+m*d : ℕ) : ZMod (d^2))^(2*m+1) := by
  letI : NeZero (d^2) := ⟨by positivity⟩
  let R := ZMod (d^2)
  have hc : (n+m*d).Coprime (d^2) :=
    ((Nat.coprime_add_mul_right_left n d m).mpr hcop).pow_right 2
  let u : Rˣ := ZMod.unitOfCoprime (n+m*d) hc
  let c : R := u
  let t : R := (d:R) * ((u⁻¹ : Rˣ):R)
  have hdu : (d:R)*(d:R)=0 := by
    have h := ZMod.natCast_self (d^2)
    simpa [R,pow_two, Nat.cast_mul] using h
  have htu : t*t=0 := by
    dsimp [t]
    calc
      ((d:R)*((u⁻¹ : Rˣ):R))*((d:R)*((u⁻¹ : Rˣ):R)) =
          ((d:R)*(d:R))*(((u⁻¹ : Rˣ):R)*((u⁻¹ : Rˣ):R)) := by ring
      _ = 0 := by rw [hdu]; ring
  have hnorm : c*t=(d:R) := by
    dsimp [c,t]
    calc
      (u:R)*((d:R)*((u⁻¹ : Rˣ):R)) = (d:R)*((u:R)*((u⁻¹ : Rˣ):R)) := by ring
      _ = (d:R) := by rw [Units.mul_inv]; ring
  have hcval : c=((n+m*d : ℕ):R) := by
    dsimp [c,u]
  have hfac (i : ℕ) : ((n+i*d : ℕ):R) = c*(1+((i:R)-(m:R))*t) := by
    calc
      ((n+i*d : ℕ):R) = c+((i:R)-(m:R))*(d:R) := by rw [hcval]; dsimp [R]; push_cast; ring
      _ = c+((i:R)-(m:R))*(c*t) := by rw [hnorm]
      _ = c*(1+((i:R)-(m:R))*t) := by ring
  have hp : (∏ i ∈ Finset.range (2*m+1), ((n+i*d : ℕ):R)) =
      ∏ i ∈ Finset.range (2*m+1), c*(1+((i:R)-(m:R))*t) := by
    apply Finset.prod_congr rfl
    intro i _
    exact hfac i
  rw [hp, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_range]
  rw [prod_one_add_sq_zero _ _ htu, index_sum_ring]
  simp only [zero_mul, add_zero, mul_one]
  rw [hcval]

/-- For odd length coprime to `l`, the middle term is an `l`th power
modulo the **square** of the step. -/
theorem midpoint_is_power_mod_step_square {m l n d q : ℕ} (hd : 0 < d) (hl : 0 < l)
    (hcop : n.Coprime d) (hkl : (2*m+1).Coprime l)
    (hp : (∏ i ∈ Finset.range (2*m+1), (n+i*d)) = q^l) :
    ∃ r : ℕ, r^l ≡ n+m*d [MOD d^2] := by
  letI : NeZero (d^2) := ⟨by positivity⟩
  let R := ZMod (d^2)
  have hc : (n+m*d).Coprime (d^2) :=
    ((Nat.coprime_add_mul_right_left n d m).mpr hcop).pow_right 2
  have hPd : (∏ i ∈ Finset.range (2*m+1), (n+i*d)).Coprime d := by
    apply Nat.Coprime.prod_left
    intro i hi
    exact (Nat.coprime_add_mul_right_left n d i).mpr hcop
  have hPd2 := hPd.pow_right 2
  have hqpow : (q^l).Coprime (d^2) := by rw [← hp]; exact hPd2
  have hqcop : q.Coprime (d^2) := (Nat.coprime_pow_left_iff hl q (d^2)).mp hqpow
  have hxy : (((n+m*d : ℕ) : R)^(2*m+1)) = (q : R)^l := by
    have h := congrArg (fun x : ℕ => (x : R)) hp
    have hprod : (∏ i ∈ Finset.range (2*m+1), ((n+i*d : ℕ) : R)) = (q : R)^l := by
      calc
        (∏ i ∈ Finset.range (2*m+1), ((n+i*d : ℕ) : R)) =
            ((∏ i ∈ Finset.range (2*m+1), (n+i*d) : ℕ) : R) :=
          (Nat.cast_prod (fun i : ℕ => n+i*d) _).symm
        _ = (q : R)^l := by simpa only [Nat.cast_pow] using h
    exact (midpoint_product m n d hd hcop).symm.trans hprod
  let x : Rˣ := ZMod.unitOfCoprime (n+m*d) hc
  let y : Rˣ := ZMod.unitOfCoprime q hqcop
  have hunit : x^(2*m+1)=y^l := by
    apply Units.ext
    change ((n+m*d : ℕ) : R)^(2*m+1) = (q : R)^l
    exact hxy
  obtain ⟨z,hz⟩ := Erdos672StepRoot.coprime_power_root x y (2*m+1) l hkl hunit
  refine ⟨(z : R).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ((z : R).val^l) (n+m*d) (d^2)).mp
  have h := congrArg (fun w : Rˣ => (w : R)) hz
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, x,
    ZMod.coe_unitOfCoprime] using h

/-- For arbitrary odd length and positive exponent, the gcd power of the middle term is an exponent-power modulo the squared step. -/
theorem midpoint_gcd_power_mod_step_square {m l n d q : ℕ} (hd : 0 < d) (hl : 0 < l)
    (hcop : n.Coprime d)
    (hp : (∏ i ∈ Finset.range (2*m+1), (n+i*d)) = q^l) :
    ∃ r : ℕ, r^l ≡ (n+m*d)^((2*m+1).gcd l) [MOD d^2] := by
  letI : NeZero (d^2) := ⟨by positivity⟩
  let R := ZMod (d^2)
  have hc : (n+m*d).Coprime (d^2) :=
    ((Nat.coprime_add_mul_right_left n d m).mpr hcop).pow_right 2
  have hPd : (∏ i ∈ Finset.range (2*m+1), (n+i*d)).Coprime d := by
    apply Nat.Coprime.prod_left
    intro i hi
    exact (Nat.coprime_add_mul_right_left n d i).mpr hcop
  have hPd2 := hPd.pow_right 2
  have hqpow : (q^l).Coprime (d^2) := by rw [← hp]; exact hPd2
  have hqcop : q.Coprime (d^2) := (Nat.coprime_pow_left_iff hl q (d^2)).mp hqpow
  have hxy : (((n+m*d : ℕ) : R)^(2*m+1)) = (q : R)^l := by
    have h := congrArg (fun x : ℕ => (x : R)) hp
    have hprod : (∏ i ∈ Finset.range (2*m+1), ((n+i*d : ℕ) : R)) = (q : R)^l := by
      calc
        (∏ i ∈ Finset.range (2*m+1), ((n+i*d : ℕ) : R)) =
            ((∏ i ∈ Finset.range (2*m+1), (n+i*d) : ℕ) : R) :=
          (Nat.cast_prod (fun i : ℕ => n+i*d) _).symm
        _ = (q : R)^l := by simpa only [Nat.cast_pow] using h
    exact (midpoint_product m n d hd hcop).symm.trans hprod
  let x : Rˣ := ZMod.unitOfCoprime (n+m*d) hc
  let y : Rˣ := ZMod.unitOfCoprime q hqcop
  have hunit : x^(2*m+1)=y^l := by
    apply Units.ext
    change ((n+m*d : ℕ) : R)^(2*m+1) = (q : R)^l
    exact hxy
  obtain ⟨z,hz⟩ := Erdos672StepRoot.gcd_power_root x y (2*m+1) l hunit
  refine ⟨(z : R).val, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ((z : R).val^l) ((n+m*d)^((2*m+1).gcd l)) (d^2)).mp
  have h := congrArg (fun w : Rˣ => (w : R)) hz
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, x,
    ZMod.coe_unitOfCoprime] using h

/-- A midpoint nonresidue modulo the squared step excludes the power. -/
theorem range_ne_power_of_midpoint_nonresidue {m l n d : ℕ}
    (hd : 0 < d) (hl : 0 < l) (hcop : n.Coprime d) (hkl : (2*m+1).Coprime l)
    (hno : ∀ r : ℕ, ¬ r^l ≡ n+m*d [MOD d^2]) (q : ℕ) :
    (∏ i ∈ Finset.range (2*m+1), (n+i*d)) ≠ q^l := by
  intro hp
  obtain ⟨r,hr⟩ := midpoint_is_power_mod_step_square hd hl hcop hkl hp
  exact hno r hr

/-- Uniform odd-exponent example: if `m = 2 mod 3`, the progression
`1,4,7,...` of length `2m+1` does not have a cubic product. -/
theorem no_cube_step_three_length_five_mod_six {m : ℕ} (hm : m%3=2) (q : ℕ) :
    (∏ i ∈ Finset.range (2*m+1), (1+i*3)) ≠ q^3 := by
  have hkl : (2*m+1).Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hdiv
    have hmod : (2*m+1)%3=0 := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have hno : ∀ r : ℕ, ¬ r^3 ≡ 1+m*3 [MOD 3^2] := by
    intro r hr
    have hcmod : 1+m*3 ≡ 7 [MOD 9] := by
      change (1+m*3)%9=7%9
      omega
    have hr7 : r^3 ≡ 7 [MOD 9] := by simpa using hr.trans hcmod
    have hcast := (ZMod.natCast_eq_natCast_iff (r^3) 7 9).mpr hr7
    have hz : ((r : ZMod 9)^3) = 7 := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hres : ∀ z : ZMod 9, z^3 ≠ 7 := by decide
    exact hres (r : ZMod 9) hz
  exact range_ne_power_of_midpoint_nonresidue (by decide) (by decide) (by decide) hkl hno q

/-- The cubic exclusion also excludes every exponent divisible by three. -/
theorem no_multiple_three_step_three_length_five_mod_six {m l : ℕ}
    (hm : m%3=2) (hl : 3 ∣ l) (q : ℕ) :
    (∏ i ∈ Finset.range (2*m+1), (1+i*3)) ≠ q^l := by
  obtain ⟨e, rfl⟩ := hl
  simpa only [pow_mul, Nat.mul_comm] using
    (no_cube_step_three_length_five_mod_six hm (q^e))

#print axioms midpoint_gcd_power_mod_step_square
#print axioms no_multiple_three_step_three_length_five_mod_six
#print axioms prod_one_add_sq_zero
#print axioms index_sum
#print axioms index_sum_ring
#print axioms midpoint_product
#print axioms midpoint_is_power_mod_step_square
#print axioms range_ne_power_of_midpoint_nonresidue
#print axioms no_cube_step_three_length_five_mod_six
end Erdos672MidpointRoot
