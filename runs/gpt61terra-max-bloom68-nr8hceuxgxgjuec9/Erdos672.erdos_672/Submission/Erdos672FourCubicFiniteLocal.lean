import Submission.Erdos672FourCubicGlobalReduction

/-!
A finite-modulus obstruction to purely congruential mixed-profile proofs.
-/

namespace Erdos672FourCubicFiniteLocal

/-- For every positive modulus, one positive primitive integer progression
satisfies all four mixed-profile equations modulo that modulus, with positive
integer representatives of unit roots.  These are congruences, not exact
cube-class equations. -/
theorem positive_primitive_mixed_profile_mod_every_modulus (m : ℕ) (hm : 0 < m) :
    ∃ n d a b c e : ℕ,
      0 < n ∧ 0 < d ∧ n.Coprime d ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧
      IsUnit (a:ZMod m) ∧ IsUnit (b:ZMod m) ∧
      IsUnit (c:ZMod m) ∧ IsUnit (e:ZMod m) ∧
      (n:ZMod m)=9*(a:ZMod m)^3 ∧
      ((n+d:ℕ):ZMod m)=4*(b:ZMod m)^3 ∧
      ((n+2*d:ℕ):ZMod m)=(c:ZMod m)^3 ∧
      ((n+3*d:ℕ):ZMod m)=6*(e:ZMod m)^3 ∧
      (n:ZMod m)*((n+d:ℕ):ZMod m)*((n+2*d:ℕ):ZMod m)*
        ((n+3*d:ℕ):ZMod m)=(6:ZMod m)^3 := by
  let d : ℕ := 6*m-5
  let t : ℕ := 2*m-1
  have hd : 0 < d := by dsimp [d]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hdcast : (d:ZMod m) = -5 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega)]
    push_cast
    simp
  have htcast : (t:ZMod m) = -1 := by
    dsimp [t]
    rw [Nat.cast_sub (by omega)]
    push_cast
    simp
  have hmod : d%3=1 := by dsimp [d]; omega
  have h3 : ¬ 3 ∣ d := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hc3 : (3:ℕ).Coprime d := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have hc9 : (9:ℕ).Coprime d := by simpa using hc3.pow_left 2
  have htunit : IsUnit (t:ZMod m) := by rw [htcast]; exact isUnit_one.neg
  refine ⟨9,d,1,1,t,t,by norm_num,hd,hc9,by norm_num,by norm_num,ht,ht,
    (by simpa using (isUnit_one : IsUnit (1:ZMod m))),
    (by simpa using (isUnit_one : IsUnit (1:ZMod m))),htunit,htunit,?_,?_,?_,?_,?_⟩
  · ring
  · push_cast; rw [hdcast]; ring
  · push_cast; rw [hdcast,htcast]; ring
  · push_cast; rw [hdcast,htcast]; ring
  · push_cast; rw [hdcast]; ring

#print axioms positive_primitive_mixed_profile_mod_every_modulus
end Erdos672FourCubicFiniteLocal
