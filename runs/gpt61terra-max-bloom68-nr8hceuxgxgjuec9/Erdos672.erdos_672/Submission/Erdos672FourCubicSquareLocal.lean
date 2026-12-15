import Submission.Erdos672FourCubicSquareSystem

/-!
# Finite-local sharpness of the primitive square-system reduction

For each modulus `m > 0`, set `M = 15561*m` and

```
A = 2*M - 1, B = 6*M - 1, S = 2*M + 1, T = 2*M - 5.
```

These are positive, `T < S`, both pairs `(A,B)` and `(S,T)` are coprime,
`A` is odd, `3 ∤ B`, `A ≡ B ≡ 2 (mod 3)`, the 15561 cube congruence holds,
and the actual positive-oval bound `27 A³ < 2 B³` holds.  The two square
identities hold *modulo m*.  They are not asserted to hold over the integers.
Thus no fixed-modulus version of these equations, even with all these exact
side conditions, can alone establish the missing global assertion.
-/

namespace Erdos672FourCubicSquareLocal

private lemma cast_mod_of_dvd {m M : ℕ} (h : m ∣ M) : (M:ZMod m)=0 :=
  (ZMod.natCast_eq_zero_iff M m).mpr h

/-- For every positive modulus the primitive square-system equations are
solvable modulo that modulus, even with positive ordered and coprime square
roots, all the exact primitive side conditions, and the full modulus 15561
restriction. -/
theorem primitive_square_system_mod_every_modulus (m : ℕ) (hm : 0 < m) :
    ∃ A B S T : ℕ,
      0 < A ∧ 0 < B ∧ 0 < T ∧ T < S ∧ ¬ 2 ∣ A ∧ A.Coprime B ∧ ¬ 3 ∣ B ∧
      S.Coprime T ∧ (A:ZMod 3)=2 ∧ (B:ZMod 3)=2 ∧
      (A:ZMod 15561)^3=(B:ZMod 15561)^3 ∧
      27*A^3 < 2*B^3 ∧
      2*(B:ZMod m)^3=3*(A:ZMod m)^3+(S:ZMod m)^2 ∧
      2*(B:ZMod m)^3=27*(A:ZMod m)^3+(T:ZMod m)^2 := by
  let M := 15561*m
  let A := 2*M-1
  let B := 2+3*A
  let S := 2*M+1
  let T := 2*(M-3)+1
  have hM : 3 ≤ M := by dsimp [M]; nlinarith
  have hM3 : 3 ∣ M := by dsimp [M]; exact ⟨5187*m,by ring⟩
  have hMm : m ∣ M := by dsimp [M]; exact dvd_mul_left m 15561
  have hM15 : 15561 ∣ M := by dsimp [M]; exact dvd_mul_right 15561 m
  have hAeq : A+1=2*M := by dsimp [A]; omega
  have hTeq : T+5=2*M := by dsimp [T]; omega
  have hST : S=T+6 := by dsimp [S]; omega
  have hApos : 0 < A := by omega
  have hBpos : 0 < B := by dsimp [B]; omega
  have hTpos : 0 < T := by dsimp [T]; omega
  have hTS : T < S := by omega
  have haodd : ¬ 2 ∣ A := by
    intro h
    obtain ⟨x,hx⟩ := h
    omega
  have htodd : ¬ 2 ∣ T := by
    intro h
    obtain ⟨x,hx⟩ := h
    dsimp [T] at hx
    omega
  have ht3 : ¬ 3 ∣ T := by
    intro h
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := hM3
    omega
  have hA2 : A.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr haodd).symm
  have hAB : A.Coprime B := by
    dsimp [B]
    exact (Nat.coprime_add_mul_right_right A 2 3).mpr hA2
  have ht2c : T.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr htodd).symm
  have ht3c : T.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr ht3).symm
  have ht6 : T.Coprime 6 := by simpa using ht2c.mul_right ht3c
  have hcopST : S.Coprime T := by
    apply Nat.Coprime.symm
    rw [hST, Nat.add_comm]
    exact Nat.coprime_add_self_right.mpr ht6
  have castA (k : ℕ) (hk : k ∣ M) : (A:ZMod k)= -1 := by
    have hm0 : (M:ZMod k)=0 := cast_mod_of_dvd hk
    have heq : (A:ZMod k)+1=2*(M:ZMod k) := by
      simpa using congrArg (fun z : ℕ => (z : ZMod k)) hAeq
    rw [hm0] at heq
    linear_combination heq
  have castB (k : ℕ) (hk : k ∣ M) : (B:ZMod k)= -1 := by
    have ha := castA k hk
    dsimp [B]
    push_cast
    rw [ha]
    ring
  have castS (k : ℕ) (hk : k ∣ M) : (S:ZMod k)=1 := by
    have hm0 : (M:ZMod k)=0 := cast_mod_of_dvd hk
    dsimp [S]
    push_cast
    rw [hm0]
    ring
  have castT (k : ℕ) (hk : k ∣ M) : (T:ZMod k)= -5 := by
    have hm0 : (M:ZMod k)=0 := cast_mod_of_dvd hk
    have heq : (T:ZMod k)+5=2*(M:ZMod k) := by
      simpa using congrArg (fun z : ℕ => (z : ZMod k)) hTeq
    rw [hm0] at heq
    linear_combination heq
  have hB3 : ¬ 3 ∣ B := by
    intro hh
    have hzero : (B:ZMod 3)=0 := (ZMod.natCast_eq_zero_iff B 3).mpr hh
    have heq := castB 3 hM3
    rw [heq] at hzero
    norm_num at hzero
  have hA3 : (A:ZMod 3)=2 := by rw [castA 3 hM3]; decide
  have hB3' : (B:ZMod 3)=2 := by rw [castB 3 hM3]; decide
  have hAB15 : (A:ZMod 15561)^3=(B:ZMod 15561)^3 := by
    rw [castA 15561 hM15,castB 15561 hM15]
  have hbound : 27*A^3 < 2*B^3 := by
    have hle : 3*A ≤ B := by dsimp [B]; omega
    have hpow := Nat.pow_le_pow_left hle 3
    have hBpow : 0 < B^3 := pow_pos hBpos _
    nlinarith only [hpow,hBpow]
  refine ⟨A,B,S,T,hApos,hBpos,hTpos,hTS,haodd,hAB,hB3,hcopST,hA3,hB3',hAB15,hbound,?_,?_⟩
  · rw [castA m hMm,castB m hMm,castS m hMm]
    ring
  · rw [castA m hMm,castB m hMm,castT m hMm]
    ring

#print axioms primitive_square_system_mod_every_modulus
end Erdos672FourCubicSquareLocal
