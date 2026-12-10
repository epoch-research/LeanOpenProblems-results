import Submission.Proof66.Work66.Prescribe

/-! # An extra negative symbol for twisting quadratic characters -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Aux

private theorem add_neg_symbol {ι : Type*} [Fintype ι] (q t : ι → ℕ) (T w : ℕ)
    (hT : 0 < T) (hpos : ∀ i, 0 < t i) (hpri : ∀ i, (q i).Prime)
    (hodd : ∀ i, Odd (q i)) (hinj : Function.Injective q)
    (hcop : ∀ i j, (q i).Coprime (t j)) (hcopT : ∀ i, (q i).Coprime T)
    (hwo : Odd w) (hwp : w.Prime) (hwq : ∀ i, w ≠ q i) (hwt : ∀ i, w.Coprime (t i))
    (hwT : w.Coprime T) :
    ∃ m : ℕ, 0 < m ∧ ∀ s : ι → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
      ∃ r : ℕ, r.Coprime m ∧ ∀ p : ℕ, p ≡ r [MOD m] →
       p ≡ 1 [MOD 8*T] ∧ jacobiSym (w : ℤ) p = -1 ∧
       ∀ i, jacobiSym ((q i * t i : ℕ) : ℤ) p = s i := by
  classical
  let q' : Option ι → ℕ := Option.elim' w q
  let t' : Option ι → ℕ := Option.elim' 1 t
  have h1 : Function.Injective q' := by
    rintro (_|x) (_|y) h
    · rfl
    · exact ((hwq y) h).elim
    · exact ((hwq x) h.symm).elim
    · exact congrArg some (hinj h)
  have h2 : ∀ i j, (q' i).Coprime (t' j) := by
    rintro (_|i) (_|j)
    · exact Nat.coprime_one_right _
    · exact hwt j
    · exact Nat.coprime_one_right _
    · exact hcop i j
  obtain ⟨m, hm, hh⟩ := private_sign_modulus q' t' T hT
    (fun i => i.casesOn Nat.one_pos hpos) (fun i => i.casesOn hwp hpri)
    (fun i => i.casesOn hwo hodd) h1 h2 (fun i => i.casesOn hwT hcopT)
  refine ⟨m, hm, fun s hs => ?_⟩
  let fs : Option ι → ℤ := Option.elim' (-1) s
  obtain ⟨r, hr, h⟩ := hh fs (fun i => i.casesOn (Or.inr rfl) hs)
  refine ⟨r, hr, fun p hp => ⟨(h p hp).1, ?_, fun i => (h p hp).2 (some i)⟩⟩
  simpa [q', t', fs] using (h p hp).2 none

/-- Universal coefficient family with distinct private primes, plus a fixed prime
`w > a + J` independent of the private primes and of all coefficients. The
Jacobi symbol of `w` is -1 on every selected class, while the word on the `a+i`
is arbitrary. In particular neither `w ∣ a+i` nor `q i ∣ w`. -/
theorem exists_sign_progression_aux_prime (J T : ℕ) (hT : 0 < T) :
    ∃ (a m w : ℕ) (q : Fin J → ℕ), 0 < a ∧ 0 < m ∧ a+J+T < w ∧ w.Prime ∧ Odd w ∧
      Function.Injective q ∧
      (∀ i, J+T+2 < q i ∧ (q i).Prime ∧ Odd (q i) ∧ ¬q i ∣ w ∧ ¬w ∣ a+i.val ∧
        (∀ j, q i ∣ a+j.val ↔ i = j) ∧
        (∀ j, (a+j.val).factorization (q i) = if i = j then 1 else 0)) ∧
      ∀ s : Fin J → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
       ∃ r : ℕ, r.Coprime m ∧ ∀ p : ℕ, p ≡ r [MOD m] →
        p ≡ 1 [MOD 8*T] ∧ jacobiSym (w : ℤ) p = -1 ∧
        ∀ i, jacobiSym ((a+i.val : ℕ) : ℤ) p = s i := by
  classical
  obtain ⟨a, _, q, ha, _, hi, hh, _⟩ := exists_sign_progression_with_primes J T hT
  have hpri (i : Fin J) : (q i).Prime := (hh i).2.1
  have hodd (i : Fin J) : Odd (q i) := (hh i).2.2.1
  have hd (i j : Fin J) : q i ∣ a+j.val ↔ i = j := (hh i).2.2.2.1 j
  have hf (i : Fin J) : ∃ t, a+i.val = q i*t := (hd i i).mpr rfl
  choose t heq using hf
  have hpos (i : Fin J) : 0 < t i := by
    by_contra! h
    have hc := heq i
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hc
    omega
  have hcop (i j : Fin J) : (q i).Coprime (t j) := by
    refine (hpri i).coprime_iff_not_dvd.mpr fun hij => ?_
    have hdiv : q i ∣ a+j.val := by rw [heq j]; exact dvd_mul_of_dvd_right hij _
    obtain rfl := (hd i j).mp hdiv
    have hsq : q i ^ 2 ∣ a+i.val := by rw [heq i, sq]; exact Nat.mul_dvd_mul_left _ hij
    have hge := ((hpri i).pow_dvd_iff_le_factorization (by omega)).mp hsq
    rw [(hh i).2.2.2.2 i, if_pos rfl] at hge
    omega
  have hcopT (i : Fin J) : (q i).Coprime T := (hpri i).coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd hT h; have := (hh i).1; omega
  obtain ⟨w, hw, hwp⟩ := Nat.exists_infinite_primes (a+J+T+3)
  have hwo : Odd w := hwp.odd_iff.mpr (by omega)
  have hwd (i : Fin J) : ¬w ∣ a+i.val := fun h => by
    have := Nat.le_of_dvd (by omega) h; have := i.isLt; omega
  have hwq (i : Fin J) : w ≠ q i := fun h => hwd i <| h ▸ (hd i i).mpr rfl
  have hwt (i : Fin J) : w.Coprime (t i) := hwp.coprime_iff_not_dvd.mpr fun h => hwd i <| by
    rw [heq i]; exact dvd_mul_of_dvd_right h _
  have hwT : w.Coprime T := hwp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd hT h; omega
  obtain ⟨m, hm, hs⟩ := add_neg_symbol q t T w hT hpos hpri hodd hi hcop hcopT hwo hwp hwq hwt hwT
  refine ⟨a, m, w, q, ha, hm, by omega, hwp, hwo, hi, fun i => ?_, fun s hsg => ?_⟩
  · have hqw := (Nat.coprime_primes (hpri i) hwp).mpr (hwq i).symm
    exact ⟨(hh i).1, hpri i, hodd i, (hpri i).coprime_iff_not_dvd.mp hqw,
      hwd i, hd i, (hh i).2.2.2.2⟩
  · obtain ⟨r, hr, h⟩ := hs s hsg
    refine ⟨r, hr, fun p hp => ⟨(h p hp).1, (h p hp).2.1, fun i => ?_⟩⟩
    rw [heq i]; exact (h p hp).2.2 i

end Erdos66Aux
