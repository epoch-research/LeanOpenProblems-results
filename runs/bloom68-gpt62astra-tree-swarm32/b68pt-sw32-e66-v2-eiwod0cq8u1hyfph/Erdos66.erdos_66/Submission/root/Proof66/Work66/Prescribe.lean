import Submission.Proof66.Work66.PrivatePrimes

/-! # Prescribing quadratic characters on a finite progression -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Aux

open scoped NumberTheorySymbols Function

private theorem localSign {q : ℕ} (hq : q.Prime) (ho : Odd q) {b : ℤ}
    (hb : b = 1 ∨ b = -1) : ∃ r : ℕ, r.Coprime q ∧ J((r : ℤ) | q) = b := by
  let : Fact q.Prime := ⟨hq⟩
  rcases hb with rfl | rfl
  · exact ⟨1, by simp, by simp [← jacobiSym.legendreSym.to_jacobiSym]⟩
  · have hc : ringChar (ZMod q) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      rintro rfl
      norm_num at ho
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod q) hc
    have hn : u ≠ 0 := by rintro rfl; simp at hu
    use u.val
    constructor
    · exact (hq.coprime_iff_not_dvd.mpr (fun h => hn <| by
        simpa using (ZMod.natCast_eq_zero_iff u.val q).mpr h)).symm
    · simpa [← jacobiSym.legendreSym.to_jacobiSym, legendreSym] using hu

private theorem symCofactor {c p : ℕ} (hc : 0 < c) (h : p ≡ 1 [MOD 4*c]) :
    J((c : ℤ) | p) = 1 := by
  have hh : p ≡ 1 [MOD 4] := h.of_dvd (dvd_mul_right _ _)
  have hodd : Odd p := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hh)
  rw [jacobiSym.mod_right' c hodd, h, Nat.mod_eq_of_lt (by omega), jacobiSym.one_right]

private theorem symPrivate {q p r : ℕ} (hq : Odd q) (hp : p ≡ 1 [MOD 4])
    (h : p ≡ r [MOD q]) : J((q : ℤ) | p) = J((r : ℤ) | q) := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hq hp]
  apply jacobiSym.mod_left'
  exact_mod_cast h

/-- If `dᵢ=qᵢ tᵢ` with each `qᵢ` a private prime of exponent one, the
Jacobi symbols of all the `dᵢ` are simultaneously prescribable on a reduced
residue class. One may also prescribe `p ≡ 1` modulo the given `T`. -/
theorem private_sign_modulus {ι : Type*} [Fintype ι] (q t : ι → ℕ) (T : ℕ)
    (hT : 0 < T) (hpos : ∀ i, 0 < t i) (hpri : ∀ i, (q i).Prime)
    (hodd : ∀ i, Odd (q i)) (hinj : Function.Injective q)
    (hcop : ∀ i j, (q i).Coprime (t j)) (hcopT : ∀ i, (q i).Coprime T) :
    ∃ m : ℕ, 0 < m ∧ ∀ s : ι → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
      ∃ r : ℕ, r.Coprime m ∧ ∀ p : ℕ, p ≡ r [MOD m] →
       p ≡ 1 [MOD 8*T] ∧ ∀ i, J(((q i * t i : ℕ) : ℤ) | p) = s i := by
  classical
  let C := 8*T*∏ i, t i
  let Q := ∏ i, q i
  have hC : 0 < C := mul_pos (by positivity) (Finset.prod_pos fun i _ => hpos i)
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (hpri i).pos
  have dQ (i : ι) : q i ∣ Q := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  have dC : 8*T ∣ C := dvd_mul_right _ _
  have d4 : 4 ∣ C := (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) T).trans dC
  have dt (i : ι) : 4*t i ∣ C := Nat.mul_dvd_mul
    (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) T) (Finset.dvd_prod_of_mem t (Finset.mem_univ i))
  have hCQ : C.Coprime Q := by
    refine Nat.coprime_fintype_prod_right_iff.mpr fun i => Nat.Coprime.symm ?_
    have h8 : (q i).Coprime 8 := (hodd i).coprime_two_right.pow_right 3
    exact (h8.mul_right (hcopT i)).mul_right (Nat.coprime_fintype_prod_right_iff.mpr (hcop i))
  refine ⟨C*Q, mul_pos hC hQ, fun s hs => ?_⟩
  choose v hcv hsv using fun i => localSign (hpri i) (hodd i) (hs i)
  have hpair : Set.Pairwise (Finset.univ : Finset ι) (Nat.Coprime on q) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hpri i) (hpri j)).mpr (hinj.ne hij)
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset v q Finset.univ (fun i _ => (hpri i).ne_zero) hpair
  obtain ⟨r, hrc, hrq⟩ := Nat.chineseRemainder hCQ 1 u
  have hr (i : ι) : r ≡ v i [MOD q i] := (hrq.of_dvd (dQ i)).trans (hu i (Finset.mem_univ _))
  have hrcop : r.Coprime C := by simpa [Nat.Coprime] using hrc.gcd_eq
  have hrprime (i : ι) : r.Coprime (q i) := (hr i).gcd_eq.trans (hcv i)
  refine ⟨r, hrcop.mul_right (Nat.coprime_fintype_prod_right_iff.mpr hrprime), fun p hp => ?_⟩
  have hpc := (hp.of_dvd (dvd_mul_right C Q)).trans hrc
  have hpq (i : ι) : p ≡ v i [MOD q i] := (hp.of_dvd (dvd_mul_of_dvd_right (dQ i) C)).trans (hr i)
  refine ⟨hpc.of_dvd dC, fun i => ?_⟩
  rw [Nat.cast_mul, jacobiSym.mul_left, symCofactor (hpos i) (hpc.of_dvd (dt i)),
    mul_one, symPrivate (hodd i) (hpc.of_dvd d4) (hpq i), hsv i]

/-- There are consecutive positive coefficients `a+i` such that *any* sign word
is realized by the Jacobi symbols on those coefficients, on a reduced residue
class of denominators. The modulus and coefficients do not depend on the sign
word. The denominators may additionally be constrained to `1` modulo `8*T`. -/
theorem exists_sign_progression_with_primes (J T : ℕ) (hT : 0 < T) :
    ∃ (a m : ℕ) (q : Fin J → ℕ), 0 < a ∧ 0 < m ∧ Function.Injective q ∧
      (∀ i, J+T+2 < q i ∧ (q i).Prime ∧ Odd (q i) ∧
        (∀ j, q i ∣ a+j.val ↔ i = j) ∧
        (∀ j, (a+j.val).factorization (q i) = if i = j then 1 else 0)) ∧
      ∀ s : Fin J → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
      ∃ r : ℕ, r.Coprime m ∧ ∀ p : ℕ, p ≡ r [MOD m] →
        p ≡ 1 [MOD 8*T] ∧ ∀ i, jacobiSym ((a+i.val : ℕ) : ℤ) p = s i := by
  classical
  obtain ⟨a, ha, q', hi', hh⟩ := exists_private_primes (J+T)
  let e (i : Fin J) : Fin (J+T) := ⟨i.val, by have := i.isLt; omega⟩
  let q (i : Fin J) := q' (e i)
  have hei : Function.Injective e := fun i j hij => Fin.ext (congrArg (Fin.val (n := J+T)) hij)
  have hi : Function.Injective q := hi'.comp hei
  have hbig (i : Fin J) : J+T+2 < q i := (hh (e i)).1
  have hpri (i : Fin J) : (q i).Prime := (hh (e i)).2.1
  have hodd (i : Fin J) : Odd (q i) := (hh (e i)).2.2.1
  have hd (i j : Fin J) : q i ∣ a+j.val ↔ i = j := ((hh (e i)).2.2.2.1 (e j)).trans hei.eq_iff
  have hv (i : Fin J) : (a+i.val).factorization (q i) = 1 := by simpa using (hh (e i)).2.2.2.2 (e i)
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
    rw [hv i] at hge
    omega
  have hcopT (i : Fin J) : (q i).Coprime T := (hpri i).coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd hT h; have := hbig i; omega
  obtain ⟨m, hm, hsign⟩ := private_sign_modulus q t T hT hpos hpri hodd hi hcop hcopT
  have hmtrx (i j : Fin J) : (a+j.val).factorization (q i) = if i=j then 1 else 0 := by
    by_cases hij : i=j
    · subst j; simpa only [if_true] using hv i
    · simpa only [if_neg hij] using Nat.factorization_eq_zero_of_not_dvd (mt (hd i j).mp hij)
  refine ⟨a, m, q, ha, hm, hi, fun i => ⟨hbig i, hpri i, hodd i, hd i, hmtrx i⟩, fun s hs => ?_⟩
  obtain ⟨r, hr, hall⟩ := hsign s hs
  exact ⟨r, hr, fun p hp => ⟨(hall p hp).1, fun i => (heq i).symm ▸ (hall p hp).2 i⟩⟩

/-- A version omitting the private-prime witnesses. -/
theorem exists_sign_progression (J T : ℕ) (hT : 0 < T) :
    ∃ a m : ℕ, 0 < a ∧ 0 < m ∧ ∀ s : Fin J → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
      ∃ r : ℕ, r.Coprime m ∧ ∀ p : ℕ, p ≡ r [MOD m] →
        p ≡ 1 [MOD 8*T] ∧ ∀ i, jacobiSym ((a+i.val : ℕ) : ℤ) p = s i := by
  obtain ⟨a, m, _, ha, hm, _, _, hs⟩ := exists_sign_progression_with_primes J T hT
  exact ⟨a, m, ha, hm, hs⟩

theorem quadraticChar_zmod_nat_eq_jacobi (p n : ℕ) [Fact p.Prime] :
    quadraticChar (ZMod p) (n : ZMod p) = jacobiSym (n : ℤ) p := by
  simpa only [legendreSym, Int.cast_natCast] using jacobiSym.legendreSym.to_jacobiSym p n

/-- Arbitrarily large primes whose Legendre symbols match a prescribed sign word. -/
theorem exists_prime_sign_word (J T : ℕ) (hT : 0 < T) :
    ∃ a : ℕ, 0 < a ∧ ∀ s : Fin J → ℤ, (∀ i, s i = 1 ∨ s i = -1) →
      ∀ N : ℕ, ∃ p > N, ∃ hp : p.Prime, p ≡ 1 [MOD 8*T] ∧
        ∀ i, @legendreSym p ⟨hp⟩ ((a+i.val : ℕ) : ℤ) = s i := by
  obtain ⟨a, m, ha, hm, hall⟩ := exists_sign_progression J T hT
  refine ⟨a, ha, fun s hs N => ?_⟩
  obtain ⟨r, hr, h⟩ := hall s hs
  obtain ⟨p, hpN, hp, hpr⟩ := Nat.forall_exists_prime_gt_and_modEq N hm.ne' hr
  obtain ⟨hp1, hpval⟩ := h p hpr
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hpN, hp, hp1, fun i => (jacobiSym.legendreSym.to_jacobiSym p _).trans (hpval i)⟩

end Erdos66Aux
