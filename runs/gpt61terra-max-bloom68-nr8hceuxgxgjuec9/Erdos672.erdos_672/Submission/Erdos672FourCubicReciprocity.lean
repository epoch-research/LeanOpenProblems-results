import Submission.Erdos672FourCubicAuxiliaryLocalModels
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
/-! Quadratic reciprocity for primes congruent to -1. -/
namespace Erdos672FourCubicReciprocity
open NumberTheorySymbols

/-- If `p ≡ 7 (mod 8)` and `p ≡ -1 (mod Q)`, then `2Q` is a
quadratic residue modulo `p`, provided `Q` is odd. -/
theorem square_of_neg_one (Q p : ℕ) (hQ : Odd Q) (hp : p.Prime)
    (hp8 : p%8=7) (hpQ : (p:ZMod Q)= -1) : IsSquare ((2*Q:ℕ):ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p%2=1 := by omega
  have hp4 : p%4=3 := by omega
  have hpodd : Odd p := Nat.odd_iff.mpr hp2
  have hQ2 : Q%2=1 := Nat.odd_iff.mp hQ
  have hmod : ((p:ℤ):ZMod Q)=((-1:ℤ):ZMod Q) := by simpa using hpQ
  have hmodeq := (ZMod.intCast_eq_intCast_iff (p:ℤ) (-1) Q).mp hmod
  have hjmod : J((p:ℤ) | Q)=J((-1:ℤ) | Q) := jacobiSym.mod_left' hmodeq
  have hj := jacobiSym.quadratic_reciprocity hQ hpodd
  rw [hjmod,jacobiSym.at_neg_one hQ,ZMod.χ₄_eq_neg_one_pow hQ2] at hj
  rw [Nat.mul_comm (Q/2) (p/2),pow_mul,ZMod.neg_one_pow_div_two_of_three_mod_four hp4] at hj
  have hpow : ((-1:ℤ)^(Q/2))*((-1:ℤ)^(Q/2))=1 := by
    rw [←pow_two, ←pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hjone : J((Q:ℤ) | p)=1 := hj.trans hpow
  have hsqQ : IsSquare ((Q:ℤ):ZMod p) := ZMod.isSquare_of_jacobiSym_eq_one hjone
  have hsq2 : IsSquare (2:ZMod p) := (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hp8)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] using hsq2.mul hsqQ

/-- At a prime congruent to seven modulo eight, every square is a fourth power. -/
theorem fourth_of_square (p : ℕ) (hp : p.Prime) (hp8 : p%8=7)
    (a : ZMod p) (ha : IsSquare a) : ∃ x : ZMod p, x^4=a := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases ha0 : a=0
  · exact ⟨0, by simp [ha0]⟩
  · have heuler : a^(p/2)=1 := (ZMod.euler_criterion p ha0).mp ha
    let k := (p+1)/8
    have hk : 4*k=p/2+1 := by dsimp [k]; omega
    refine ⟨a^k,?_⟩
    calc
      (a^k)^4=a^(4*k) := by rw [Nat.mul_comm,pow_mul]
      _=a^(p/2+1) := by rw [hk]
      _=a := by rw [pow_add,heuler,pow_one,one_mul]

/-- Dirichlet and reciprocity give arbitrarily large primes in the `-1`
class for which `2Q` is a fourth power. -/
theorem prime_neg_one_with_fourth_root (Q M N : ℕ)
    (hQ : Odd Q) (hM : 0<M) :
    ∃ p : ℕ, N<p ∧ p.Prime ∧ p%3=2 ∧ p%8=7 ∧
      (p:ZMod M)= -1 ∧ ∃ x : ZMod p, x^4=((2*Q:ℕ):ZMod p) := by
  let L := 24*Q*M
  have hL : 0<L := by dsimp [L]; have := hQ.pos; positivity
  obtain ⟨p,hpN,hp,hpL⟩ := Erdos672FourCubicStrongLocal.prime_congruent_neg_one L hL N
  have cast_div (k : ℕ) (hk : k∣L) : (p:ZMod k)= -1 := by
    let f : ZMod L →+* ZMod k := ZMod.castHom hk (ZMod k)
    have hh := congrArg f hpL
    simpa only [map_natCast,map_neg,map_one] using hh
  have hMdiv : M∣L := by dsimp [L]; exact dvd_mul_left M _
  have hQdiv : Q∣L := by dsimp [L]; refine ⟨24*M,?_⟩; ring
  have h3div : 3∣L := by dsimp [L]; refine ⟨8*Q*M,?_⟩; ring
  have h8div : 8∣L := by dsimp [L]; refine ⟨3*Q*M,?_⟩; ring
  have h3 := cast_div 3 h3div
  have h8 := cast_div 8 h8div
  have hp3 : p%3=2 := by
    have he : (p:ZMod 3)=2 := by rw [h3]; decide
    have hh := (ZMod.natCast_eq_natCast_iff p 2 3).mp he
    simpa [Nat.ModEq] using hh
  have hp8 : p%8=7 := by
    have he : (p:ZMod 8)=7 := by rw [h8]; decide
    have hh := (ZMod.natCast_eq_natCast_iff p 7 8).mp he
    simpa [Nat.ModEq] using hh
  have hsq := square_of_neg_one Q p hQ hp hp8 (cast_div Q hQdiv)
  exact ⟨p,hpN,hp,hp3,hp8,cast_div M hMdiv,fourth_of_square p hp hp8 _ hsq⟩

/-- If a number is a fourth power modulo `p` and is `1 mod 5`, it is a
fourth power modulo `5p`. -/
theorem fourth_mod_five_mul_prime (p q : ℕ) (hp : p.Prime) (hp5 : 5<p)
    (hq5 : (q:ZMod 5)=1) (hqp : ∃ x : ZMod p, x^4=q) :
    ∃ x : ZMod (5*p), x^4=q := by
  have hn : ¬5∣p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with hh | hh <;> omega
  have hc : (5:ℕ).Coprime p := Nat.prime_five.coprime_iff_not_dvd.mpr hn
  obtain ⟨x,hx⟩ := hqp
  let e := ZMod.chineseRemainder hc
  refine ⟨e.symm (1,x),?_⟩
  apply e.injective
  simp only [map_pow, RingEquiv.apply_symm_apply, map_natCast, Prod.ext_iff]
  exact ⟨by simp [hq5],hx⟩

/-- A power root modulo a number gives a root modulo every divisor. -/
theorem root_at_divisor (T q k : ℕ) (h : ∃ x : ZMod T, x^k=q) :
    ∀ r : ℕ, r∣T → ∃ y : ZMod r, y^k=q := by
  obtain ⟨x,hx⟩ := h
  intro r hr
  let f : ZMod T →+* ZMod r := ZMod.castHom hr (ZMod r)
  refine ⟨f x,?_⟩
  have hh := congrArg f hx
  simpa only [map_pow,map_natCast] using hh

#print axioms fourth_mod_five_mul_prime
#print axioms root_at_divisor
#print axioms prime_neg_one_with_fourth_root
#print axioms square_of_neg_one
#print axioms fourth_of_square
end Erdos672FourCubicReciprocity
