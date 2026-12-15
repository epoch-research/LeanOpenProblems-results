import Submission.Basic

/-!
# A negative continuant criterion

Suppose that `p = x*y*z - x - z`. These are the continuants of length 3
with the minus sign convention for continued fractions. If the product of
the two outer digits is a quadratic nonresidue, then the required split
exists. The main point is that quadratic reciprocity forces one of three
types of residue patterns modulo 4.
-/

open scoped NumberTheorySymbols

namespace Erdos242
namespace Sol

variable {p x y z : ℕ}

private theorem outer (hp : p.Prime) (hp4 : p % 4 = 1) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : x*y*z = p+x+z) (hm : x % 4 = 0) : Sol p := by
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  have hd : 0 < d := by omega
  have h1 : 1 < y*z := by
    have : 4*d < 4*d*(y*z) := by rw [← mul_assoc, h]; omega
    exact Nat.lt_of_mul_lt_mul_left (by simpa using this : 4*d*1 < 4*d*(y*z))
  let b := y*z-1
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : b+1 = y*z := by dsimp [b]; omega
  have H : 4*1*b*d = p+z := by nlinarith only [h, congrArg (fun t ↦ t*(4*d)) hb']
  have hz3 : z % 4 = 3 := by rw [show 4*1*b*d = 4*(b*d) by ring] at H; omega
  exact typeII hp (by decide) hb hy hd (by omega) (by omega) H ((Nat.add_comm 1 b).trans hb')

private theorem middle (hp : p.Prime) (hp4 : p % 4 = 1) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : x*y*z = p+x+z) (hm : y % 4 = 0) : Sol p := by
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  have hd : 0 < d := by omega
  have H : 4*x*z*d = p+(x+z) := by rw [← add_assoc, ← h]; ring
  have hm' : (x+z) % 4 = 3 := by rw [show 4*x*z*d = 4*(x*z*d) by ring] at H; omega
  exact typeII (c := 1) hp hx hz (by decide) hd (by omega) (by omega) H (by simp)

private theorem pair (hp : p.Prime) (hx : x % 4 = 3) (hy : y % 4 = 3)
    (hz : 0 < z) (h : x*y*z = p+x+z) : Sol p := by
  have hm : x*y % 4 = 1 := by rw [Nat.mul_mod, hx, hy]
  have hx' : 3 ≤ x := by omega
  have hy' : 3 ≤ y := by omega
  have hxy : 1 < x*y := by nlinarith
  obtain ⟨d,hd⟩ : 4 ∣ x*y-1 := by omega
  have hd' : 4*d+1 = x*y := by omega
  have hyz : 1 < y*z := by nlinarith
  let b := y*z-1
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : 1+b = z*y := by rw [mul_comm]; dsimp [b]; omega
  have H : 4*1*b*d = p*y+1 := by
    have h' : 4*d*z = p+x := by nlinarith only [h, congrArg (· * z) hd']
    nlinarith only [hd', congrArg (· * (4*d)) hb', congrArg (· * y) h']
  exact typeI hp.pos (by decide) hb hz (by omega) (by omega) H hb'

private theorem reduceSym {u v : ℕ} (hp : p % 4 = 1) (hu : Odd u) (hd : u ∣ p + v) :
    J(u | p) = J(-(v : ℤ) | u) := by
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' hu hp]
  apply jacobiSym.mod_left'
  change (p : ℤ) ≡ -(v : ℤ) [ZMOD (u : ℤ)]
  apply Int.modEq_iff_dvd.mpr
  rw [show -(v : ℤ) - p = -((p : ℤ) + v) by ring, dvd_neg]
  exact_mod_cast hd

private theorem oddEnds (hp : p % 4 = 1) (h : x*y*z = p+x+z)
    (hx : x % 4 = 1) (hz : z % 4 = 1) : 0 ≤ J((x : ℤ)*z | p) := by
  have ox := Nat.odd_iff.mpr (show x % 2 = 1 by omega)
  have oz := Nat.odd_iff.mpr (show z % 2 = 1 by omega)
  have dx : x ∣ p+z := by
    apply (Nat.dvd_add_left (dvd_refl x)).mp
    rw [show p+z+x = x*y*z by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dz : z ∣ p+x := by
    apply (Nat.dvd_add_left (dvd_refl z)).mp
    rw [← h]; exact dvd_mul_left _ _
  rw [jacobiSym.mul_left, reduceSym hp ox dx, reduceSym hp oz dz,
    jacobiSym.neg _ ox, jacobiSym.neg _ oz, ZMod.χ₄_nat_one_mod_four hx,
    ZMod.χ₄_nat_one_mod_four hz, one_mul, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hz ox]
  exact mul_self_nonneg _

private theorem evenEnd {u : ℕ} (hp : p % 8 = 1) (h : 2*u*y*z = p+2*u+z)
    (hu : u % 2 = 1) (hz : z % 2 = 1)
    (cases' : z % 8 = 3 ∨ (u % 4 = 1 ∧ z % 8 = 1) ∨ (u % 4 = 3 ∧ z % 8 = 5)) :
    0 ≤ J(((2*u : ℕ) : ℤ)*z | p) := by
  have hp4 : p % 4 = 1 := by omega
  have ou := Nat.odd_iff.mpr hu
  have oz := Nat.odd_iff.mpr hz
  have du : u ∣ p+z := by
    apply (Nat.dvd_add_left (dvd_mul_left u 2)).mp
    rw [show p+z+2*u = 2*u*y*z by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have dz : z ∣ p+2*u := by
    apply (Nat.dvd_add_left (dvd_refl z)).mp
    rw [← h]; exact dvd_mul_left _ _
  have j2 : J(2 | p) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rw [jacobiSym.mul_left, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, j2, one_mul,
    reduceSym hp4 ou du, reduceSym hp4 oz dz, jacobiSym.neg _ ou, Nat.cast_mul, Nat.cast_ofNat,
    neg_mul_eq_neg_mul, jacobiSym.mul_left, jacobiSym.at_neg_two oz,
    ZMod.χ₈'_nat_eq_if_mod_eight]
  rcases cases' with h3 | ⟨hu1,h1⟩ | ⟨hu3,h5⟩
  · rcases Nat.odd_mod_four_iff.mp hu with hu1 | hu3
    · rw [ZMod.χ₄_nat_one_mod_four hu1, jacobiSym.quadratic_reciprocity_one_mod_four hu1 oz]
      simp [hz,h3,mul_self_nonneg]
    · rw [ZMod.χ₄_nat_three_mod_four hu3,
        jacobiSym.quadratic_reciprocity_three_mod_four hu3 (by omega : z % 4 = 3)]
      simp [hz,h3,mul_self_nonneg]
  · rw [ZMod.χ₄_nat_one_mod_four hu1, jacobiSym.quadratic_reciprocity_one_mod_four hu1 oz]
    simp [hz,h1,mul_self_nonneg]
  · rw [ZMod.χ₄_nat_three_mod_four hu3,
      jacobiSym.quadratic_reciprocity_one_mod_four (by omega : z % 4 = 1) ou]
    simp [hz,h5,mul_self_nonneg]

private theorem residues : ∀ (a b c : Fin 8),
    (a.val * b.val * c.val) % 8 = (1 + a.val + c.val) % 8 →
    a.val % 4 ≠ 0 → b.val % 4 ≠ 0 → c.val % 4 ≠ 0 →
    ¬ (a.val % 4 = 3 ∧ b.val % 4 = 3) → ¬ (c.val % 4 = 3 ∧ b.val % 4 = 3) →
    (a.val % 4 = 1 ∧ c.val % 4 = 1) ∨
    (a.val % 4 = 2 ∧ (c.val = 3 ∨ (a.val = 2 ∧ c.val = 1) ∨ (a.val = 6 ∧ c.val = 5))) ∨
    (c.val % 4 = 2 ∧ (a.val = 3 ∨ (c.val = 2 ∧ a.val = 1) ∨ (c.val = 6 ∧ a.val = 5))) := by
  decide

/-- The negative continuant criterion, with the nonresidue condition on the product
of the two outer digits. For `p = x*y*z - x - z` we have `x = (x*y-1)*z` modulo
`p`, so the condition amounts to a quadratic nonresidue denominator. -/
theorem of_short (hp : p.Prime) (hp8 : p % 8 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x*y*z = p+x+z)
    (hj : J((x : ℤ)*z | p) = -1) : Sol p := by
  have h' : z*y*x = p+z+x := by rw [show z*y*x = x*y*z by ring]; omega
  have hp4 : p % 4 = 1 := by omega
  by_cases h₁ : x % 4 = 0
  · exact outer hp hp4 hx hy hz h h₁
  by_cases h₂ : y % 4 = 0
  · exact middle hp hp4 hx hy hz h h₂
  by_cases h₃ : z % 4 = 0
  · exact outer hp hp4 hz hy hx h' h₃
  by_cases h₄ : x % 4 = 3 ∧ y % 4 = 3
  · exact pair hp h₄.1 h₄.2 hz h
  by_cases h₅ : z % 4 = 3 ∧ y % 4 = 3
  · exact pair hp h₅.1 h₅.2 hx h'
  have hmod : (x%8 * (y%8) * (z%8))%8 = (1 + x%8 + z%8)%8 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod x y, ← Nat.mul_mod (x*y) z, h,
      Nat.add_mod (p+x), Nat.add_mod p, hp8, Nat.add_mod (1+x%8), Nat.mod_mod]
  have hc := residues ⟨x%8, by omega⟩ ⟨y%8, by omega⟩ ⟨z%8, by omega⟩ hmod
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  suffices H : 0 ≤ J((x : ℤ)*z | p) by omega
  simp only at hc
  rcases hc with hcase | hcase | hcase
  · exact oddEnds hp4 h (by omega) (by omega)
  · obtain ⟨u,rfl⟩ : 2 ∣ x := by omega
    exact evenEnd hp8 h (by omega) (by omega) (by omega)
  · obtain ⟨u,rfl⟩ : 2 ∣ z := by omega
    rw [mul_comm]
    exact evenEnd hp8 h' (by omega) (by omega) (by omega)

end Sol
end Erdos242
