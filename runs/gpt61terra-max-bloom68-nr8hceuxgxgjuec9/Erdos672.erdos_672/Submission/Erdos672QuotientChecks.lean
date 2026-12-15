import Submission.Erdos672Attack
import Mathlib.Tactic.NormNum.IsSquare

/-!
Exact algebraic checks for the Erdős 672 symmetry quotients.
These are partial results, not a witness or a proof of unrestricted nonexistence.
The specification placeholders are not used; `#print axioms` records dependencies.
-/

namespace Erdos672QuotientChecks
open scoped BigOperators

/-- Six consecutive terms map to a rational point on a 2-torsion cubic. -/
theorem six_square_quotient_identity (t : ℚ) :
    t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5) =
      ((t+1)*(t+4))*(((t+1)*(t+4))+2)*(((t+1)*(t+4))-4) := by
  ring

/-- Reflection around the midpoint of six terms. -/
theorem six_reflection_identity (t : ℚ) :
    64*(t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)) =
      ((2*t+5)^2-1)*((2*t+5)^2-9)*((2*t+5)^2-25) := by
  ring

/-- The degree-eight reflection quotient. -/
theorem eight_reflection_identity (t : ℚ) :
    256*(t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)) =
      ((2*t+7)^2-1)*((2*t+7)^2-9)*((2*t+7)^2-25)*((2*t+7)^2-49) := by
  ring

/-- Reflection around the midpoint of ten terms. -/
theorem ten_reflection_identity (t : ℚ) :
    1024*(t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*(t+8)*(t+9)) =
      ((2*t+9)^2-1)*((2*t+9)^2-9)*((2*t+9)^2-25)*
      ((2*t+9)^2-49)*((2*t+9)^2-81) := by
  ring

/-- The ten-term genus-two quotient has a rational point that cannot lift. -/
theorem ten_quotient_point_not_lift :
    (25 : ℚ) < 41 ∧ (41 : ℚ) < 49 ∧
      (2560 : ℚ)^2 = (41-1)*(41-9)*(41-25)*(41-49)*(41-81) ∧
      ¬ IsSquare (41 : ℚ) := by
  norm_num

/-- The exact pairwise elliptic quotient used in the ten-term lift sieve. -/
theorem ten_pair_elliptic_map (s z a b d : ℚ) :
    (d^2*s*z)^2 - (d*s^2)*(d*s^2-d*a)*(d*s^2-d*b) =
      -d^3*s^2*((s^2-a)*(s^2-b)-d*z^2) := by
  ring

/-- Reflection around the midpoint of twelve terms. -/
theorem twelve_reflection_identity (t : ℚ) :
    4096*(t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*(t+8)*(t+9)*(t+10)*(t+11)) =
      ((2*t+11)^2-1)*((2*t+11)^2-9)*((2*t+11)^2-25)*
      ((2*t+11)^2-49)*((2*t+11)^2-81)*((2*t+11)^2-121) := by
  ring

/-- Reflection around the midpoint of fourteen terms. -/
theorem fourteen_reflection_identity (t : ℚ) :
    16384*(t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*
      (t+8)*(t+9)*(t+10)*(t+11)*(t+12)*(t+13)) =
      ((2*t+13)^2-1)*((2*t+13)^2-9)*((2*t+13)^2-25)*
      ((2*t+13)^2-49)*((2*t+13)^2-81)*((2*t+13)^2-121)*
      ((2*t+13)^2-169) := by
  ring

/-- The genus-three quotient point is not a rational lift and lies below the positive-start chamber. -/
theorem fourteen_quotient_point_not_lift :
    (25 : ℚ) < 37 ∧ (37 : ℚ) < 49 ∧
      (266112 : ℚ)^2 = (37-1)*(37-9)*(37-25)*(37-49)*(37-81)*(37-121)*(37-169) ∧
      ¬ IsSquare (37 : ℚ) := by
  norm_num

/-- Reflection around the midpoint of sixteen terms. -/
theorem sixteen_reflection_identity (t : ℚ) :
    65536*(t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*
      (t+8)*(t+9)*(t+10)*(t+11)*(t+12)*(t+13)*(t+14)*(t+15)) =
      ((2*t+15)^2-1)*((2*t+15)^2-9)*((2*t+15)^2-25)*
      ((2*t+15)^2-49)*((2*t+15)^2-81)*((2*t+15)^2-121)*
      ((2*t+15)^2-169)*((2*t+15)^2-225) := by
  ring

/-- Reflection around the midpoint of eighteen terms.  This is only the algebraic quotient identity. -/
theorem eighteen_reflection_identity (t : ℚ) :
    262144*(t*(t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*(t+8)*
      (t+9)*(t+10)*(t+11)*(t+12)*(t+13)*(t+14)*(t+15)*(t+16)*(t+17)) =
      ((2*t+17)^2-1)*((2*t+17)^2-9)*((2*t+17)^2-25)*
      ((2*t+17)^2-49)*((2*t+17)^2-81)*((2*t+17)^2-121)*
      ((2*t+17)^2-169)*((2*t+17)^2-225)*((2*t+17)^2-289) := by
  ring

/-- Clearing denominators in the monic genus-three model of the sixteen-term quotient. -/
theorem sixteen_monic_transform_identity (x : ℚ) :
    (8*x+151200)*151200*(-16*x+151200)*(-40*x+151200)*
      (-72*x+151200)*(-112*x+151200)*(-160*x+151200)*(-216*x+151200) =
      464486400^2*(x+18900)*(x-700)*(x-945)*(x-1350)*(x-2100)*(x-3780)*(x-9450) := by
  ring

/-- The point corresponding to the centered signed sixteen-term progression. -/
theorem sixteen_centered_quotient_point :
    (347634787500000 : ℚ)^2 = (2100)*(-17500)*(-17745)*(-18150)*
      (-18900)*(-20580)*(-26250) ∧
      (9 : ℚ)+151200/(-16800) = 0 := by
  norm_num

/-- Clearing denominators in the monic genus-two model of the twelve-term quotient. -/
theorem twelve_monic_transform_identity (x : ℚ) :
    (24*x-1344)*(16*x-1344)*(-1344)*(-24*x-1344)*(-56*x-1344)*(-96*x-1344) =
      258048^2*(x+56)*(x+24)*(x+14)*(x-56)*(x-84) := by
  ring

/-- Two rational points on that quotient; their existence is not an AP witness. -/
theorem twelve_quotient_points :
    (9408 : ℚ)^2 = 56*24*14*(-56)*(-84) ∧
      (9600 : ℚ)^2 = 12*(-20)*(-30)*(-100)*(-128) ∧
      ¬ IsSquare (611/11 : ℚ) := by
  norm_num

/-- Clearing denominators for the other six-term elliptic quotient. -/
theorem six_companion_map_numerator (u : ℚ) :
    (-225 : ℚ)^3*u + 259*225^2*u^2 - 7875*225*u^3 + 50625*u^4 =
      225^2*u*(u-1)*(u-9)*(u-25) := by
  ring

/-- The other six-term quotient has a positive-interval point that does not lift. -/
theorem six_companion_point_not_lift :
    (405/13 : ℚ) > 25 ∧
      (-60480/169 : ℚ)^2 = (405/13)*(405/13-1)*(405/13-9)*(405/13-25) ∧
      ¬ IsSquare (405/13 : ℚ) := by
  norm_num

/-- Clearing the denominator in the eight-term quartic-to-cubic map. -/
theorem eight_elliptic_map_numerator (u : ℚ) :
    (-9216 : ℚ)^3*(u-1) + 1728*9216^2*(u-1)^2 -
      737280*9216*(u-1)^3 + 84934656*(u-1)^4 =
        9216^2*(u-1)*(u-9)*(u-25)*(u-49) := by
  ring

/-- The second involution on the eight-term curve gives a genus-two quotient. -/
theorem eight_companion_quotient_identity (s v : ℚ) :
    (s*v)^2 - s^2*(s^2-1)*(s^2-9)*(s^2-25)*(s^2-49) =
      s^2*(v^2-(s^2-1)*(s^2-9)*(s^2-25)*(s^2-49)) := by
  ring

/-- The coefficient obstruction to an elliptic factor of the p=29 polynomial. -/
theorem eight_companion_frobenius_factor (a x : ℚ) :
    (x^2-a*x+29)*(x^2+a*x+29) = x^4+(58-a^2)*x^2+841 := by
  ring

theorem eight_companion_no_elliptic_factor_coefficient (a : ℚ) :
    58-a^2 ≠ -10 := by
  intro h
  have hn : ¬ IsSquare (68 : ℚ) := by norm_num
  apply hn
  refine ⟨a, ?_⟩
  nlinarith

/-- Clearing the denominator in the six-term cubic-to-elliptic map. -/
theorem six_cubic_elliptic_map_numerator (u v : ℚ) :
    36*(13-u)^2*(u-1)-27*v^3-9*(u-1)^3 =
      27*((u-1)*(u-9)*(u-25)-v^3) := by
  ring

/-- This point on the eight-term elliptic quotient is NOT a lift. -/
theorem eight_quotient_point_not_lift :
    (73 : ℚ)>49 ∧ (2304 : ℚ)^2 = (73-1)*(73-9)*(73-25)*(73-49) ∧
      ¬ IsSquare (73 : ℚ) := by
  norm_num

/-- Likewise for the six-term cubic quotient, even though U lies beyond 25. -/
theorem six_cubic_quotient_point_not_lift :
    (3119 / 119 : ℚ)>25 ∧
      (960 / 119 : ℚ)^3 = (3119/119-1)*(3119/119-9)*(3119/119-25) ∧
      ¬ IsSquare (3119 / 119 : ℚ) := by
  norm_num

/-- A positive rational triple of *paired products* with a cube product. -/
theorem six_pair_norm_identity :
    (0 : ℚ) < 36/119 ∧
    (512/119 : ℚ) = 36/119+4 ∧ (750/119 : ℚ) = 36/119+6 ∧
    (36/119 : ℚ)*(512/119)*(750/119) = (240/119)^3 := by
  norm_num

/-- The discriminant required to lift those paired products is not a square. -/
theorem six_pair_discriminant_not_square :
    ¬ IsSquare (25+4*(36/119) : ℚ) := by
  norm_num

/-- Thus the exact cubic identity does not come from any rational AP start. -/
theorem six_pair_no_rational_start (t : ℚ) :
    t*(t+5) ≠ 36/119 := by
  intro h
  apply six_pair_discriminant_not_square
  refine ⟨2*t+5, ?_⟩
  nlinarith

/-- Exhaustive kernel-checked residue tables used in the two 2-isogeny descents.
They verify the finite congruences only, not the elliptic-rank formula. -/
def cubicDescentResidue27 (a b : Fin 27) : ℤ :=
  (3*(a.val:ℤ)^4 - 18*(a.val:ℤ)^2*(b.val:ℤ)^2 - 9*(b.val:ℤ)^4) % 27

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cubic_descent_quartic_residues27 : ∀ a b : Fin 27,
    (a.val % 3 ≠ 0 ∨ b.val % 3 ≠ 0) →
      cubicDescentResidue27 a b = 3 ∨ cubicDescentResidue27 a b = 12 ∨
      cubicDescentResidue27 a b = 18 ∨ cubicDescentResidue27 a b = 21 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem squares_avoid_cubic_residues27 : ∀ z : Fin 27,
    ((z.val:ℤ)^2)%27 ≠ 3 ∧ ((z.val:ℤ)^2)%27 ≠ 12 ∧
    ((z.val:ℤ)^2)%27 ≠ 18 ∧ ((z.val:ℤ)^2)%27 ≠ 21 := by
  decide


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cubic_descent_obstructed27 (a b z : Fin 27)
    (hp : a.val % 3 ≠ 0 ∨ b.val % 3 ≠ 0) :
    ((z.val:ℤ)^2)%27 ≠ cubicDescentResidue27 a b := by
  have hs := squares_avoid_cubic_residues27 z
  have hv := cubic_descent_quartic_residues27 a b hp
  rcases hv with h | h | h | h <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem six_square_descent_residues3 : ∀ a b : Fin 3,
    (a.val ≠ 0 ∨ b.val ≠ 0) →
    (2*(a.val:ℤ)^4-2*(a.val:ℤ)^2*(b.val:ℤ)^2-4*(b.val:ℤ)^4)%3=2 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem six_square_descent_residues16 : ∀ a b : Fin 16,
    (a.val % 2 ≠ 0 ∨ b.val % 2 ≠ 0) →
    (((2*(a.val:ℤ)^4+4*(a.val:ℤ)^2*(b.val:ℤ)^2+18*(b.val:ℤ)^4)%16=2) ∨
     ((2*(a.val:ℤ)^4+4*(a.val:ℤ)^2*(b.val:ℤ)^2+18*(b.val:ℤ)^4)%16=8)) ∧
    (((3*(a.val:ℤ)^4+4*(a.val:ℤ)^2*(b.val:ℤ)^2+12*(b.val:ℤ)^4)%16=3) ∨
     ((3*(a.val:ℤ)^4+4*(a.val:ℤ)^2*(b.val:ℤ)^2+12*(b.val:ℤ)^4)%16=12)) := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem squares_avoid_six_descent_residues16 : ∀ z : Fin 16,
   ((z.val:ℤ)^2)%16 ≠ 2 ∧ ((z.val:ℤ)^2)%16 ≠ 8 ∧
   ((z.val:ℤ)^2)%16 ≠ 3 ∧ ((z.val:ℤ)^2)%16 ≠ 12 := by
  decide

def residueFin27 (m : ℤ) : Fin 27 :=
  ⟨(m % 27).toNat, by
    have h0 := Int.emod_nonneg m (by norm_num : (27:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos m (by norm_num : (0:ℤ) < 27)
    omega⟩

lemma residueFin27_val (m : ℤ) : ((residueFin27 m).val : ℤ) = m % 27 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))

lemma residueFin27_modEq (m : ℤ) : ((residueFin27 m).val : ℤ) ≡ m [ZMOD 27] := by
  rw [Int.ModEq, residueFin27_val, Int.emod_emod]

lemma residueFin27_ne3 (m : ℤ) (h : m % 3 ≠ 0) : (residueFin27 m).val % 3 ≠ 0 := by
  intro hzero
  have hm := Int.ModEq.of_dvd (by norm_num : (3:ℤ) ∣ 27) (residueFin27_modEq m)
  rw [Int.ModEq] at hm
  have hzero' : ((residueFin27 m).val : ℤ) % 3 = 0 := by exact_mod_cast hzero
  rw [hzero'] at hm
  exact h hm.symm

/-- Integer form of the local obstruction for the 2-isogeny class 3. -/
theorem cubic_descent_integer_obstruction (m n z : ℤ)
    (hp : m % 3 ≠ 0 ∨ n % 3 ≠ 0) :
    z^2 ≠ 3*m^4-18*m^2*n^2-9*n^4 := by
  let a := residueFin27 m
  let b := residueFin27 n
  let c := residueFin27 z
  have hp' : a.val % 3 ≠ 0 ∨ b.val % 3 ≠ 0 := by
    rcases hp with hm | hn
    · exact Or.inl (residueFin27_ne3 m hm)
    · exact Or.inr (residueFin27_ne3 n hn)
  have hm := residueFin27_modEq m
  have hn := residueFin27_modEq n
  have hz := residueFin27_modEq z
  have hsmall := cubic_descent_obstructed27 a b c hp'
  intro heq
  have hleft : ((c.val:ℤ)^2)%27 = (z^2)%27 := hz.pow 2
  have hq :
      3*(a.val:ℤ)^4 - 18*(a.val:ℤ)^2*(b.val:ℤ)^2 - 9*(b.val:ℤ)^4 ≡
        3*m^4-18*m^2*n^2-9*n^4 [ZMOD 27] := by
    exact (((Int.ModEq.refl 3).mul (hm.pow 4)).sub
      (((Int.ModEq.refl 18).mul (hm.pow 2)).mul (hn.pow 2))).sub
      ((Int.ModEq.refl 9).mul (hn.pow 4))
  apply hsmall
  dsimp [cubicDescentResidue27]
  calc
    ((c.val:ℤ)^2)%27 = (z^2)%27 := hleft
    _ = (3*m^4-18*m^2*n^2-9*n^4)%27 := by rw [heq]
    _ = (3*(a.val:ℤ)^4 - 18*(a.val:ℤ)^2*(b.val:ℤ)^2 - 9*(b.val:ℤ)^4)%27 := hq.symm

def intResidue (N : ℕ) (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % (N:ℤ)).toNat, by
    have hpos : (0:ℤ) < N := by exact_mod_cast hN
    have hne : (N:ℤ) ≠ 0 := ne_of_gt hpos
    have h0 := Int.emod_nonneg x hne
    have h1 := Int.emod_lt_of_pos x hpos
    omega⟩

lemma intResidue_val (N : ℕ) (hN : 0 < N) (x : ℤ) :
    ((intResidue N hN x).val : ℤ) = x % (N:ℤ) := by
  have hpos : (0:ℤ) < N := by exact_mod_cast hN
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hpos))

lemma intResidue_modEq (N : ℕ) (hN : 0 < N) (x : ℤ) :
    ((intResidue N hN x).val : ℤ) ≡ x [ZMOD (N:ℤ)] := by
  rw [Int.ModEq, intResidue_val, Int.emod_emod]

lemma intResidue_ne_mod (N : ℕ) (hN : 0 < N) (p : ℕ) (hdiv : (p:ℤ) ∣ (N:ℤ))
    (x : ℤ) (h : x % (p:ℤ) ≠ 0) : (intResidue N hN x).val % p ≠ 0 := by
  intro hzero
  have hm := Int.ModEq.of_dvd hdiv (intResidue_modEq N hN x)
  rw [Int.ModEq] at hm
  have hzero' : ((intResidue N hN x).val : ℤ) % (p:ℤ) = 0 := by exact_mod_cast hzero
  rw [hzero'] at hm
  exact h hm.symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem square_mod3_avoids : ∀ c : Fin 3, ((c.val:ℤ)^2)%3 ≠ 2 := by
  decide

/-- The class-2 homogeneous quartic for the six-square 2-isogeny descent. -/
theorem six_square_integer_obstruction3 (m n z : ℤ)
    (hp : m % 3 ≠ 0 ∨ n % 3 ≠ 0) :
    z^2 ≠ 2*m^4-2*m^2*n^2-4*n^4 := by
  let a := intResidue 3 (by decide) m
  let b := intResidue 3 (by decide) n
  let c := intResidue 3 (by decide) z
  have hp' : a.val ≠ 0 ∨ b.val ≠ 0 := by
    rcases hp with hm | hn
    · left
      have h := intResidue_ne_mod 3 (by decide) 3 (by norm_num) m hm
      simpa [a, Nat.mod_eq_of_lt (intResidue 3 (by decide) m).isLt] using h
    · right
      have h := intResidue_ne_mod 3 (by decide) 3 (by norm_num) n hn
      simpa [b, Nat.mod_eq_of_lt (intResidue 3 (by decide) n).isLt] using h
  have hm := intResidue_modEq 3 (by decide) m
  have hn := intResidue_modEq 3 (by decide) n
  have hz := intResidue_modEq 3 (by decide) z
  have hleft : ((c.val:ℤ)^2)%3 = (z^2)%3 := hz.pow 2
  have hq :
      2*(a.val:ℤ)^4 - 2*(a.val:ℤ)^2*(b.val:ℤ)^2 - 4*(b.val:ℤ)^4 ≡
        2*m^4-2*m^2*n^2-4*n^4 [ZMOD 3] := by
    exact (((Int.ModEq.refl 2).mul (hm.pow 4)).sub
      (((Int.ModEq.refl 2).mul (hm.pow 2)).mul (hn.pow 2))).sub
      ((Int.ModEq.refl 4).mul (hn.pow 4))
  intro heq
  have hs := square_mod3_avoids c
  have hv := six_square_descent_residues3 a b hp'
  apply hs
  calc
    ((c.val:ℤ)^2)%3 = (z^2)%3 := hleft
    _ = (2*m^4-2*m^2*n^2-4*n^4)%3 := by rw [heq]
    _ = (2*(a.val:ℤ)^4-2*(a.val:ℤ)^2*(b.val:ℤ)^2-4*(b.val:ℤ)^4)%3 := hq.symm
    _ = 2 := hv

/-- The class-2 and class-3 quartics for the partner isogeny both fail mod 16. -/
theorem six_square_integer_obstructions16 (m n z : ℤ)
    (hp : m % 2 ≠ 0 ∨ n % 2 ≠ 0) :
    z^2 ≠ 2*m^4+4*m^2*n^2+18*n^4 ∧
    z^2 ≠ 3*m^4+4*m^2*n^2+12*n^4 := by
  let a := intResidue 16 (by decide) m
  let b := intResidue 16 (by decide) n
  let c := intResidue 16 (by decide) z
  have hp' : a.val % 2 ≠ 0 ∨ b.val % 2 ≠ 0 := by
    rcases hp with hm | hn
    · exact Or.inl (intResidue_ne_mod 16 (by decide) 2 (by norm_num) m hm)
    · exact Or.inr (intResidue_ne_mod 16 (by decide) 2 (by norm_num) n hn)
  have hm := intResidue_modEq 16 (by decide) m
  have hn := intResidue_modEq 16 (by decide) n
  have hz := intResidue_modEq 16 (by decide) z
  have hleft : ((c.val:ℤ)^2)%16 = (z^2)%16 := hz.pow 2
  have hq2 :
      2*(a.val:ℤ)^4 + 4*(a.val:ℤ)^2*(b.val:ℤ)^2 + 18*(b.val:ℤ)^4 ≡
        2*m^4+4*m^2*n^2+18*n^4 [ZMOD 16] := by
    exact (((Int.ModEq.refl 2).mul (hm.pow 4)).add
      (((Int.ModEq.refl 4).mul (hm.pow 2)).mul (hn.pow 2))).add
      ((Int.ModEq.refl 18).mul (hn.pow 4))
  have hq3 :
      3*(a.val:ℤ)^4 + 4*(a.val:ℤ)^2*(b.val:ℤ)^2 + 12*(b.val:ℤ)^4 ≡
        3*m^4+4*m^2*n^2+12*n^4 [ZMOD 16] := by
    exact (((Int.ModEq.refl 3).mul (hm.pow 4)).add
      (((Int.ModEq.refl 4).mul (hm.pow 2)).mul (hn.pow 2))).add
      ((Int.ModEq.refl 12).mul (hn.pow 4))
  have hv := six_square_descent_residues16 a b hp'
  have hs := squares_avoid_six_descent_residues16 c
  constructor <;> intro heq
  · have hmatch : ((c.val:ℤ)^2)%16 =
        (2*(a.val:ℤ)^4+4*(a.val:ℤ)^2*(b.val:ℤ)^2+18*(b.val:ℤ)^4)%16 := by
      calc
        _ = (z^2)%16 := hleft
        _ = (2*m^4+4*m^2*n^2+18*n^4)%16 := by rw [heq]
        _ = _ := hq2.symm
    rcases hv.1 with h | h <;> omega
  · have hmatch : ((c.val:ℤ)^2)%16 =
        (3*(a.val:ℤ)^4+4*(a.val:ℤ)^2*(b.val:ℤ)^2+12*(b.val:ℤ)^4)%16 := by
      calc
        _ = (z^2)%16 := hleft
        _ = (3*m^4+4*m^2*n^2+12*n^4)%16 := by rw [heq]
        _ = _ := hq3.symm
    rcases hv.2 with h | h <;> omega

/-- The plane cubic for three cubes in AP maps to `Y²=X³-27`. -/
theorem three_cubes_map_numerator (u v : ℚ) :
    81*(u-v)^2*(u+v)-216+27*(u+v)^3 = 108*(u^3+v^3-2) := by
  ring

/-- Three symmetric index-pair products are themselves in AP. -/
theorem six_sparse_cubic_blocks_identity (n d : ℚ) :
    2*((n+3*d)*(n+10*d)) = n*(n+9*d)+(n+5*d)*(n+12*d) ∧
      (n+3*d)*(n+10*d)-n*(n+9*d) = 4*n*d+30*d^2 := by
  constructor <;> ring

/-- With a positive start and step, this pair-product AP is nonconstant. -/
theorem six_sparse_cubic_blocks_step_pos (n d : ℚ) (hn : 0 < n) (hd : 0 < d) :
    0 < 4*n*d+30*d^2 := by
  positivity

/-- A second sparse six-index block gives three pair-products in AP. -/
theorem other_six_sparse_cubic_blocks_identity (n d : ℚ) :
    2*((n+6*d)*(n+15*d)) = (n+9*d)*(n+10*d)+(n+5*d)*(n+18*d) ∧
      (n+6*d)*(n+15*d)-(n+9*d)*(n+10*d) = 2*n*d := by
  constructor <;> ring

/-- The second pair-product AP is also nonconstant for positive start and step. -/
theorem other_six_sparse_cubic_blocks_step_pos (n d : ℚ) (hn : 0 < n) (hd : 0 < d) :
    0 < 2*n*d := by
  positivity

/-- The tempting symmetric signed progression is not a positive progression. -/
theorem signed_eight_product :
    (-7 : ℤ)*(-5)*(-3)*(-1)*1*3*5*7 = 105^2 := by
  norm_num

/-- A centered length-twelve square product exists only as a signed example. -/
theorem signed_twelve_product :
    (-11 : ℤ)*(-9)*(-7)*(-5)*(-3)*(-1)*1*3*5*7*9*11 = 10395^2 := by
  norm_num

/-- The centered sixteen-term square product is signed, hence not a witness. -/
theorem signed_sixteen_product :
    (-15 : ℤ)*(-13)*(-11)*(-9)*(-7)*(-5)*(-3)*(-1)*
      1*3*5*7*9*11*13*15 = 2027025^2 := by
  norm_num

/-- The finite CRT example satisfies the selected congruences for every index. -/
theorem crt_term_congruences (i : ℕ) :
    (3241+270*i)%2=1 ∧ (3241+270*i)%27=1 ∧ (3241+270*i)%5=1 := by
  omega

/-- The example's product is not any nontrivial power: its 7-valuation is one. -/
theorem crt_example_not_a_power (l q : ℕ) (hl : 1 < l) :
    (∏ i ∈ Finset.range 6, (3241+i*270)) ≠ q^l := by
  apply Erdos672Attack.ap_prod_ne_pow_of_large_singleton
    (n := 3241) (d := 270) (k := 6) (i := 0) (p := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) l hl q

#print axioms six_square_quotient_identity
#print axioms six_reflection_identity
#print axioms eight_reflection_identity
#print axioms ten_reflection_identity
#print axioms ten_quotient_point_not_lift
#print axioms ten_pair_elliptic_map
#print axioms twelve_reflection_identity
#print axioms fourteen_reflection_identity
#print axioms fourteen_quotient_point_not_lift
#print axioms sixteen_reflection_identity
#print axioms eighteen_reflection_identity
#print axioms sixteen_monic_transform_identity
#print axioms sixteen_centered_quotient_point
#print axioms twelve_monic_transform_identity
#print axioms twelve_quotient_points
#print axioms six_companion_map_numerator
#print axioms six_companion_point_not_lift
#print axioms eight_elliptic_map_numerator
#print axioms eight_companion_quotient_identity
#print axioms eight_companion_frobenius_factor
#print axioms eight_companion_no_elliptic_factor_coefficient
#print axioms six_cubic_elliptic_map_numerator
#print axioms eight_quotient_point_not_lift
#print axioms six_cubic_quotient_point_not_lift
#print axioms six_pair_norm_identity
#print axioms six_pair_discriminant_not_square
#print axioms six_pair_no_rational_start
#print axioms cubic_descent_quartic_residues27
#print axioms squares_avoid_cubic_residues27
#print axioms cubic_descent_obstructed27
#print axioms six_square_descent_residues3
#print axioms six_square_descent_residues16
#print axioms squares_avoid_six_descent_residues16
#print axioms cubic_descent_integer_obstruction
#print axioms six_square_integer_obstruction3
#print axioms six_square_integer_obstructions16
#print axioms three_cubes_map_numerator
#print axioms six_sparse_cubic_blocks_identity
#print axioms six_sparse_cubic_blocks_step_pos
#print axioms other_six_sparse_cubic_blocks_identity
#print axioms other_six_sparse_cubic_blocks_step_pos
#print axioms signed_eight_product
#print axioms signed_twelve_product
#print axioms signed_sixteen_product
#print axioms crt_term_congruences
#print axioms crt_example_not_a_power

end Erdos672QuotientChecks
