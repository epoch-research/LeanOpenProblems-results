import Mathlib
set_option maxHeartbeats 0
/-!
# Unconditional odd-power root-gap inequalities

These algebraic theorems do not assume Darmon--Merel, the specification's
placeholders, or the finite sieve.  In the mathematical note
`Erdos672OddGlobal.md`, the coprime-unit and valuation argument supplies
`w ∣ y-x` and `d = w*v` for a suitable inert part `w` of `d`.  The present
file verifies the resulting inequalities for ANY exponent `l ≥ 2`.
-/

namespace Erdos672OddHeight

/-- Any integer root gap divisible by `w` forces a small normalized step. -/
theorem root_gap {l x w t v h : ℕ}
    (hw : 0 < w) (ht : 0 < t) (hh : h ≤ 2)
    (heq : (x+w*t)^l = x^l + h*(w*v)) :
    l*x^(l-1) ≤ 2*v := by
  have bern := pow_add_mul_le_add_pow (R := ℕ) (a := x) (b := w*t)
    (by omega) (by omega) l
  have hsmall : l*x^(l-1)*(w*t) ≤ h*(w*v) := by
    rw [heq] at bern
    exact Nat.le_of_add_le_add_left bern
  have hprod : (l*x^(l-1))*w ≤ (2*v)*w := by
    calc
      (l*x^(l-1))*w ≤ (l*x^(l-1))*(w*t) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right w ht)
      _ ≤ h*(w*v) := hsmall
      _ ≤ 2*(w*v) := Nat.mul_le_mul_right _ hh
      _ = (2*v)*w := by ring
  exact Nat.le_of_mul_le_mul_right hprod hw

/-- Raising the root inequality preserves the exact height form. -/
theorem height {l x n w v : ℕ}
    (hroot : l*x^(l-1) ≤ 2*v)
    (hterm : n+6*(w*v) ≤ x^l) :
    l^l * (n+6*(w*v))^(l-1) ≤ (2*v)^l := by
  have hp := Nat.pow_le_pow_left hroot l
  have ht := Nat.pow_le_pow_left hterm (l-1)
  have ht' := Nat.mul_le_mul_left (l^l) ht
  have heq : (l*x^(l-1))^l = l^l * (x^l)^(l-1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (l-1) l]
  rw [heq] at hp
  exact ht'.trans hp

/-- The central-index height forces a strong splitting-part inequality. -/
theorem normalized_step_lower_bound {l n w v : ℕ}
    (hl : 2 ≤ l) (hn : 0 < n) (_hw : 0 < w) (hv : 0 < v)
    (hh : l^l * (n+6*(w*v))^(l-1) ≤ (2*v)^l) :
    l^l*(3*w)^(l-1) < 2*v := by
  have hexp : l-1 ≠ 0 := by omega
  have hbase : 6*(w*v) < n+6*(w*v) := by omega
  have hp := Nat.pow_lt_pow_left hbase hexp
  have hlpos : 0 < l^l := Nat.pow_pos (by omega)
  have hmult := (Nat.mul_lt_mul_left hlpos).mpr hp
  have hstrict := hmult.trans_le hh
  have htwo : 0 < 2^(l-1) * v^(l-1) := by positivity
  have id1 : l^l * (6*(w*v))^(l-1) =
      (l^l*(3*w)^(l-1))*(2^(l-1)*v^(l-1)) := by
    rw [show 6*(w*v) = (3*w)*(2*v) by ring, mul_pow, mul_pow]
    ring
  have id2 : (2*v)^l = (2*v)*(2^(l-1)*v^(l-1)) := by
    have hls : l-1+1 = l := by omega
    conv_lhs => rw [← hls, pow_succ]
    rw [mul_pow]
    ring
  rw [id1, id2] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- A close pair of actual powers implies both normalized-step inequalities,
    once the divisibility of the root gap by `w` is established. -/
theorem central_pair_bound {l n d i j x y w v : ℕ}
    (hl : 2 ≤ l) (hn : 0 < n) (hd : 0 < d)
    (hi : 6 ≤ i) (hij : i < j) (hclose : j-i ≤ 2)
    (hw : 0 < w) (hfactor : d = w*v) (hwd : w ∣ y-x)
    (hxi : n+i*d = x^l) (hyj : n+j*d = y^l) :
    l^l * (n+6*d)^(l-1) ≤ (2*v)^l ∧
      l^l*(3*w)^(l-1) < 2*v := by
  have hp : x^l < y^l := by
    rw [← hxi, ← hyj]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) n
  have hxy : x < y := (Nat.pow_lt_pow_iff_left (by omega : l ≠ 0)).mp hp
  obtain ⟨t, ht⟩ := hwd
  have htpos : 0 < t := by
    by_contra hz
    have hz' : t = 0 := by omega
    simp [hz'] at ht
    omega
  have hy : y = x+w*t := by omega
  have hdecomp : n+j*d = (n+i*d)+(j-i)*d := by
    have hindex : i+(j-i)=j := Nat.add_sub_of_le (Nat.le_of_lt hij)
    calc
      n+j*d = n+(i+(j-i))*d := by rw [hindex]
      _ = (n+i*d)+(j-i)*d := by ring
  have hgap : (x+w*t)^l = x^l+(j-i)*(w*v) := by
    rw [← hy, ← hyj, hdecomp, hxi, hfactor]
  have hr := root_gap hw htpos hclose hgap
  have hterm : n+6*(w*v) ≤ x^l := by
    rw [← hxi, ← hfactor]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d hi) n
  have hheight := height hr hterm
  have hv : 0 < v := by
    rw [hfactor] at hd
    by_contra hv0
    have : v = 0 := by omega
    simp [this] at hd
  have hb := normalized_step_lower_bound hl hn hw hv hheight
  constructor
  · simpa [hfactor] using hheight
  · exact hb

/-- Explicit seventh-power instance.  The finite sieve and the elementary
prime-order argument producing its hypotheses are separate mathematical
inputs; this lemma itself uses neither. -/
theorem seventh_central_pair_forces_huge_split
    {n d i j x y w v : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hi : 6 ≤ i) (hij : i < j)
    (hclose : j-i ≤ 2) (hw : 6 ≤ w) (hfactor : d = w*v)
    (hwd : w ∣ y-x) (hxi : n+i*d = x^7) (hyj : n+j*d = y^7) :
    14005264494817 ≤ v := by
  have hh := (central_pair_bound (l := 7) (by decide) hn hd hi hij hclose
    (by omega) hfactor hwd hxi hyj).2
  have hp : (3*6 : ℕ)^6 ≤ (3*w)^6 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hw) 6
  have hc := Nat.mul_le_mul_left (7^7) hp
  norm_num at hh hc
  omega

/-- With cube exponent, inert part at least two, and reduced splitting part
at most three, even one such central pair is impossible. -/
theorem cube_central_pair_impossible_of_small_split
    {n d i j x y w v : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hi : 6 ≤ i) (hij : i < j)
    (hclose : j-i ≤ 2) (hw : 2 ≤ w) (hv : v ≤ 3)
    (hfactor : d = w*v) (hwd : w ∣ y-x)
    (hxi : n+i*d = x^3) (hyj : n+j*d = y^3) : False := by
  have hh := (central_pair_bound (l := 3) (by decide) hn hd hi hij hclose
    (by omega) hfactor hwd hxi hyj).2
  have hp : (3*2 : ℕ)^2 ≤ (3*w)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hw) 2
  have hc := Nat.mul_le_mul_left (3^3) hp
  norm_num at hh hc
  omega

/-- Quantitative cube instance of the same central-pair bound. -/
theorem cube_central_pair_forces_large_split
    {n d i j x y w v : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hi : 6 ≤ i) (hij : i < j)
    (hclose : j-i ≤ 2) (hw : 2 ≤ w) (hfactor : d = w*v)
    (hwd : w ∣ y-x) (hxi : n+i*d = x^3) (hyj : n+j*d = y^3) :
    487 ≤ v := by
  have hh := (central_pair_bound (l := 3) (by decide) hn hd hi hij hclose
    (by omega) hfactor hwd hxi hyj).2
  have hp : (3*2 : ℕ)^2 ≤ (3*w)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hw) 2
  have hc := Nat.mul_le_mul_left (3^3) hp
  norm_num at hh hc
  omega

/-- Arithmetic conversion when the cube splitting part has `v = 3*p`. -/
theorem cube_split_part_arithmetic {v p : ℕ} (hv : 487 ≤ v)
    (h : v = 3*p) : 163 ≤ p := by omega

/-- Arithmetic conversion when the seventh-power splitting part has `v ≤ 7*p`. -/
theorem seventh_split_part_arithmetic {v p : ℕ} (hv : 14005264494817 ≤ v)
    (h : v ≤ 7*p) : 2000752070689 ≤ p := by omega

#print axioms root_gap
#print axioms height
#print axioms normalized_step_lower_bound
#print axioms central_pair_bound
#print axioms seventh_central_pair_forces_huge_split
#print axioms cube_central_pair_impossible_of_small_split
#print axioms cube_central_pair_forces_large_split
#print axioms cube_split_part_arithmetic
#print axioms seventh_split_part_arithmetic
end Erdos672OddHeight
