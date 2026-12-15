import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
An elementary case of the parametrization of A² + 3 B² = C³.
The lattice At ≡ Bs (mod C) contains a vector of norm C, found by
pigeonholing in a rectangle. This avoids requiring a Euclidean-domain
instance for the Eisenstein integers.
-/

namespace Erdos672.Cubic

variable {A B C e : ℤ}

theorem co_congr {x y z : ℤ} (hy : IsCoprime x z) (hd : z ∣ y - x) : IsCoprime y z := by
  obtain ⟨a, b, he⟩ := hy
  obtain ⟨u, hu⟩ := hd
  refine ⟨a, b-a*u, ?_⟩
  linear_combination he + a * hu

theorem co_two (hc : ¬2 ∣ C) : IsCoprime 2 C := by
  have : C % 2 = 1 := by omega
  exact ⟨-(C/2), 1, by omega⟩

theorem co_three (hc : ¬3 ∣ C) : IsCoprime 3 C := by
  have : C % 3 = 1 ∨ C % 3 = 2 := by omega
  rcases this with h | h
  · exact ⟨-(C/3), 1, by omega⟩
  · exact ⟨C/3+1, -1, by omega⟩

private theorem rect (c : ℕ) :
    c < ((2*c).sqrt+1) * ((c/2).sqrt+1) := by
  by_cases h : c = 0
  · subst c; decide
  have h1 : 2*c < ((2*c).sqrt+1)^2 := Nat.lt_succ_sqrt' _
  have h2 : c/2 < ((c/2).sqrt+1)^2 := Nat.lt_succ_sqrt' _
  have h3 : c < 2 * ((c/2).sqrt+1)^2 := by omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [Nat.mul_lt_mul_of_lt_of_le' h1 h3.le (by omega)]

private theorem small_vector (A B : ℤ) (hc : 0 < C) :
    ∃ s t : ℤ, C ∣ A*t - B*s ∧ 0 < s^2 + 3*t^2 ∧ s^2 + 3*t^2 < 4*C := by
  let c := C.toNat
  let r := (2*c).sqrt
  let w := (c/2).sqrt
  let I := Fin (r+1) × Fin (w+1)
  let g (z : I) : ℤ := A * z.2.val - B * z.1.val
  let f (z : I) : Fin c := ⟨(g z % C).toNat, by
    have := Int.emod_lt_of_pos (g z) hc
    unfold c; omega⟩
  have hcard : Fintype.card (Fin c) < Fintype.card I := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact rect c
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have ho : g x ≡ g y [ZMOD C] := by
    change g x % C = g y % C
    have hm : (g x % C).toNat = (g y % C).toNat := congrArg Fin.val he
    have h1 := Int.emod_nonneg (g x) hc.ne'
    have h2 := Int.emod_nonneg (g y) hc.ne'
    omega
  let s : ℤ := (y.1.val : ℤ) - x.1.val
  let t : ℤ := (y.2.val : ℤ) - x.2.val
  refine ⟨s, t, ?_, ?_, ?_⟩
  · convert Int.modEq_iff_dvd.mp ho using 1
    unfold g s t; ring
  · have hne : s ≠ 0 ∨ t ≠ 0 := by
      by_contra! h
      apply hxy
      exact Prod.ext (Fin.ext (by unfold s at h; omega)) (Fin.ext (by unfold t at h; omega))
    rcases hne with h | h
    · nlinarith [sq_pos_of_ne_zero h]
    · nlinarith [sq_pos_of_ne_zero h]
  · have hs : s^2 ≤ (r:ℤ)^2 := by
      nlinarith [show -(r:ℤ) ≤ s by unfold s; omega, show s ≤ (r:ℤ) by unfold s; omega]
    have ht : t^2 ≤ (w:ℤ)^2 := by
      nlinarith [show -(w:ℤ) ≤ t by unfold t; omega, show t ≤ (w:ℤ) by unfold t; omega]
    have hu : r*r ≤ 2*c := Nat.sqrt_le _
    have hv : w*w ≤ c/2 := Nat.sqrt_le _
    rw [sq, sq, ← Int.natCast_mul] at hs ht
    rw [sq, sq t]
    unfold c at hu hv
    omega

private theorem sq4 (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [sq, Int.mul_emod]
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

private theorem lattice_reduce (hc : 0 < C) (h2 : ¬2 ∣ C) (h3 : ¬3 ∣ C)
    (hb : IsCoprime B C) (he : A^2 + 3*B^2 = e^2 * C^3) :
    ∃ r v : ℤ, C ∣ A*v - B*r ∧ C = r^2 + 3*v^2 := by
  obtain ⟨s, t, hdiv, hs, hl⟩ := small_vector A B hc
  have ht : C ∣ s^2 + 3*t^2 := by
    apply (hb.symm.pow_right (n := 2)).dvd_of_dvd_mul_left
    have hu := dvd_mul_of_dvd_right hdiv (-(A*t+B*s))
    obtain ⟨m, hm⟩ := hu
    refine ⟨m + t^2 * e^2 * C^2, ?_⟩
    linear_combination hm + t^2 * he
  obtain ⟨k, hk⟩ := ht
  have hkp : 0 < k := pos_of_mul_pos_right (hk ▸ hs) hc.le
  have hkl : k < 4 := (mul_lt_mul_iff_right₀ hc).mp (by linarith)
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨s, t, hdiv, by linarith⟩
  · have h1 := sq4 s
    have h2' := sq4 t
    omega
  · have hd : 3 ∣ s := by
      have h : IsCoprime 3 s → False := by
        intro h
        have h3s : 3 ∣ s^2 := ⟨C-t^2, by linarith⟩
        exact (by decide : ¬(3:ℤ) ∣ 1) (h.pow_right.isUnit_of_dvd h3s).dvd
      by_contra hn; exact h (co_three hn)
    obtain ⟨u, rfl⟩ := hd
    refine ⟨t, -u, ?_, by nlinarith⟩
    apply (co_three h3).symm.dvd_of_dvd_mul_left
    apply hb.symm.dvd_of_dvd_mul_left
    obtain ⟨m, hm⟩ := hdiv
    refine ⟨A*m - t * e^2 * C^2, ?_⟩
    linear_combination A * hm - t * he

private theorem prim {r v : ℤ} (hc : 0 < C)
    (hb : IsCoprime B C) (he : A^2 + 3*B^2 = e^2*C^3)
    (hdiv : C ∣ A*v - B*r) (hr : C = r^2 + 3*v^2) : IsCoprime r C := by
  obtain ⟨z, hz⟩ := hdiv
  have h : B^2 = -z * (A*v+B*r) + e^2*C^2*v^2 := by
    apply (mul_left_cancel₀ hc.ne')
    linear_combination B^2 * hr - (A*v+B*r) * hz + v^2 * he
  have hi : IsCoprime (-z * (A*v+B*r)) C := by
    apply co_congr (hb.pow_left (m := 2))
    exact ⟨-e^2*C*v^2, by linear_combination -h⟩
  have hi' : IsCoprime (2 * B * r) C := by
    apply co_congr hi.of_mul_left_right
    exact ⟨-z, by linear_combination -hz⟩
  exact hi'.of_mul_left_right

private theorem norm_congr {r v P Q : ℤ} (hc : 0 < C) (h2 : ¬2 ∣ C) (h3 : ¬3 ∣ C)
    (hb : IsCoprime B C) (hB : 3 ∣ B) (he : A^2 + 3*B^2 = e^2*C^3)
    (hdiv : C ∣ A*v - B*r) (hr : C = r^2 + 3*v^2)
    (hp : P = r^3 - 9*r*v^2) (hq : Q = 3*r^2*v - 3*v^3)
    (hn : P^2 + 3*Q^2 = C^3) : 3 * C^3 ∣ A*Q - B*P := by
  have hrc := prim hc hb he hdiv hr
  have h1 : IsCoprime (A*Q+B*P) C := by
    have h2' : IsCoprime (8*B*r^3) C :=
      ((co_two h2).pow_left (m := 3)).mul_left hb |>.mul_left hrc.pow_left
    apply co_congr h2'
    obtain ⟨z, hz⟩ := hdiv
    refine ⟨4*r^2*z - A*v - 3*B*r, ?_⟩
    linear_combination A * hq + B * hp + 4*r^2*hz + (A*v + 3*B*r) * hr
  apply ((co_three h3).pow_right).mul_dvd
  · obtain ⟨m, rfl⟩ := hB
    exact ⟨A*(r^2*v-v^3)-m*P, by rw [hq]; ring⟩
  apply h1.symm.pow_left.dvd_of_dvd_mul_right
  refine ⟨e^2 * Q^2 - B^2, ?_⟩
  linear_combination Q^2 * he - B^2 * hn

/-- Extract the cube of an Eisenstein integer. Here the imaginary component
is recorded as the coefficient of `√(-3)`. -/
theorem cube_norm (hc : 0 < C) (h2 : ¬2 ∣ C) (h3 : ¬3 ∣ C)
    (hb : IsCoprime B C) (hB : 3 ∣ B) (he' : e = 1 ∨ e = 2)
    (he : A^2 + 3*B^2 = e^2 * C^3) :
    ∃ r v : ℤ, C = r^2 + 3*v^2 ∧ A = e * (r^3 - 9*r*v^2) ∧ B = e * (3*r^2*v - 3*v^3) := by
  obtain ⟨r, v, hdiv, hr⟩ := lattice_reduce hc h2 h3 hb he
  let P := r^3 - 9*r*v^2
  let Q := 3*r^2*v - 3*v^3
  have hn : P^2 + 3*Q^2 = C^3 := by rw [hr]; unfold P Q; ring
  obtain ⟨u, hu⟩ := norm_congr hc h2 h3 hb hB he hdiv hr rfl rfl hn
  have hsq : (A*P + 3*B*Q)^2 + 3*(A*Q-B*P)^2 = (e*C^3)^2 := by
    calc
      _ = (A^2 + 3*B^2)*(P^2 + 3*Q^2) := by ring
      _ = _ := by rw [he, hn]; ring
  have h0 : u = 0 := by
    by_contra hu'
    rw [hu] at hsq
    have hp : 0 < (C^3)^2 := by positivity
    have ht : 1 ≤ u^2 := by
      rcases lt_or_gt_of_ne hu' with hl | hl
      · nlinarith [show u ≤ -1 by omega]
      · nlinarith [show 1 ≤ u by omega]
    have hd := mul_le_mul_of_nonneg_left ht hp.le
    rcases he' with rfl | rfl <;> nlinarith only [hp, hd, sq_nonneg (A*P + 3*B*Q), hsq]
  rw [h0, mul_zero] at hu
  rw [hu, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sq_eq_sq_iff_eq_or_eq_neg] at hsq
  rcases hsq with hp | hp
  · refine ⟨r, v, hr, ?_, ?_⟩
    · apply mul_right_cancel₀ (show C^3 ≠ 0 by positivity)
      change A * C^3 = e * P * C^3
      linear_combination P * hp + 3*Q * hu - A * hn
    · apply mul_right_cancel₀ (show C^3 ≠ 0 by positivity)
      change B * C^3 = e * Q * C^3
      linear_combination Q * hp - P * hu - B * hn
  · refine ⟨-r, -v, by rw [hr]; ring, ?_, ?_⟩
    · suffices A = -(e*P) by rw [this]; unfold P; ring
      apply mul_right_cancel₀ (show C^3 ≠ 0 by positivity)
      linear_combination P * hp + 3*Q * hu - A * hn
    · suffices B = -(e*Q) by rw [this]; unfold Q; ring
      apply mul_right_cancel₀ (show C^3 ≠ 0 by positivity)
      linear_combination Q * hp - P * hu - B * hn

end Erdos672.Cubic
