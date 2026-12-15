import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-!
# Local cube roots from elementary congruences

For p ≠ 3, a 1-unit is a cube in ℤ_p; for p=3, every 1+27x is a cube.
The proofs use Mathlib's version of Hensel's lemma and no assumptions about
Erdős 672.
-/

open Polynomial

namespace Erdos672CubicHensel

set_option maxHeartbeats 2000000

theorem cube_of_hensel_bound {p : ℕ} [Fact p.Prime] (u : ℤ_[p])
    (h : ‖1-u‖ < ‖(3 : ℤ_[p])‖^2) : ∃ z : ℤ_[p], z^3 = u := by
  let F : Polynomial ℤ_[p] := X^3 - C u
  have hval : F.aeval (1 : ℤ_[p]) = 1-u := by simp [F]
  have hder : F.derivative.aeval (1 : ℤ_[p]) = 3 := by simp [F]; norm_num
  have hh : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖^2 := by
    simpa only [hval, hder] using h
  obtain ⟨z, hz, _⟩ := hensels_lemma hh
  refine ⟨z, ?_⟩
  have hz' : z^3-u = 0 := by simpa [F] using hz
  exact sub_eq_zero.mp hz'

theorem cube_one_add_of_ne_three {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) (x : ℤ_[p]) :
    ∃ z : ℤ_[p], z^3 = 1 + (p : ℤ_[p])*x := by
  have hp : p.Prime := Fact.out
  have hnd : ¬p ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h1 | h3
    · exact hp.ne_one h1
    · exact hp3 h3
  have hcop : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr hnd
  have hnorm3 : ‖(3 : ℤ_[p])‖ = 1 := by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p:=p) (n:=3)).mpr hcop
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnormp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ hpR
  have hxnorm : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  have hmul : ‖(p : ℤ_[p])*x‖ ≤ ‖(p : ℤ_[p])‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg (p : ℤ_[p]), norm_nonneg x]
  apply cube_of_hensel_bound
  rw [hnorm3]
  norm_num only [one_pow]
  simpa using lt_of_le_of_lt hmul hnormp

theorem cube_one_add_twenty_seven (x : ℤ_[3]) :
    ∃ z : ℤ_[3], z^3 = 1 + (27 : ℤ_[3])*x := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hnorm3 : ‖(3 : ℤ_[3])‖ = (1/3 : ℝ) := by
    have h := (PadicInt.norm_p (p:=3))
    norm_num at h ⊢
    exact h
  have hnorm27 : ‖(27 : ℤ_[3])‖ = (1/27 : ℝ) := by
    have h27 : (27 : ℤ_[3]) = (3 : ℤ_[3])^3 := by norm_num
    rw [h27, norm_pow, hnorm3]
    norm_num
  have hxnorm : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  have hmul : ‖(27 : ℤ_[3])*x‖ ≤ (1/27 : ℝ) := by
    rw [norm_mul, hnorm27]
    nlinarith [norm_nonneg x]
  apply cube_of_hensel_bound
  rw [hnorm3]
  have hh : ‖(27 : ℤ_[3])*x‖ < (1/3 : ℝ)^2 := by nlinarith
  simpa using hh

#print axioms cube_of_hensel_bound
#print axioms cube_one_add_of_ne_three
#print axioms cube_one_add_twenty_seven

end Erdos672CubicHensel
