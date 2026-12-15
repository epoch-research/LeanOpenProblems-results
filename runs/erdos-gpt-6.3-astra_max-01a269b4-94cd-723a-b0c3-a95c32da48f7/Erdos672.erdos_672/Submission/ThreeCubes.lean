import Submission.CubeNorm
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat

/-! A cubic descent for `x³ + y³ = 3z³`. -/

namespace Erdos672.Cubic

variable {a b c t x y z r v : ℤ}

theorem three_prime : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three

theorem two_prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two

theorem split_cube (h : IsCoprime a b) (he : a*b = c^3) : ∃ t : ℤ, a = t^3 := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs] at h
  have ha := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_pow] at ha
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) ha
  rcases Int.natAbs_eq_iff.mp ht with hp | hp
  · exact ⟨t, by simpa using hp⟩
  · exact ⟨-(t : ℤ), by rw [hp, Int.natCast_pow]; ring⟩

private theorem shorter (h : a + b + c = 0) (hp : a*b*c = 3*t^3) (ht : t ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c) (hc : 3 ∣ c) :
    ∃ x y z : ℤ, IsCoprime x y ∧ x^3 + y^3 = 3*z^3 ∧ z ≠ 0 ∧ z ∣ t := by
  obtain ⟨u, rfl⟩ := hc
  have hup : a*b*u = t^3 := by linarith
  have hau := hac.of_mul_right_right
  have hbu := hbc.of_mul_right_right
  obtain ⟨x, rfl⟩ := split_cube (c := t) (hab.mul_right hau) (by rw [← mul_assoc, hup])
  obtain ⟨y, rfl⟩ := split_cube (c := t) (hab.symm.mul_right hbu) (by rw [← mul_assoc, mul_comm b, hup])
  obtain ⟨z, rfl⟩ := split_cube (c := t) (hau.symm.mul_right hbu.symm) (by rw [mul_comm, hup])
  have hz : -z ≠ 0 := by
    intro hz
    have hz' := neg_eq_zero.mp hz
    simp [hz'] at hup
    exact pow_ne_zero _ ht hup.symm
  refine ⟨x, y, -z, (IsCoprime.pow_iff (by decide) (by decide)).mp hab, by linarith, hz, ?_⟩
  apply (Int.pow_dvd_pow_iff (show 3 ≠ 0 by decide)).mp
  rw [← hup, show (-z)^3 = -(z^3) by ring]
  exact neg_dvd.mpr (dvd_mul_left _ _)

private theorem swap (h : a+b+c = 0) (hp : a*b*c = 3*t^3) (ht : t ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c) :
    ∃ x y z : ℤ, IsCoprime x y ∧ x^3 + y^3 = 3*z^3 ∧ z ≠ 0 ∧ z ∣ t := by
  have hd : 3 ∣ a*b*c := ⟨_, hp⟩
  rcases three_prime.dvd_mul.mp hd with h1 | h1
  · rcases three_prime.dvd_mul.mp h1 with h2 | h2
    · exact shorter (by linarith) (by rw [← hp]; ring) ht hbc hab.symm hac.symm h2
    · exact shorter (by linarith) (by rw [← hp]; ring) ht hac hab hbc.symm h2
  · exact shorter h hp ht hab hac hbc h1

private theorem three_coprime (h2 : ¬2 ∣ r^2 + 3*v^2) (hc : IsCoprime r v) :
    IsCoprime (2*v) (r-v) ∧ IsCoprime (2*v) (-(r+v)) ∧ IsCoprime (r-v) (-(r+v)) := by
  have h1 : IsCoprime 2 (r-v) := co_two (by
    intro hd
    apply h2
    obtain ⟨w, hw⟩ := hd
    exact ⟨w*(r+v)+2*v^2, by linear_combination (r+v)*hw⟩)
  have h2' : IsCoprime 2 (r+v) := co_two (by
    intro hd
    apply h2
    obtain ⟨w, hw⟩ := hd
    exact ⟨w*(r-v)+2*v^2, by linear_combination (r-v)*hw⟩)
  have h3 : IsCoprime (r-v) v := co_congr hc ⟨-1, by ring⟩
  have h4 : IsCoprime (r+v) v := co_congr hc ⟨1, by ring⟩
  exact ⟨h1.mul_left h3.symm, (h2'.mul_left h4.symm).neg_right,
    (co_congr (h1.symm.mul_right h3).symm (y := r+v) ⟨1, by ring⟩).symm.neg_right⟩

private theorem descend (h : x^3+y^3 = 3*z^3) (hc : IsCoprime x y) (hz : z ≠ 0) :
    ∃ x' y' z' : ℤ, IsCoprime x' y' ∧ x'^3 + y'^3 = 3*z'^3 ∧ z' ≠ 0 ∧ z'.natAbs < z.natAbs := by
  have hs : 3 ∣ x+y := three_prime.dvd_of_dvd_pow (n := 3)
    ⟨z^3+x*y*(x+y), by linear_combination h⟩
  obtain ⟨s, hs⟩ := hs
  let m := 3*s^2-x*y
  have hm : 3*s*m = z^3 := by
    have hh : x^3+y^3 = 3*s*(9*s^2-3*x*y) := by
      linear_combination ((x+y)^2+(x+y)*(3*s)+(3*s)^2-3*x*y)*hs
    unfold m; linarith
  have hs0 : s ≠ 0 := by
    intro hs'
    have := pow_ne_zero 3 hz
    rw [← hm] at this
    simp [hs'] at this
  have h1 : IsCoprime x (3*s) := (co_congr hc.symm (y := 3*s) ⟨1, by linarith⟩).symm
  have h2 : IsCoprime y (3*s) := (co_congr hc (y := 3*s) ⟨1, by linarith⟩).symm
  have h3 : IsCoprime m (3*s) :=
    co_congr (h1.mul_left h2).neg_left ⟨s, by unfold m; ring⟩
  have hpos : 0 < m := by
    have h4 : (x-y)^2+3*s^2 = 4*m := by unfold m; linear_combination (x+y+3*s)*hs
    nlinarith [sq_pos_of_ne_zero hs0, sq_nonneg (x-y)]
  have hm2 : ¬2 ∣ m := by
    by_cases h2s : 2 ∣ s
    · intro hd
      have := h3.isUnit_of_dvd' hd (dvd_mul_of_dvd_right h2s 3)
      exact (by decide : ¬(2:ℤ) ∣ 1) this.dvd
    · have : 2 ∣ x*y := two_prime.dvd_mul.mpr (by omega)
      intro hd
      have hq : 2 ∣ 3*s^2 := by rw [show 3*s^2 = m + x*y by unfold m; ring]; exact dvd_add hd this
      exact h2s (two_prime.dvd_of_dvd_pow ((two_prime.dvd_mul.mp hq).resolve_left (by decide)))
  have hm3 : ¬3 ∣ m := fun hd => (by decide : ¬(3:ℤ) ∣ 1)
    (h3.isUnit_of_dvd' hd (dvd_mul_right _ _)).dvd
  obtain ⟨u, hu⟩ := split_cube (c := z) h3 (by rw [mul_comm, hm])
  obtain ⟨t, ht⟩ := split_cube h3.symm hm
  have hu0 : 0 < u := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hn
    nlinarith
  have hu3 : ¬3 ∣ u := fun hd => hm3 (hu ▸ dvd_pow hd (by decide : 3 ≠ 0))
  have hu2 : ¬2 ∣ u := fun hd => hm2 (hu ▸ dvd_pow hd (by decide : 3 ≠ 0))
  have hsu : IsCoprime s u := (IsCoprime.pow_right_iff (by decide : 0 < 3)).mp
    (by rw [← hu]; exact h3.of_mul_right_right.symm)
  have ht3 : 3 ∣ t := three_prime.dvd_of_dvd_pow (n := 3) (ht ▸ dvd_mul_right _ _)
  obtain ⟨w, rfl⟩ := ht3
  have hsw : s = 9*w^3 := by linarith
  have hB : 3 ∣ s := ⟨3*w^3, by linarith⟩
  have he : (x-y)^2+3*s^2 = 2^2*u^3 := by
    rw [← hu]; unfold m; linear_combination (x+y+3*s)*hs
  obtain ⟨r, v, hr, _, hv⟩ := cube_norm hu0 hu2 hu3 hsu hB (.inr rfl) he
  have hvu : IsCoprime v u := hsu.of_isCoprime_of_dvd_left ⟨6*(r^2-v^2), by linear_combination hv⟩
  have hvr : IsCoprime r v := (IsCoprime.pow_left_iff (by decide : 0 < 2)).mp
    (co_congr hvu.symm ⟨-3*v, by linear_combination -hr⟩)
  rw [hr] at hu2
  obtain ⟨ha, hb, hd⟩ := three_coprime hu2 hvr
  have hp : 2*v*(r-v)*(-(r+v)) = 3*(-w)^3 := by linarith
  have hw : w ≠ 0 := by intro hw; rw [hw] at hsw; exact hs0 (by simpa using hsw)
  obtain ⟨a, b, c, hab, he', hc', hdc⟩ := swap (by ring) hp (neg_ne_zero.mpr hw) ha hb hd
  have hdw : (3*w) ∣ z := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp ⟨m, hm.symm.trans (by rw [ht])⟩
  have hzl := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr hdw)
  have hcl := Nat.le_of_dvd (Int.natAbs_pos.mpr (neg_ne_zero.mpr hw)) (Int.natAbs_dvd_natAbs.mpr hdc)
  rw [Int.natAbs_mul, show (3:ℤ).natAbs = 3 by rfl] at hzl
  rw [Int.natAbs_neg] at hcl
  exact ⟨a, b, c, hab, he', hc', by omega⟩

theorem three_cubes (hc : IsCoprime x y) (hz : z ≠ 0) (he : x^3+y^3 = 3*z^3) : False := by
  induction z using (measure Int.natAbs).wf.induction generalizing x y with
  | h z ih =>
    obtain ⟨a,b,c,hab,h3,hc',hlt⟩ := descend he hc hz
    exact ih c hlt hab hc' h3

end Erdos672.Cubic
