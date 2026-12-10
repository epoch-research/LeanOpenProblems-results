import FormalConjecturesUtil

/-! # Prime-power bounds for sums and differences -/

namespace E126

/-- A large reduced height forces a large prime-power part of the reduced sum. -/
theorem large_factor {H x y : ℕ} {S : Finset ℕ} (hH : 16 ≤ H) (hx : 0 < x) (hy : 0 < y)
    (hfar : H ≤ (max x y / Nat.gcd x y)^2) (hS : (x+y).primeFactors ⊆ S) :
    ∃ p ∈ S, H ≤ (p ^ ((x+y).factorization p - (2*x).factorization p))^(4*S.card) := by
  let g := Nat.gcd x y
  let d := Nat.gcd (x + y) (2 * x)
  let R := (x + y) / d
  have hd : d ∣ x + y := Nat.gcd_dvd_left _ _
  have hxy : x + y ≠ 0 := (Nat.add_pos_right x hy).ne'
  -- Doubling the first argument of the gcd gives an upper bound for d.
  have hdg : d ∣ 2 * g := calc
    d ∣ Nat.gcd (2 * (x + y)) (2 * x) := Nat.gcd_dvd_gcd_mul_left_left _ _ _
    _ = 2 * g := by rw [Nat.gcd_mul_left, Nat.gcd_self_add_left, Nat.gcd_comm y x]
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hdle : d ≤ 2 * g := Nat.le_of_dvd (by positivity) hdg
  have hmax : max x y / g ≤ 2 * R := by
    apply Nat.div_le_of_le_mul
    calc
      max x y ≤ x + y := max_le (Nat.le_add_right x y) (Nat.le_add_left y x)
      _ = R * d := (Nat.div_mul_cancel hd).symm
      _ ≤ R * (2 * g) := Nat.mul_le_mul_left R hdle
      _ = g * (2 * R) := by ac_rfl
  have hbound : H ≤ (2 * R)^2 := hfar.trans (Nat.pow_le_pow_left hmax 2)
  have hR : 2 ≤ R := by
    have hsquare : 4 ^ 2 ≤ (2 * R)^2 := hH.trans hbound
    have := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsquare
    omega
  have hHR : H ≤ R^4 := calc
    H ≤ (2 * R)^2 := hbound
    _ ≤ (R * R)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right R hR) 2
    _ = R^4 := by ring
  -- Removing d subtracts precisely the common part of each valuation.
  have hval (p : ℕ) : R.factorization p =
      (x + y).factorization p - (2 * x).factorization p := by
    simp only [R, Nat.factorization_div hd, d, Nat.factorization_gcd hxy (by positivity : 2 * x ≠ 0),
      Finsupp.tsub_apply, Finsupp.inf_apply, tsub_min]
  have hsupp : R.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hxy).trans hS
  have hprod : R = ∏ p ∈ S, p ^ R.factorization p :=
    (Nat.prod_factorization_pow_eq_self (by omega : R ≠ 0)).symm.trans
      (R.factorization.prod_of_support_subset hsupp (· ^ ·) (by simp))
  obtain ⟨p, hp, htop⟩ := S.exists_max_image (fun p => p ^ R.factorization p)
    (Finset.Nonempty.mono hsupp (Nat.nonempty_primeFactors.mpr hR))
  have hRtop : R ≤ (p ^ R.factorization p)^S.card :=
    hprod.le.trans (Finset.prod_le_pow_card _ _ _ htop)
  refine ⟨p, hp, hHR.trans ?_⟩
  calc
    R^4 ≤ ((p ^ R.factorization p)^S.card)^4 := Nat.pow_le_pow_left hRtop 4
    _ = _ := by rw [← pow_mul, Nat.mul_comm S.card 4, hval p]

/-- Two excess valuations at a common base force a valuation gap for the other pair. -/
theorem cluster_val {x y z p E : ℕ} (hx : 0 < x) (hyz : y ≠ z) (hp : p.Prime) (hE : 0 < E)
    (hy : (2*x).factorization p + E ≤ (x+y).factorization p)
    (hz : (2*x).factorization p + E ≤ (x+z).factorization p) :
    (y+z).factorization p + E ≤ (Nat.dist y z).factorization p := by
  let v := (2 * x).factorization p
  have hdy : p ^ (v + E) ∣ x + y := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hy
  have hdz : p ^ (v + E) ∣ x + z := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hz
  have hd : p ^ (v + E) ∣ Nat.dist y z := by
    rw [← Nat.dist_add_add_left x y z]
    exact dvd_add (Nat.dvd_sub hdy hdz) (Nat.dvd_sub hdz hdy)
  have hdist : v + E ≤ (Nat.dist y z).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hyz).ne').mp hd
  suffices hs : (y + z).factorization p ≤ v from (Nat.add_le_add_right hs E).trans hdist
  -- If the sum had a higher valuation too, subtracting it from the two
  -- original sums would force one more factor of p in 2*x.
  by_contra! hlt
  have hs : p ^ (v + 1) ∣ y + z := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hlt
  have hdiv : p ^ (v + 1) ∣ p ^ (v + E) := pow_dvd_pow _ (by omega)
  have hadd : p ^ (v + 1) ∣ 2 * x + (y + z) := by
    rw [show 2 * x + (y + z) = (x + y) + (x + z) by omega]
    exact hdiv.trans (dvd_add hdy hdz)
  have hxdiv : p ^ (v + 1) ∣ 2 * x := (Nat.dvd_add_iff_left hs).mpr hadd
  have : v + 1 ≤ v := (hp.pow_dvd_iff_le_factorization (by omega : 2 * x ≠ 0)).mp hxdiv
  omega

end E126
