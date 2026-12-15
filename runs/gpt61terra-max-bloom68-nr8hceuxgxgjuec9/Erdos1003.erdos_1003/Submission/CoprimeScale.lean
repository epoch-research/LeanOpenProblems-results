import Submission.Partial

/-!
# Common scaling of coprime equal-totient pairs

For positive coprime inputs with equal Euler totients, common scaling
preserves the equality exactly when the scale is coprime to both inputs.
This observation is a structural restriction, not a proof that there are
infinitely many adjacent equal-totient pairs.
-/

namespace Erdos1003.Scale

/-- Two coprime equal-totient inputs stay equal after a positive common scale
if and only if the scale is coprime to both of them. -/
theorem coprime_scale_iff {d x y : ℕ} (hd : 0 < d) (_hx : 0 < x) (hy : 0 < y)
    (hxy : x.Coprime y) (hphi : Nat.totient x = Nat.totient y) :
    (Nat.totient (d*x) = Nat.totient (d*y)) ↔ d.Coprime (x*y) := by
  constructor
  · intro hscale
    let u := Nat.gcd d x
    let v := Nat.gcd d y
    have hu : 0 < u := Nat.gcd_pos_of_pos_left _ hd
    have hv : 0 < v := Nat.gcd_pos_of_pos_left _ hd
    have huX : u ∣ x := Nat.gcd_dvd_right d x
    have hvY : v ∣ y := Nat.gcd_dvd_right d y
    have huv : u.Coprime v := (hxy.of_dvd_left huX).of_dvd_right hvY
    have hdpos : 0 < Nat.totient (d*y) := Nat.totient_pos.mpr (mul_pos hd hy)
    have h1 := Nat.totient_gcd_mul_totient_mul d x
    have h2 := Nat.totient_gcd_mul_totient_mul d y
    change Nat.totient u * Nat.totient (d*x) = Nat.totient d * Nat.totient x * u at h1
    change Nat.totient v * Nat.totient (d*y) = Nat.totient d * Nat.totient y * v at h2
    rw [hscale, hphi] at h1
    have h3 := congrArg (fun z : ℕ => z*v) h1
    have h4 := congrArg (fun z : ℕ => z*u) h2
    have hprod : (u * Nat.totient v) * Nat.totient (d*y) =
        (v * Nat.totient u) * Nat.totient (d*y) := by nlinarith [h3, h4]
    have hrat : u * Nat.totient v = v * Nat.totient u := Nat.mul_right_cancel hdpos hprod
    obtain ⟨hu1, hv1⟩ := Erdos1003.Partial.coprime_equal_phi_ratios hu hv huv hrat
    have hdx : d.Coprime x := hu1
    have hdy : d.Coprime y := hv1
    exact hdx.mul_right hdy
  · intro hdxy
    obtain ⟨hdx,hdy⟩ := Nat.coprime_mul_iff_right.mp hdxy
    rw [Nat.totient_mul hdx, Nat.totient_mul hdy, hphi]

end Erdos1003.Scale
