import Submission.Proof.Frontier1

/-! Depth partition of the f208 frontier, and its geometry at the *real* row prelength.
These lemmas do not estimate the summed row remainders. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.TinyDepth19
open Finset Frontier1
open scoped Classical

/-- Endpoints of the dyadic depth of one positive candidate, including exact powers. -/
theorem bin_bounds {b R d : ℕ} (hb : 1 < b) (hd : 0 < d) (hdR : d ≤ R) :
    b^(bin b R d)*d ≤ R ∧ R < b^(bin b R d+1)*d := by
  exact ⟨dyadic_prod_le hd hdR, (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self hb (R/d))⟩

/-- Exact additive depth partition of an arbitrary selected subfamily. -/
theorem depth_partition {M : Type*} [AddCommMonoid M] (D : Finset ℕ) (b R J : ℕ) (hb : 1 < b)
    (S : Finset (ℕ × ℕ)) (hS : S ⊆ Frontier1.frontier D b R J) (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R)
    (f : ℕ × ℕ → M) :
    ∑ v ∈ S, f v = ∑ k ∈ range (J+1), ∑ v ∈ S with depth b R v = k, f v := by
  exact (sum_fiberwise_of_maps_to (fun v hv => mem_range.mpr <|
    Nat.lt_succ_of_le (depth_le D b R J hb hD (hS hv))) f).symm

/-- Keep the gcd in the exact product inequality, rather than estimating it by a rounded
bin endpoint. -/
theorem depth_gcd_mul_lcm_le {b R d e : ℕ} (hd : 0 < d) (he : 0 < e) (hdR : d ≤ R) (heR : e ≤ R) :
    b^depth b R (d,e) * Nat.gcd d e * Nat.lcm d e ≤ R^2 := by
  rw [Nat.mul_assoc, Nat.gcd_mul_lcm, depth, pow_add, sq]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    Nat.mul_le_mul (dyadic_prod_le (b := b) hd hdR) (dyadic_prod_le (b := b) he heR)

/-- This power, with the gcd retained, is a lower bound for the real prelength,
with no upper bound on `X/lcm`. -/
theorem depth_gcd_le_prelength {b R d e : ℕ} {X : ℝ} (hd : 0 < d) (he : 0 < e)
    (hdR : d ≤ R) (heR : e ≤ R) (hR : (R : ℝ)^2 ≤ X) :
    (b : ℝ)^depth b R (d,e) * Nat.gcd d e ≤ X/(Nat.lcm d e : ℝ) := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.lcm_pos hd he))).mpr
  refine le_trans ?_ hR
  exact_mod_cast depth_gcd_mul_lcm_le (b := b) hd he hdR heR

/-- Direct input for `TinyRows19.row_error` when `b=2`. -/
theorem pow_depth_le_prelength {b R d e : ℕ} {X : ℝ} (hd : 0 < d) (he : 0 < e)
    (hdR : d ≤ R) (heR : e ≤ R) (hR : (R : ℝ)^2 ≤ X) :
    (b : ℝ)^depth b R (d,e) ≤ X/(Nat.lcm d e : ℝ) := by
  refine le_trans ?_ (depth_gcd_le_prelength (b := b) hd he hdR heR hR)
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast Nat.gcd_pos_of_pos_left e hd

/-- The physical cutoff suffices for gcd=1 even if rounding the frontier endpoint `b^J`
would push it past `W`. Only one modulus needs to be rough. -/
theorem gcd_eq_one_of_panel {R W d e : ℕ} {X : ℝ} (hd : 0 < d) (he : 0 < e)
    (hdR : d ≤ R) (heR : e ≤ R) (hR : (R : ℝ)^2 ≤ X) (hn : X/(Nat.lcm d e : ℝ) ≤ W)
    (hrough : ∀ p ∈ d.primeFactors, W < p) : Nat.gcd d e = 1 := by
  have hg : (Nat.gcd d e : ℝ) ≤ X/(Nat.lcm d e : ℝ) := by
    simpa using depth_gcd_le_prelength (b := 1) hd he hdR heR hR
  have hW : Nat.gcd d e ≤ W := by exact_mod_cast hg.trans hn
  by_contra hbad
  obtain ⟨p, hP, hpd⟩ := Nat.exists_prime_and_dvd hbad
  have hp := hrough p (Nat.mem_primeFactors.mpr ⟨hP, hpd.trans (Nat.gcd_dvd_left ..), hd.ne'⟩)
  exact hp.not_ge ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left e hd) hpd).trans hW)

/-- Direct conversion of the upper prelength bound to f208 frontier membership. -/
theorem mem_frontier_of_prelength {b R J d e : ℕ} {D : Finset ℕ} {X : ℝ}
    (hdD : d ∈ D) (heD : e ∈ D) (hd : 0 < d) (he : 0 < e)
    (hR : (R : ℝ)^2 ≤ X) (hn : X/(Nat.lcm d e : ℝ) ≤ (b : ℝ)^J) :
    (d,e) ∈ Frontier1.frontier D b R J := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hdD, heD⟩, ?_⟩
  change R^2 ≤ b^J * Nat.lcm d e
  exact_mod_cast hR.trans ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.lcm_pos hd he))).mp hn)

end Erdos970.TinyDepth19
