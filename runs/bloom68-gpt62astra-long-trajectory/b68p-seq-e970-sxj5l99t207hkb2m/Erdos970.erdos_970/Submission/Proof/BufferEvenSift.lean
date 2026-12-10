import Submission.Proof.BufferEvenGeometry
import Submission.Proof.BufferOddPowers
import Submission.Proof.BufferModel

/-! # Secondary-unit bound for the even model on a buffered stop

Dominate the semiprime sites by the *ordered* square of a closed prime band.
Its harmonic mass is `O((H+1)/log t)` and the spline height is `O_j(1/h)`.
The latter is the finite-difference bound `spline_le_const_div`; no variation
estimate, odd prime lower bound, or upper restriction on `log t` is needed.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

/-- Half-open EdgePrime estimate plus the possible prime at the strict cut. -/
theorem evenFactorBand_recip {p : ℕ} {H : ℝ} (hp : p.Prime) (hH : 0 ≤ H) :
    (∑ q ∈ evenFactorBand p H, (q:ℝ)⁻¹) ≤ (2*H+primeReciprocalConst+1)/log p := by
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hP := log_pos (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p:ℝ))
  have he := (Boundary.recipBand_exp_bounds (a := log p) (by rw [exp_log hp₀]; exact_mod_cast hp.two_le)
    (show log p ≤ log p + 2*H by linarith only [hH])).2
  simp only [exp_add, exp_log hp₀, add_sub_cancel_left, Boundary.recipBand] at he
  have hsep : p ∉ Boundary.primeBand p (p*exp (2*H)) := fun h => (Boundary.mem_primeBand.mp h).2.1.false
  rw [evenFactorBand, sum_insert hsep, add_div]
  have hpoint := one_div_le_one_div_of_le hP (log_le_self (Nat.cast_nonneg p))
  linarith only [he,hpoint,one_div (p:ℝ)]

/-- Harmonic mass in terms of the **child** length log, with an absolute constant. -/
theorem LastRowGeometry.recip {p : ℕ} {H t : ℝ} (g : LastRowGeometry p H t) :
    (∑ q ∈ evenFactorBand p H, (q:ℝ)⁻¹) ≤ (3*(primeReciprocalConst+2))*(H+1)/log t := by
  have hC := primeReciprocalConst_pos
  have hH := g.nonneg
  have hc : 0 < log t := by linarith only [g.room,hH]
  calc
    _ ≤ (2*H+primeReciprocalConst+1)/log p := evenFactorBand_recip g.prime hH
    _ ≤ (2*H+primeReciprocalConst+1)/(log t/3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) g.log_prime_lower
    _ = 3*(2*H+primeReciprocalConst+1)/log t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hC.le hH]) hc.le

private theorem pair_weight_le {j q r : ℕ} {h t A : ℝ} (ht : 0 ≤ t)
    (hA : ∀ x, spline j h x ≤ A/h) (hq : q.Prime) (hr : r.Prime) :
    rowWeight j 1 h 0 t (q*r) ≤ (2*t*(A/h))*((q:ℝ)⁻¹*(r:ℝ)⁻¹) := by
  have he : rowWeight j 1 h 0 t (q*r) = (2*t*((q:ℝ)⁻¹*(r:ℝ)⁻¹)) *
      spline j h (-log (t/((q:ℝ)*r))) := by
    rw [rowWeight, sub_zero, Nat.cast_mul, lam_mul, lam_prime hq, lam_prime hr]; ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hA _) (by positivity)).trans_eq (by ring)

/-- Explicit pair majorant before applying the prime mass estimate. Enlarging
to all ordered pairs is valid only in this upper-bound direction. -/
theorem even_sifted_le_band_sq {j p : ℕ} {h t A : ℝ} (hh : 0 < h)
    (g : LastRowGeometry p (radius j h) t) (hA : ∀ x, spline j h x ≤ A/h) :
    sifted j 1 h t (Nat.primesBelow p) ≤
      (2*t*(A/h))*(∑ q ∈ evenFactorBand p (radius j h), (q:ℝ)⁻¹)^2 := by
  classical
  let S := Model.sites (Nat.primesBelow p) 1 (supportEnd j h t)
  let D := evenFactorBand p (radius j h)
  let f := rowWeight j 1 h 0 t
  let mul := fun v : ℕ × ℕ => v.1*v.2
  have hf (n) : 0 ≤ f n := rowWeight_nonneg j (by norm_num) hh g.pos.le 0 n
  have cover : S.filter (fun n => f n ≠ 0) ⊆ (D ×ˢ D).image mul := by
    intro n hn
    obtain ⟨hn,hw⟩ := mem_filter.mp hn
    obtain ⟨q,r,hq,hr,he,_⟩ := even_last_factors hh g hn hw
    exact mem_image.mpr ⟨(q,r), mem_product.mpr ⟨hq,hr⟩, he.symm⟩
  have pr {q} (hq : q ∈ D) : q.Prime := ((mem_evenFactorBand g.prime g.nonneg).mp hq).1
  calc
    _ = ∑ n ∈ S.filter (fun n => f n ≠ 0), f n := (sum_filter_ne_zero S).symm
    _ ≤ ∑ n ∈ (D ×ˢ D).image mul, f n := sum_le_sum_of_subset_of_nonneg cover fun n _ _ => hf n
    _ ≤ ∑ v ∈ D ×ˢ D, f (mul v) := sum_image_le_of_nonneg fun n _ => hf n
    _ ≤ ∑ v ∈ D ×ˢ D, (2*t*(A/h))*((v.1:ℝ)⁻¹*(v.2:ℝ)⁻¹) := sum_le_sum fun v hv =>
      pair_weight_le g.pos.le hA (pr (mem_product.mp hv).1) (pr (mem_product.mp hv).2)
    _ = _ := by rw [← mul_sum, sum_product, sq, sum_mul_sum]

/-- Uniform child bound with the degree-dependent budget chosen before the
width, the length and the sieve. The endpoint `h = 1` is allowed. -/
theorem even_sifted_budget (j : ℕ) : ∃ K > (0:ℝ), ∀ {p : ℕ} {h t : ℝ}, 1 ≤ h →
    LastRowGeometry p (radius j h) t → sifted j 1 h t (Nat.primesBelow p) ≤ K*(h+1)*secondaryUnit t := by
  obtain ⟨B,hB,hsp⟩ := spline_le_const_div j
  let A := B+1
  let J := ((j+1:ℕ):ℝ)/2 + 1
  let L := (3*(primeReciprocalConst+2))*J
  have hA : 0 < A := by dsimp [A]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hK : 0 < 2*A*L^2 := by dsimp [L]; positivity [primeReciprocalConst_pos]
  refine ⟨2*A*L^2,hK,fun {p h t} hh g => ?_⟩
  have hh₀ := zero_lt_one.trans_le hh
  have ht := g.pos
  have hc : 0 < log t := by linarith only [g.room,g.nonneg]
  have he (x : ℝ) : spline j h x ≤ A/h := (hsp hh₀ x).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh₀.le)
  have hwidth : radius j h + 1 ≤ J*h := by dsimp [radius,J]; linarith only [hh]
  have hmass : (∑ q ∈ evenFactorBand p (radius j h), (q:ℝ)⁻¹) ≤ L*h/log t := by
    apply g.recip.trans (div_le_div_of_nonneg_right ?_ hc.le)
    dsimp only [L]
    rw [mul_assoc (3*(primeReciprocalConst+2)) J h]
    exact mul_le_mul_of_nonneg_left hwidth (by positivity [primeReciprocalConst_pos])
  calc
    _ ≤ (2*t*(A/h)) * (∑ q ∈ evenFactorBand p (radius j h), (q:ℝ)⁻¹)^2 :=
      even_sifted_le_band_sq hh₀ g he
    _ ≤ (2*t*(A/h))*(L*h/log t)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hmass 2) (by positivity)
    _ = (2*A*L^2)*h*secondaryUnit t := by unfold secondaryUnit; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le)
      (div_nonneg ht.le (sq_nonneg _))

/-- One positive degree-dependent constant for both the even sift and the
actual sharp cap. The second entry pays for shortening the quadratic level. -/
def evenConst (j : ℕ) : ℝ := max (Classical.choose (even_sifted_budget j)) (1032 + 2*((j+1:ℕ):ℝ))

theorem evenConst_pos (j : ℕ) : 0 < evenConst j :=
  (Classical.choose_spec (even_sifted_budget j)).1.trans_le (le_max_left ..)

/-- The even reference on a last row costs only a strip allowance. Off the
strip it is exactly zero, not just small relative to a main term. -/
theorem even_sifted_upper (j : ℕ) {T V s h : ℝ} {p : ℕ} (hh : 1 ≤ h) (hT : 0 < T)
    (hL : 100*(radius j h+1) ≤ log T) (hb : buffered T s (radius j h)) (hp : p ∈ lastRows T V s (radius j h)) :
    sifted j 1 h (T/p) (Nat.primesBelow p) ≤
      if p ∈ stripRows T V s (radius j h) then evenConst j*(h+1)*secondaryUnit (T/p) else 0 := by
  have hh₀ := zero_lt_one.trans_le hh
  have g := lastRow_geometry hT (show 0 ≤ radius j h by unfold radius; positivity) hL hb hp
  split_ifs with hs
  · have he := (Classical.choose_spec (even_sifted_budget j)).2 hh g
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      (div_nonneg g.pos.le (sq_nonneg _)))
  · have hsq := mt (mem_stripRows_iff_square hT hp).mpr hs
    exact (even_sifted_zero_of_square hh₀ g (lt_of_not_ge hsq)).le

end
end Erdos970.Research.Brun.Edge.Buffer
