import Submission.Cofactors

/-!
# An obstruction to integral moment relations in tight clusters

Write each hit as `q i * m i`, with `q i` containing the full power of
one of its large prime divisors. If the bases `q i` cluster tightly enough,
a short integral relation killing all centered moments except the first
cannot have first moment a nonintegral fraction with denominator that prime.
-/

namespace Erdos208
open Finset

set_option maxHeartbeats 1000000

private lemma inverse_estimate {u M B Y L : ℝ} {r : ℕ} (hu : |u| * L ≤ 1)
    (hl : 2 ≤ L) (hm : 4 * L * B * |M| ≤ L^r) (hb : 0 < B)
    (he : 16 * L * B * |M * (1-u) - Y| ≤ 1) :
    2 * L * |B * (M - Y * ∑ j ∈ range r, u^j)| ≤ 1 := by
  let G := ∑ j ∈ range r, u^j
  have hL : 0 < L := by linarith
  have hu' : |u| ≤ 1/2 := by nlinarith [abs_nonneg u]
  have hpow : |u^r| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (by linarith)
  have id : (1-u)*G = 1-u^r := by
    unfold G; linear_combination -(mul_geom_sum u r)
  have hG : |G| ≤ 4 := by
    have h1 : 1/2 ≤ |1-u| := by linarith [le_abs_self u,le_abs_self (1-u)]
    have h2 : |1-u| * |G| ≤ 2 := by
      rw [← abs_mul, id]; linarith [abs_sub 1 (u^r), abs_one (α := ℝ)]
    nlinarith [abs_nonneg G]
  have hsmall : 4*L*B*|M| *|u^r| ≤ 1 := calc
    _ ≤ L^r*|u^r| := by gcongr
    _ = (|u| *L)^r := by rw [abs_pow,mul_pow,mul_comm]
    _ ≤ _ := pow_le_one₀ (by positivity) hu
  have hbig : 16*L*B*|M*(1-u)-Y| *|G| ≤ 4 := by
    simpa using mul_le_mul he hG (abs_nonneg G) (by norm_num : (0:ℝ) ≤ 1)
  have hsum : M - Y*G = M*u^r + (M*(1-u)-Y)*G := by linear_combination -M*id
  change 2 * L * |B * (M - Y * G)| ≤ 1
  rw [abs_mul, abs_of_pos hb, hsum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) hb.le)
    (by positivity : 0 ≤ 2 * L)).trans ?_
  rw [abs_mul,abs_mul (M*(1-u)-Y)]
  linarith only [hsmall,hbig]

/-- Here `u i` is the relative gap `1 - q i / q b`. The zeroth and the
second through `(r-1)`st moments vanish; a first moment `t / p` forces
`p ∣ t` provided `p` is prime to the cofactor at the center. -/
theorem moment_obstruction {ι : Type*} (S : Finset ι) (q m : ι → ℕ) (b : ι)
    (p : ℕ) (hp : p.Prime) (hcop : ¬ p ∣ m b) (hq : 0 < q b)
    (u : ι → ℝ) (hu : ∀ i ∈ S, u i = 1 - (q i : ℝ) / q b)
    (L : ℝ) (hl : 2 ≤ L) (r : ℕ) (hr : 2 ≤ r)
    (hn : ∀ i ∈ S, |u i| * L ≤ 1)
    (hsize : ∀ i ∈ S, 4*L*(p:ℝ)*m i ≤ L^r)
    (hh : ∀ i ∈ S, 16*L*(p:ℝ)*|(q i:ℝ)*m i - (q b:ℝ)*m b| ≤ q b)
    (c : ι → ℤ) (hc : ∑ i ∈ S, |(c i:ℝ)| ≤ L)
    (t : ℤ) (h0 : ∑ i ∈ S, (c i:ℝ) = 0)
    (h1 : ∑ i ∈ S, (c i:ℝ)*u i = (t:ℝ) / p)
    (hj : ∀ j : ℕ, 2 ≤ j → j < r → ∑ i ∈ S, (c i:ℝ)*u i^j = 0) :
    (p:ℤ) ∣ t := by
  have bp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have bq : (0:ℝ) < q b := by exact_mod_cast hq
  have lp : 0 < L := by linarith
  let G (i : ι) := ∑ j ∈ range r, u i^j
  have hG : ∑ i ∈ S, (c i:ℝ)*G i = (t:ℝ) / p := by
    unfold G
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single 1]
    · simpa using h1
    · intro j mj nj
      by_cases ej : j = 0
      · simpa [ej] using h0
      · exact hj j (by omega) (mem_range.mp mj)
    · intro hj'; exact False.elim (hj' (mem_range.mpr (by omega)))
  have est (i : ι) (mi : i ∈ S) :
      2 * L * |(p:ℝ) * ((m i:ℝ) - m b * G i)| ≤ 1 := by
    refine inverse_estimate (hn i mi) hl ?_ bp ?_
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact hsize i mi
    · rw [hu i mi, show (m i:ℝ)*(1-(1-(q i:ℝ)/q b))-m b =
        ((q i:ℝ)*m i-(q b:ℝ)*m b)/q b by field_simp; ring,
        abs_div,abs_of_pos bq,← mul_div_assoc,div_le_iff₀ bq,one_mul]
      exact hh i mi
  let w (i : ι) := (c i:ℝ)*((p:ℝ)*((m i:ℝ)-m b*G i))
  have he : 2*L*|∑ i ∈ S, w i| ≤ L := calc
    _ ≤ 2*L*∑ i ∈ S, |w i| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ∑ i ∈ S, |(c i:ℝ)| := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro i mi
      unfold w
      rw [abs_mul, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (est i mi) (abs_nonneg _)).trans (by simp)
    _ ≤ _ := hc
  let z : ℤ := p * (∑ i ∈ S, c i * (m i:ℤ)) - t * (m b:ℤ)
  have hz : (z:ℝ) = ∑ i ∈ S, w i := by
    unfold z w
    push_cast
    simp_rw [show ∀ i, (c i:ℝ)*((p:ℝ)*((m i:ℝ)-m b*G i)) =
      (p:ℝ)*((c i:ℝ)*m i) - (m b:ℝ)*p*((c i:ℝ)*G i) from fun _ => by ring]
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hG]
    field_simp
  have hz0 : z = 0 := by
    rw [← hz] at he
    have hz1 : |(z:ℝ)| < 1 := by nlinarith
    have hz2 : |z| < 1 := by exact_mod_cast hz1
    rw [abs_lt] at hz2; omega
  have hd : (p:ℤ) ∣ t*(m b:ℤ) := ⟨∑ i ∈ S, c i * (m i:ℤ), (sub_eq_zero.mp hz0).symm⟩
  have hpm : ¬ (p:ℤ) ∣ (m b:ℤ) := by exact_mod_cast hcop
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_right hpm

end Erdos208
