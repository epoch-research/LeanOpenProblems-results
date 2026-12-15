import Submission.Base
import Submission.HighWSupport
import Submission.SelCoeff
import Submission.Col

/-!
# Normalizing the sieve and discarding small moduli

The coefficient bound is uniform over all `m`, and the same coefficients
work for all eligible progressions. On the moduli below `y/T^4`, we pay at
most `T` per modulus in rounding errors.
-/

set_option autoImplicit false
noncomputable section
namespace E970.HighW
open Real Finset

/-- Divide by the square of the sieve mass and subtract the exact main term. -/
private lemma center {M z y : ℝ} {v f : ℕ → ℝ} {U : Finset ℕ} (hM : 0 < M)
    (hu : M^2 * z ≤ ∑ m ∈ U, v m * f m) (hmean : ∑ m ∈ U, v m / m = M) :
    z - y/M ≤ ∑ m ∈ U, (v m / M^2) * (f m - y/m) := by
  calc
    _ ≤ (∑ m ∈ U, v m * f m) / M^2 - y/M :=
      sub_le_sub ((le_div_iff₀' (pow_pos hM _)).mpr hu) le_rfl
    _ = ((∑ m ∈ U, v m * f m) - y * ∑ m ∈ U, v m / m) / M^2 := by
      rw [hmean]
      field_simp
    _ = _ := by
      rw [mul_sum, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun m _ ↦ by ring

private lemma discard_low {T y x : ℝ} {u : ℤ} {a k p : ℕ} {w : ℕ → ℝ}
    (ht : 0 < T) (hy : 0 < y) (hp : 0 < p) (he : y = x/p) (hw : ∀ m, |w m| ≤ T)
    (hs : ∀ m, w m ≠ 0 → y ≤ (m:ℝ)*T^4 → m ∈ high T y a k) :
    ∑ m ∈ seg (y*T^(2*a)), w m * (countMod x u (p*m) - y/m) ≤
      y/T^3 + ∑ m ∈ high T y a k, w m * (countMod x u (p*m) - y/m) := by
  let g (m : ℕ) := w m * (countMod x u (p*m) - y/m)
  let U := seg (y*T^(2*a))
  let H := high T y a k
  have hsub : H ⊆ U := filter_subset _ _
  have hlow (m : ℕ) (hm : m ∈ U \ H) (hne : g m ≠ 0) : m ∈ seg (y/T^4) := by
    obtain ⟨hm, hm'⟩ := mem_sdiff.mp hm
    have hw' : w m ≠ 0 := fun hz ↦ hne (by simp [g, hz])
    refine mem_seg.mpr ⟨(mem_seg.mp hm).1, (le_div_iff₀ (pow_pos ht _)).mpr ?_⟩
    exact le_of_not_gt fun h ↦ hm' (hs m hw' h.le)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have hx : 0 ≤ x := by rw [← (eq_div_iff hp0.ne').mp he]; positivity
  let S := (U \ H).filter (· ∈ seg (y/T^4))
  have hS : S ⊆ seg (y/T^4) := fun _ hm ↦ (mem_filter.mp hm).2
  change ∑ m ∈ U, g m ≤ y/T^3 + ∑ m ∈ H, g m
  rw [← sum_sdiff hsub, ← sum_filter_of_ne hlow]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ _ ∈ S, T := by
      refine sum_le_sum fun m hm ↦ ?_
      have herr := count_mod_bound hx u _ (Nat.mul_pos hp (mem_seg.mp (hS hm)).1)
      rw [Nat.cast_mul, ← div_div, ← he] at herr
      refine (le_abs_self (g m)).trans ?_
      rw [show g m = w m * (countMod x u (p*m) - y/m) from rfl, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) herr).trans (hw m)
    _ ≤ ∑ _ ∈ seg (y/T^4), T := sum_le_sum_of_subset_of_nonneg hS (by intros; exact ht.le)
    _ ≤ (y/T^4)*T := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (MassAux.card_seg_le (by positivity)) ht.le
    _ = _ := by field_simp

/-- Finite version before using the lower bound on the mass. -/
lemma finite_weights {T y : ℝ} {a : ℕ} (k : ℕ) (ht : 1 < T) (hy : 0 < y)
    (hx : 1 < √y / T^(a+4))
    (hdiv : ∀ m ∈ seg (y*T^(2*a)), (m.divisors.card:ℝ)^2 ≤ T) :
    ∃ w : ℕ → ℝ, (∀ m : ℕ, |w m| ≤ T) ∧
      ∀ (x : ℝ) (u : ℤ) (p : ℕ), p.Prime → y = x/p → √y*T^(a+1) ≤ p →
        col x u p p - y/mass (indices T y a k) ≤
          y/T^3 + ∑ m ∈ high T y a k, w m * (countMod x u (p*m) - y/m) := by
  let I := indices T y a k
  let U := seg (y*T^(2*a))
  have h1 : 1 ∈ I := one_mem ht hx
  have hsf : ∀ d ∈ I, Squarefree d := fun _ hd ↦ (mem_filter.mp hd).2.1
  have hM : 0 < mass I := by
    refine zero_lt_one.trans_le ?_
    simpa [mass] using single_le_sum (f := fun i : ℕ ↦ 1 / (i.totient : ℝ))
      (fun _ _ ↦ by positivity) h1
  obtain ⟨v, hs, hv, hcol, hmean⟩ := sieveCoeffs I h1 hsf
  have hU (m : ℕ) (hm : v m ≠ 0) : m ∈ U := (support ht hy (hs m hm)).1
  let w (m : ℕ) := v m / (mass I)^2
  have ht0 := zero_lt_one.trans ht
  have hw (m : ℕ) : |w m| ≤ T := by
    by_cases hm : v m = 0
    · simpa [w, hm] using ht0.le
    dsimp only [w]
    rw [abs_div, abs_sq, div_le_iff₀ (pow_pos hM _)]
    exact (hv m).trans (mul_le_mul_of_nonneg_right (hdiv m (hU m hm)) (sq_nonneg _))
  -- The progression will be chosen after `w`.
  refine ⟨w, hw, fun x u p hp he hpbig ↦ ?_⟩
  have hrough (q : ℕ) (hq : q ∈ Nat.primesBelow p) : ¬ q ∣ p := by
    obtain ⟨hlt, hq⟩ := Nat.mem_primesBelow.mp hq
    exact fun hd ↦ hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
  have hc := hcol x u p p (prime_below ht hy hpbig) hrough U hU
  refine (center (y := y) hM hc (hmean U hU)).trans (discard_low ht0 hy hp.pos he hw ?_)
  intro m hm
  have hv' : v m ≠ 0 := fun hz ↦ hm (by simp [hz])
  exact (support ht hy (hs m hv')).2

end E970.HighW
