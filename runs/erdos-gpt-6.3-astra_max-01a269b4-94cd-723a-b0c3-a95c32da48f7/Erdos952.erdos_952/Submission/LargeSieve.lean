import Submission.Separation
import Submission.Perturb
import Submission.Grid
/-! A large sieve bound for an arbitrary sample of Gaussian integers. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators

def variance {i : SP} (f : F i → ℝ) :=
  (i.p:ℝ) * (∑ x, (f x - 1/(i.p:ℝ)) ^ 2)

theorem variance_nn {i : SP} (f : F i → ℝ) : 0 ≤ variance f := by
  unfold variance; positivity

namespace Fourier

variable {j n : ℕ} {I : Finset SP}

theorem sampling (hI : Band j I) (hn : 16 * 2^j ≤ n)
    (S : Finset GaussianInt) (hs : ∀ z ∈ S, Box z (n/4)) :
    Bessel S (nontriv I) (fun t ↦ wave (freqX t) (freqY t)) (1000000*(n:ℝ)^2) := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  let : NeZero n := ⟨hn'.ne'⟩
  let X (t : Fr) := ((pix n (freqX t)).val:ℝ)/n
  let Y (t : Fr) := ((pix n (freqY t)).val:ℝ)/n
  have hX (t : Fr) : |freqX t-X t| ≤ 1/(n:ℝ) :=
    pix_error hn' _ (coords t).1 (coords t).2.1
  have hY (t : Fr) : |freqY t-Y t| ≤ 1/(n:ℝ) :=
    pix_error hn' _ (coords t).2.2.1 (coords t).2.2.2
  have h0 : Bessel S (nontriv I) (fun t ↦ wave (X t) (Y t)) ((n:ℝ)^2) :=
    grid S (nontriv I) hs _ _ (separated hI hn)
  have h1 := perturb hn' (by positivity) h0 (fun t ↦ freqX t - X t)
    (fun t _ ↦ hX t) (fun z ↦ z.re) (fun z hz ↦ (hs z hz).1)
  have h2 := perturb hn' (by positivity) h1 (fun t ↦ freqY t - Y t)
    (fun t _ ↦ hY t) (fun z ↦ z.im) (fun z hz ↦ (hs z hz).2)
  have heq (t : Fr) (z : GaussianInt) :
      wave (X t) (Y t) z * ph ((freqX t - X t)*z.re) * ph ((freqY t - Y t)*z.im) =
      wave (freqX t) (freqY t) z := by
    unfold wave
    rw [← ph_add, ← ph_add, ← ph_add, ← ph_add]
    congr 1; ring
  simp_rw [heq] at h2
  rwa [← mul_assoc, show (1000:ℝ)*1000 = 1000000 by norm_num] at h2

variable {α β : Type*} [DecidableEq β]

private theorem sample_sum (T : Finset α) (z : α → β) (S : Finset β)
    (hS : ∀ x ∈ T, z x ∈ S) (f : β → ℂ) :
    ∑ y ∈ S, (law T z y : ℂ) * f y = (∑ x ∈ T, f (z x)) / T.card := by
  simp only [law, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_eq_mul_div, ← sum_div]
  congr 1
  rw [← sum_fiberwise_of_maps_to' hS f]
  simp only [sum_const, nsmul_eq_mul]

/-- The period denominator of each frequency is Gaussian, allowing grid
spacing of order `1/P` for primes in a band of size `P`. -/
theorem large_sieve (hI : Band j I) (hn : 16 * 2^j ≤ n)
    {T : Finset α} (hT : T.Nonempty) (z : α → GaussianInt)
    (hb : ∀ x ∈ T, Box (z x) (n/4)) :
    ∑ i ∈ I, variance (law T (fun x ↦ red i (z x))) ≤
      1000000 * (n:ℝ)^2 * ∑ y ∈ T.image z, law T z y ^ 2 := by
  have hs (y) (hy : y ∈ T.image z) : Box y (n/4) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact hb x hx
  have h := sampling hI hn _ hs (fun y ↦ (law T z y : ℂ))
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  refine le_trans (le_of_eq ?_) h
  unfold nontriv
  rw [sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold variance
  rw [parseval _ (law_total hT (fun x ↦ red i (z x)))]
  refine sum_congr rfl fun a _ ↦ ?_
  have aux := sample_sum T (fun x ↦ red i (z x)) univ (fun _ _ ↦ mem_univ _)
    (fun y ↦ ZMod.stdAddChar (a*y))
  simp only [wave_eq]
  rw [aux, sample_sum T z (T.image z) (fun _ h ↦ mem_image_of_mem _ h)
    (fun y ↦ ZMod.stdAddChar (a * red i y))]

end Fourier
end Moat
