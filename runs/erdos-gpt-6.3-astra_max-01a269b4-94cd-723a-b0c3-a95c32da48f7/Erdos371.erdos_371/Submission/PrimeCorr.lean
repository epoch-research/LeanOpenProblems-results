import Submission.Setup
import Submission.PrimeEnvelope
import Submission.PCResolvent

/-!
# Correlations along prime shifts

After expanding the weighted second moment on a cycle of length `2*N`,
we bound each row of the resulting matrix separately. The envelope has
small Fourier transform outside each `Q`-power cluster, and inside the
cluster the correlation coefficients have small total mass by `NoToneOn`.
Cauchy-Schwarz and positivity of the envelope give the prime estimate.
-/

noncomputable section
namespace ET
open Finset Filter
open scoped ComplexConjugate

namespace PC

def weightSum (s : Finset ℕ) (W : ℕ → ℝ) (z : ℂ) := ∑ h ∈ s, (W h : ℂ) * z^h

def row (M : ℕ) (a : ℕ → ℂ) (s : Finset ℕ) (W : ℕ → ℝ) (u : ℂ) :=
  ∑ k ∈ range M, a k * weightSum s W (node M k * conj u)

lemma moment_expansion (M : ℕ) (a : ℕ → ℂ) (s : Finset ℕ) (W : ℕ → ℝ) :
    ((∑ h ∈ s, W h * ‖synth M a h‖^2 : ℝ) : ℂ) =
      ∑ j ∈ range M, conj (a j) * row M a s W (node M j) := by
  have he (h : ℕ) : ((‖synth M a h‖^2 : ℝ) : ℂ) = conj (synth M a h) * synth M a h := by
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, he]
  simp only [synth, map_sum, map_mul, map_pow, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [row, mul_sum, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [weightSum, mul_sum, mul_sum]
  exact sum_congr rfl fun h _ ↦ by rw [mul_pow]; ring

lemma weightSum_le {s : Finset ℕ} {W : ℕ → ℝ} {A : ℝ} {z : ℂ}
    (hW : ∀ n, 0 ≤ W n) (hA : ∑ h ∈ s, W h ≤ A) (hz : ‖z‖ = 1) :
    ‖weightSum s W z‖ ≤ A := by
  refine (norm_sum_le_of_le _ ?_).trans hA
  intro n _
  rw [norm_mul, Complex.norm_of_nonneg (hW n), norm_pow, hz, one_pow, mul_one]

/-- Use only the total weight on the near frequencies, and the envelope's
Fourier estimate on the rest. -/
lemma row_bound {M Q : ℕ} {a : ℕ → ℂ} {s : Finset ℕ} {W : ℕ → ℝ}
    {A B ρ t : ℝ} {u : ℂ} (hW : ∀ n, 0 ≤ W n) (hA : ∑ h ∈ s, W h ≤ A) (hB : 0 ≤ B)
    (hfar : ∀ z : ℂ, ‖z‖ = 1 → ρ ≤ ‖z^Q - 1‖ → ‖weightSum s W z‖ ≤ B)
    (ha : ∑ k ∈ range M, ‖a k‖ ≤ 1) (hu : ‖u‖ = 1)
    (hnear : ∑ k ∈ cluster M Q ρ u, ‖a k‖ ≤ t) :
    ‖row M a s W u‖ ≤ t * A + B := by
  have hA₀ := (sum_nonneg fun n _ ↦ hW n).trans hA
  calc
    _ ≤ ∑ k ∈ range M,
        ((if ‖(node M k * conj u)^Q - 1‖ < ρ then ‖a k‖ * A else 0) + ‖a k‖ * B) := by
      refine norm_sum_le_of_le _ fun k _ ↦ ?_
      have hz : ‖node M k * conj u‖ = 1 := by simp [hu]
      rw [norm_mul]
      split
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (weightSum_le hW hA hz) (norm_nonneg _)) (by positivity)
      · rename_i h
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (hfar _ hz (le_of_not_gt h)) (norm_nonneg _)
    _ = (∑ k ∈ cluster M Q ρ u, ‖a k‖) * A + (∑ k ∈ range M, ‖a k‖) * B := by
      rw [cluster, sum_add_distrib, sum_mul, sum_mul, sum_filter]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hnear hA₀) (mul_le_of_le_one_left hB ha)

lemma second_moment {M Q : ℕ} {a : ℕ → ℂ} {s : Finset ℕ} {W : ℕ → ℝ}
    {A B ρ t : ℝ} (hW : ∀ n, 0 ≤ W n) (hA : ∑ h ∈ s, W h ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hfar : ∀ z : ℂ, ‖z‖ = 1 → ρ ≤ ‖z^Q - 1‖ → ‖weightSum s W z‖ ≤ B)
    (ha : ∑ k ∈ range M, ‖a k‖ ≤ 1)
    (hnear : ∀ u : ℂ, ‖u‖ = 1 → ∑ k ∈ cluster M Q ρ u, ‖a k‖ ≤ t) :
    ∑ h ∈ s, W h * ‖synth M a h‖^2 ≤ t * A + B := by
  have hA₀ := (sum_nonneg fun n _ ↦ hW n).trans hA
  have h₀ : 0 ≤ ∑ h ∈ s, W h * ‖synth M a h‖^2 :=
    sum_nonneg fun h _ ↦ mul_nonneg (hW h) (sq_nonneg _)
  rw [← Complex.norm_of_nonneg h₀, moment_expansion]
  calc
    _ ≤ ∑ j ∈ range M, ‖a j‖ * (t * A + B) := by
      refine norm_sum_le_of_le _ fun j _ ↦ ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left
        (row_bound hW hA hB hfar ha (norm_node M j) (hnear _ (norm_node M j))) (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) ha

lemma weighted_bound {s : Finset ℕ} {W : ℕ → ℝ} {A D E : ℝ} (b : ℕ → ℝ)
    (hW : ∀ n, 0 ≤ W n) (hA : ∑ h ∈ s, W h ≤ A) (hD : ∑ h ∈ s, W h * (b h)^2 ≤ D)
    (hE : 0 ≤ E) (h : 4 * A * D ≤ E^2) : 2 * (∑ n ∈ s, W n * b n) ≤ E := by
  have hA₀ := (sum_nonneg fun n _ ↦ hW n).trans hA
  have hD₀ : 0 ≤ ∑ n ∈ s, W n * (b n)^2 :=
    sum_nonneg fun n _ ↦ mul_nonneg (hW n) (sq_nonneg _)
  have hcs : (∑ n ∈ s, W n * b n)^2 ≤ (∑ n ∈ s, W n) * ∑ n ∈ s, W n * (b n)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun n _ ↦ hW n)
      (fun n _ ↦ mul_nonneg (hW n) (sq_nonneg _)) (fun n _ ↦ by rw [mul_pow, sq (W n), mul_assoc])
  apply le_of_sq_le_sq _ hE
  rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
  rw [mul_assoc] at h
  exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hA hD hD₀ hA₀)) (by norm_num)).trans h

/-- The normalized correlation polynomial is half the actual correlation.
First majorize by the positive envelope, then use weighted Cauchy-Schwarz. -/
lemma prime_from_second {P N : ℕ} {W : ℕ → ℝ} {A D E : ℝ} {f g : ℕ → ℝ}
    (hN : 2*P < N) (hW : ∀ n, 0 ≤ W n)
    (hdom : ∀ p ∈ Ioc P (2*P), Nat.Prime p → Real.log P ≤ W p)
    (hA : ∑ h ∈ Ioc 0 (2*P), W h ≤ A)
    (hD : ∑ h ∈ Ioc 0 (2*P), W h * ‖synth (2*N) (corrCoeff N f g) h‖^2 ≤ D)
    (hE : 0 ≤ E) (h : 4 * A * D ≤ E^2) :
    Real.log P * (∑ p ∈ Ioc P (2*P) with p.Prime, |corr N f g p|) ≤ E := by
  have hs : (Ioc P (2*P)).filter Nat.Prime ⊆ Ioc 0 (2*P) := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hp₁, hp₂⟩
  calc
    _ ≤ ∑ p ∈ Ioc P (2*P) with p.Prime, W p * |corr N f g p| := by
      rw [mul_sum]
      exact sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
        (hdom p (mem_filter.mp hp).1 (mem_filter.mp hp).2) (abs_nonneg _)
    _ ≤ ∑ n ∈ Ioc 0 (2*P), W n * |corr N f g n| :=
      sum_le_sum_of_subset_of_nonneg hs fun n _ _ ↦ mul_nonneg (hW n) (abs_nonneg _)
    _ = 2 * ∑ n ∈ Ioc 0 (2*P), W n * ‖synth (2*N) (corrCoeff N f g) n‖ := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn ↦ ?_
      rw [corr_abs ((mem_Ioc.mp hn).2.trans_lt hN), mul_left_comm]
    _ ≤ _ := weighted_bound _ hW hA hD hE h

end PC

/-- A sequence with no approximate tone on `(0,N]` has small average
absolute correlation with any bounded sequence along shifts by primes in
`(P,2P]`. The required uniformity threshold is independent of `τ`. -/
theorem prime_corr (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ P : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      ∀ f g : ℕ → ℝ, OneBounded f → OneBounded g → NoToneOn (Finset.Ioc 0 N) N δ τ f →
        Real.log P * (∑ p ∈ Finset.Ioc P (2*P) with p.Prime, |corr N f g p|) ≤ ε * P := by
  obtain ⟨C, W, hC, hW, hmass, hFourier⟩ := prime_envelope
  let α := ε^2 / (8*C)
  have hα : 0 < α := by unfold α; positivity
  let t := α / C
  have ht : 0 < t := div_pos hα hC
  obtain ⟨Q, hQ, hfar⟩ := hFourier α hα
  let δ := t^2 / (4 * Q)
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : 4 * Q * δ ≤ t^2 := (mul_div_cancel₀ _ (by positivity : (4 : ℝ) * Q ≠ 0)).le
  refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
  let r := τ / 2
  have hr : 0 < r := half_pos hτ
  filter_upwards [hmass, hfar (r^Q) (pow_pos hr Q)] with P hP hPfar
  filter_upwards [eventually_gt_atTop (2*P)] with N hN
  intro f g hf hg hno
  have hN₀ : 0 < N := by omega
  have hnear (u : ℂ) (hu : ‖u‖ = 1) :
      ∑ k ∈ PC.cluster (2*N) Q (r^Q) u, ‖PC.corrCoeff N f g k‖ ≤ t := by
    refine PC.corrCoeff_cluster hN₀ hQ hf hg hδ.le hr ht.le hs ?_ hu
    rwa [show 2*r = τ from mul_div_cancel₀ τ (by norm_num)]
  have hD := PC.second_moment (hW P) hP.2 (mul_nonneg hα.le (Nat.cast_nonneg P)) ht.le
    hPfar (PC.corrCoeff_total hN₀ hf hg) hnear
  refine PC.prime_from_second hN (hW P) hP.1 hP.2 hD (by positivity) ?_
  apply le_of_eq
  unfold t α
  field_simp
  ring

end ET
