import Submission.Setup

/-!
# Cyclic Fourier coefficients for a finite correlation

The transform `hat` has the positive sign and a factor `1/M`. On a cycle
of length `2*N`, the first function is restricted to `(0,N]`, and the second
is kept on the whole cycle. For shifts smaller than `N` there is no wraparound.
-/

noncomputable section
namespace ET.PC
open Finset
open scoped ComplexConjugate

/-- A point on the grid of `M`th roots of unity. -/
def node (M k : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / M) ^ k

@[simp] lemma norm_node (M k : ℕ) : ‖node M k‖ = 1 := by
  simp [node, Complex.norm_exp, Complex.div_re]

lemma node_period {M : ℕ} (hM : 0 < M) (k : ℕ) : node M k ^ M = 1 := by
  rw [node, pow_right_comm, (Complex.isPrimitiveRoot_exp M hM.ne').pow_eq_one, one_pow]

lemma node_orthogonality {M m n : ℕ} (hm : m < M) (hn : n < M) :
    (∑ k ∈ range M, conj (node M k ^ m) * node M k ^ n) = if m = n then (M : ℂ) else 0 := by
  have hM : 0 < M := by omega
  have hm₀ : node M m ≠ 0 := norm_pos_iff.mp (by simp)
  have swap (i k : ℕ) : node M k ^ i = node M i ^ k := pow_right_comm _ _ _
  have he (k : ℕ) : conj (node M k ^ m) * node M k ^ n = (node M n / node M m)^k := by
    rw [swap m k, swap n k, div_pow, div_eq_mul_inv, Complex.inv_eq_conj (by simp), mul_comm]
  simp_rw [he]
  by_cases h : m = n
  · subst n; simp [div_self hm₀]
  have hne : node M n / node M m ≠ 1 := fun e ↦
    h ((Complex.isPrimitiveRoot_exp M hM.ne').pow_inj hm hn ((div_eq_one_iff_eq hm₀).mp e).symm)
  rw [if_neg h, geom_sum_eq hne, div_pow, node_period hM, node_period hM]
  simp

/-- A function on a cycle, synthesized from its coefficients. -/
def synth (M : ℕ) (a : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range M, a k * node M k ^ n

/-- Normalized transform of the zero extension from `s`. -/
def hat (M : ℕ) (s : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  (∑ n ∈ s, (f n : ℂ) * node M k ^ n) / (M : ℂ)

lemma synth_mod {M : ℕ} (hM : 0 < M) (a : ℕ → ℂ) (n : ℕ) :
    synth M a (n % M) = synth M a n := by
  refine sum_congr rfl fun k _ ↦ congrArg (a k * ·) ?_
  calc
    _ = node M k ^ (n % M + M * (n / M)) := by
      rw [pow_add, pow_mul, node_period hM, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

lemma inversion {M n : ℕ} {s : Finset ℕ} (hs : s ⊆ range M) (hn : n < M) (f : ℕ → ℝ) :
    synth M (fun k ↦ conj (hat M s f k)) n = if n ∈ s then (f n : ℂ) else 0 := by
  simp only [synth, hat, map_div₀, map_natCast, map_sum, map_mul, Complex.conj_ofReal,
    div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc]
  rw [sum_comm]
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (by omega : M ≠ 0) : (M : ℂ) ≠ 0)).mpr
  rw [← sum_ite_eq' s n (fun m ↦ (f m : ℂ)), sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [← mul_sum, node_orthogonality (mem_range.mp (hs hm)) hn]
  split <;> simp

lemma inversion_bound {M : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} (hM : 0 < M)
    (hs : s ⊆ range M) (hf : OneBounded f) (n : ℕ) :
    ‖synth M (fun k ↦ conj (hat M s f k)) n‖ ≤ 1 := by
  rw [← synth_mod hM, inversion hs (Nat.mod_lt _ hM)]
  split
  · simpa using hf (n % M)
  · simp

/-- Pairing a synthesized function with the original data. -/
lemma pair {M : ℕ} (hM : 0 < M) (s : Finset ℕ) (f : ℕ → ℝ) (a : ℕ → ℂ) :
    (∑ n ∈ s, (f n : ℂ) * synth M a n) = (M : ℂ) * ∑ k ∈ range M, hat M s f k * a k := by
  simp only [synth, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hat, ← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne'), sum_mul]
  exact sum_congr rfl fun n _ ↦ by ring

lemma pair_re {M : ℕ} (hM : 0 < M) (s : Finset ℕ) (f : ℕ → ℝ) (d : ℕ → ℂ) :
    (∑ n ∈ s, (f n : ℂ) * synth M (fun k ↦ conj (hat M s f k) * d k) n).re =
      (M : ℝ) * ∑ k ∈ range M, ‖hat M s f k‖^2 * (d k).re := by
  rw [pair hM]
  simp only [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul, Complex.re_sum]

lemma hat_sq_le {M : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} (hM : 0 < M)
    (hs : s ⊆ range M) (hf : OneBounded f) :
    ∑ k ∈ range M, ‖hat M s f k‖^2 ≤ 1 := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)).mp
  have he := pair_re hM s f (fun _ ↦ 1)
  simp only [mul_one, Complex.one_re] at he
  rw [← he, mul_one]
  refine (Complex.re_le_norm _).trans ?_
  calc
    _ ≤ ∑ _n ∈ s, (1 : ℝ) := by
      refine norm_sum_le_of_le _ fun n _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_one₀ (hf n) (norm_nonneg _) (inversion_bound hM hs hf n)
    _ ≤ _ := by simpa using card_le_card hs

def corrCoeff (N : ℕ) (f g : ℕ → ℝ) (k : ℕ) :=
  hat (2*N) (Ioc 0 N) f k * conj (hat (2*N) (range (2*N)) g k)

lemma corr_eq {N h : ℕ} (hh : h < N) (f g : ℕ → ℝ) :
    (corr N f g h : ℂ) = 2 * synth (2*N) (corrCoeff N f g) h := by
  have hM : 0 < 2*N := by omega
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (g (n+h) : ℂ) = synth (2*N) (fun k ↦
        conj (hat (2*N) (range (2*N)) g k) * node (2*N) k ^ h) n := by
    have hnh : n + h < 2*N := by have := (mem_Ioc.mp hn).2; omega
    have hinv := inversion (s := range (2*N)) Subset.rfl hnh g
    rw [if_pos (mem_range.mpr hnh)] at hinv
    rw [← hinv]
    exact sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  simp only [corr, avg, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rw [sum_congr rfl (fun n hn ↦ congrArg ((f n : ℂ) * ·) (he n hn)), pair hM]
  simp only [synth, corrCoeff, mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

lemma corr_abs {N h : ℕ} (hh : h < N) (f g : ℕ → ℝ) :
    |corr N f g h| = 2 * ‖synth (2*N) (corrCoeff N f g) h‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, corr_eq hh, norm_mul, Complex.norm_ofNat]

lemma support_subset (N : ℕ) : Ioc 0 N ⊆ range (2*N) := by
  intro n hn
  have := mem_Ioc.mp hn
  exact mem_range.mpr (by omega)

/-- On any frequency set, the mass of the correlation coefficients is
bounded by the square root of the Fourier energy of the first factor. -/
lemma corrCoeff_bound {N : ℕ} {f g : ℕ → ℝ} {s : Finset ℕ} {t : ℝ}
    (hN : 0 < N) (hg : OneBounded g) (hs : s ⊆ range (2*N)) (ht : 0 ≤ t)
    (hF : ∑ k ∈ s, ‖hat (2*N) (Ioc 0 N) f k‖^2 ≤ t^2) :
    ∑ k ∈ s, ‖corrCoeff N f g k‖ ≤ t := by
  have hG : ∑ k ∈ s, ‖hat (2*N) (range (2*N)) g k‖^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ sq_nonneg _).trans
      (hat_sq_le (by positivity) Subset.rfl hg)
  simp only [corrCoeff, norm_mul, Complex.norm_conj]
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) ht
  simpa only [mul_one] using mul_le_mul hF hG (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

lemma corrCoeff_total {N : ℕ} {f g : ℕ → ℝ} (hN : 0 < N)
    (hf : OneBounded f) (hg : OneBounded g) :
    ∑ k ∈ range (2*N), ‖corrCoeff N f g k‖ ≤ 1 := by
  refine corrCoeff_bound hN hg Subset.rfl zero_le_one ?_
  rw [one_pow]
  exact hat_sq_le (by positivity) (support_subset N) hf

end ET.PC
