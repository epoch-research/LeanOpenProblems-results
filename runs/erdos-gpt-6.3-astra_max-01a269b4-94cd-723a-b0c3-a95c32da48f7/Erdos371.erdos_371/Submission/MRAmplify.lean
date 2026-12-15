import Submission.Setup
import Submission.LogFourier
import Submission.Primes

/-!
# Amplification by a power of a short prime polynomial

Multiplying by the prime polynomial once gives a convolution over the prime
hits of the new index. Iterating gives a coefficient bound by the corresponding
power of `hits`. The bin stays narrow enough for a single mean-square estimate.
-/

noncomputable section
namespace ET
open MR Real Finset
namespace MA

lemma width_pow {L : ℝ} (hL : 2 ≤ L) {k : ℕ} (hk : (k:ℝ) ≤ L^12) :
    exp (1 / L^16)^k ≤ 4 := by
  have h₁ : 1 ≤ L := by linarith
  have h : (k:ℝ) ≤ L^16 := hk.trans (pow_le_pow_right₀ h₁ (by decide))
  rw [← exp_nat_mul, mul_one_div]
  exact (exp_le_exp.mpr ((div_le_one (by positivity)).mpr h)).trans
    (by linarith only [exp_one_lt_three])

lemma bin_mass {L : ℝ} (hL : 2 ≤ L) (b : Bin L) : mass b.S ≤ 4 := by
  have hw : exp (1 / L^16) ≤ 4 := by
    have h : 1 ≤ L^12 := one_le_pow₀ (by linarith)
    simpa using width_pow hL (k := 1) (by simpa using h)
  have hs : b.S ⊆ box 0 (4*b.P) := by
    intro p hp
    obtain ⟨hl, hu⟩ := b.narrow p hp
    refine (mem_box le_rfl).mpr ⟨b.pos.trans_le hl, hu.trans ?_⟩
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left hw b.pos.le
  have hc := card_le_card hs
  rw [EP.card_box] at hc
  unfold mass
  refine (sum_le_card_nsmul b.S _ (1 / b.P) fun p hp ↦
    one_div_le_one_div_of_le b.pos (b.narrow p hp).1).trans ?_
  rw [nsmul_eq_mul, mul_one_div, div_le_iff₀ b.pos]
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (mul_nonneg (by norm_num) b.pos.le))

lemma support_upper {L M : ℝ} (hL : 2 ≤ L) (b : Bin L) {k : ℕ} (hk : (k:ℝ) ≤ L^12)
    (hM : 0 < M) : 2*M * (b.P * exp (1 / L^16))^k ≤ 8 * (M*b.P^k) := by
  have hP := b.pos
  rw [mul_pow, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (width_pow hL hk) (by positivity)).trans_eq (by ring)

def products (u s : Finset ℕ) : Finset ℕ := (u ×ˢ s).image fun x ↦ x.1*x.2

/-- For a given prime divisor, the previous index is determined. -/
def convolve (u s : Finset ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ u, if p ∣ n ∧ n/p ∈ s then g (n/p) else 0

lemma dp_convolve {u s : Finset ℕ} (hu : ∀ p ∈ u, 0 < p) (hs : ∀ m ∈ s, 0 < m)
    (g : ℕ → ℂ) (t : ℤ) :
    dp u (fun _ ↦ 1) t * dp s g t = dp (products u s) (convolve u s g) t := by
  rw [dp, dp, dp, sum_mul_sum]
  simp only [one_mul, convolve, sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp' := hu p hp
  rw [← sum_filter]
  refine sum_bij (fun m _ ↦ p*m) ?_ (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hp' he) ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(p, m), mem_product.mpr ⟨hp, hm⟩, rfl⟩,
      dvd_mul_right p m, by rwa [Nat.mul_div_cancel_left _ hp']⟩
  · intro n hn
    obtain ⟨_, hd, hm⟩ := mem_filter.mp hn
    exact ⟨n/p, hm, Nat.mul_div_cancel' hd⟩
  · intro m hm
    rw [Nat.mul_div_cancel_left _ hp', chi_mul t hp'.ne' (hs m hm).ne', mul_left_comm]

lemma hits_mono_dvd (u : Finset ℕ) {m n : ℕ} (h : m ∣ n) : hits u m ≤ hits u n := by
  unfold hits
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hp : p ∣ m
  · rw [if_pos hp, if_pos (dvd_trans hp h)]
  · rw [if_neg hp]
    split <;> simp

lemma norm_convolve {u : Finset ℕ} (s : Finset ℕ) {g : ℕ → ℂ} {k : ℕ}
    (hg : ∀ n, ‖g n‖ ≤ hits u n ^ k) (n : ℕ) :
    ‖convolve u s g n‖ ≤ hits u n ^ (k+1) := by
  unfold convolve
  calc
    _ ≤ ∑ p ∈ u, (if p ∣ n then (1:ℝ) else 0) * hits u n ^ k := by
      refine norm_sum_le_of_le _ fun p _ ↦ ?_
      by_cases h : p ∣ n ∧ n/p ∈ s
      · rw [if_pos h, if_pos h.1, one_mul]
        exact (hg _).trans (pow_le_pow_left₀ (EP.hits_nonneg _ _)
          (hits_mono_dvd u (Nat.div_dvd_of_dvd h.1)) _)
      · rw [if_neg h, norm_zero]
        exact mul_nonneg (by split <;> simp) (pow_nonneg (EP.hits_nonneg _ _) _)
    _ = _ := by rw [← sum_mul]; exact (pow_succ' _ _).symm

/-- Collect the products of one index from `s` and `k` (possibly repeated) bin primes. -/
lemma expand {L M : ℝ} (b : Bin L) (hM : 0 < M) {s : Finset ℕ}
    (hs : ∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (k : ℕ) :
    ∃ (r : Finset ℕ) (f : ℕ → ℂ),
      (∀ n ∈ r, M*b.P^k ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M * (b.P * exp (1 / L^16))^k) ∧
      (∀ n, ‖f n‖ ≤ hits b.S n ^ k) ∧
      ∀ t : ℤ, dp b.S (fun _ ↦ 1) t ^ k * dp s g t = dp r f t := by
  induction k with
  | zero =>
    exact ⟨s, g, by simpa only [pow_zero, mul_one] using hs,
      by simpa only [pow_zero] using hg, by simp⟩
  | succ k ih =>
    obtain ⟨r, f, hr, hf, hd⟩ := ih
    have hP := b.pos
    refine ⟨products b.S r, convolve b.S r f, ?_, norm_convolve r hf, ?_⟩
    · intro n hn
      obtain ⟨⟨p, m⟩, hpm, rfl⟩ := mem_image.mp hn
      obtain ⟨hp, hm⟩ := mem_product.mp hpm
      obtain ⟨hp₁, hp₂⟩ := b.narrow p hp
      obtain ⟨hm₁, hm₂⟩ := hr m hm
      dsimp only
      rw [Nat.cast_mul, pow_succ' b.P, pow_succ' (b.P * _), mul_left_comm M,
        mul_left_comm (2*M)]
      exact ⟨mul_le_mul hp₁ hm₁ (by positivity) (by positivity),
        mul_le_mul hp₂ hm₂ (by positivity) (by positivity)⟩
    · intro t
      rw [pow_succ', mul_assoc, hd]
      refine dp_convolve (fun p hp ↦ (b.prime p hp).pos) ?_ f t
      intro m hm
      exact Nat.cast_pos.mp ((by positivity : 0 < M*b.P^k).trans_le (hr m hm).1)

lemma coeff_energy {L D : ℝ} (hL : 2 ≤ L) (b : Bin L) (k : ℕ) (hD : 0 < D)
    {r : Finset ℕ} (hr : ∀ n ∈ r, D ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*D) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ hits b.S n ^ k) :
    (∑ n ∈ r, ‖f n‖^2) ≤ 8*D * (4 + 2*(k:ℝ))^(2*k) := by
  have hs : r ⊆ box 0 (8*D) := fun n hn ↦
    (mem_box le_rfl).mpr ⟨hD.trans_le (hr n hn).1, (hr n hn).2⟩
  calc
    _ ≤ ∑ n ∈ r, hits b.S n ^ (2*k) := by
      refine sum_le_sum fun n _ ↦ ?_
      rw [Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf n) _
    _ ≤ ∑ n ∈ box 0 (8*D), hits b.S n ^ (2*k) :=
      sum_le_sum_of_subset_of_nonneg hs fun n _ _ ↦ pow_nonneg (EP.hits_nonneg _ _) _
    _ ≤ 8*D * (mass b.S + ((2*k:ℕ):ℝ))^(2*k) :=
      hits_moment b.S b.prime _ (by positivity) _
    _ ≤ _ := by
      have h₀ := EP.mass_nonneg b.S
      have hm := bin_mass hL b
      push_cast
      gcongr

end MA

/-- Amplified mean square on one narrow bin, for all frequencies up to the product scale. -/
theorem mr_amplify : ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 2 ≤ L → ∀ (b : MR.Bin L) (k : ℕ),
    (k:ℝ) ≤ L^12 → ∀ M T : ℝ, 1 ≤ M → 0 ≤ T → T ≤ M * b.P^k → ∀ s : Finset ℕ,
    (∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M) → ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
    (∑ t ∈ freqs T, ‖(b.poly t)^k * scaled M s g t‖^2) ≤ C * (4+2*(k:ℝ))^(2*k) := by
  obtain ⟨C, hC, hmean⟩ := dp_mean
  refine ⟨8*C, by positivity, ?_⟩
  intro L hL b k hk M T hM hT hTM s hs g hg
  have hP : 1 ≤ b.P := (one_le_exp (by linarith)).trans b.lower
  have hM₀ := zero_lt_one.trans_le hM
  let D := M * b.P^k
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hP)
  have hD₀ := zero_lt_one.trans_le hD
  obtain ⟨r, f, hr, hf, hd⟩ := MA.expand b hM₀ hs hg k
  have hr' : ∀ n ∈ r, D ≤ (n:ℝ) ∧ (n:ℝ) ≤ 8*D := fun n hn ↦
    ⟨(hr n hn).1, (hr n hn).2.trans (MA.support_upper hL b hk hM₀)⟩
  have heq (t : ℤ) : (b.poly t)^k * scaled M s g t = dp r f t / (D:ℂ) := by
    rw [Bin.poly, scaled, scaled, div_pow, div_mul_div_comm, hd]
    simp only [D, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  simp only [heq, norm_div, Complex.norm_of_nonneg hD₀.le, div_pow, ← sum_div]
  apply (div_le_iff₀ (by positivity : 0 < D^2)).mpr
  calc
    _ ≤ C * D * ∑ n ∈ r, ‖f n‖^2 := hmean hD hT hTM r hr' f
    _ ≤ C * D * (8*D * (4 + 2*(k:ℝ))^(2*k)) :=
      mul_le_mul_of_nonneg_left (MA.coeff_energy hL b k hD₀ hr' hf) (by positivity)
    _ = _ := by ring

end ET
