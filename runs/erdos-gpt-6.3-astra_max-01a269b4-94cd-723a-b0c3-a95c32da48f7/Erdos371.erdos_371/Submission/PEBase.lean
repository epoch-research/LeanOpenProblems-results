import Submission.Common

/-!
# A squarefree-divisor score for primes

On a prime larger than the sieve level, every term of `score` takes its positive
constant value `1/d`. The sum of these values controls the logarithm, since every
positive integer is a square times a squarefree integer. We square the score,
normalizing by just **one** copy of this sum, to obtain our envelope.
-/

noncomputable section
namespace ET.PE
open Finset Filter

/-- Squarefree divisors available at level `D`. -/
def sieve (D : ℕ) := (Ioc 0 D).filter Squarefree

lemma mem_sieve {D d : ℕ} : d ∈ sieve D ↔ (0 < d ∧ d ≤ D) ∧ Squarefree d := by
  rw [sieve, mem_filter, mem_Ioc]

lemma card_sieve_le (D : ℕ) : #(sieve D) ≤ D := by
  simpa only [sieve, Nat.card_Ioc, tsub_zero] using card_filter_le (Ioc 0 D) Squarefree

def normal (s : Finset ℕ) : ℝ := ∑ d ∈ s, (d : ℝ)⁻¹

lemma normal_nonneg (s : Finset ℕ) : 0 ≤ normal s :=
  sum_nonneg fun _ _ ↦ by positivity

lemma normal_mono {s t : Finset ℕ} (hst : s ⊆ t) : normal s ≤ normal t :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ by positivity

lemma one_le_normal {D : ℕ} (hD : 1 ≤ D) : 1 ≤ normal (sieve D) := by
  have h : 1 ∈ sieve D := mem_sieve.mpr ⟨⟨one_pos, hD⟩, squarefree_one⟩
  simpa [normal] using single_le_sum (f := fun d : ℕ ↦ (d : ℝ)⁻¹) (fun _ _ ↦ by positivity) h

def withFactor (s : Finset ℕ) (q : ℕ) := s.filter fun d ↦ q ∣ d

def withoutFactor (s : Finset ℕ) (q : ℕ) := s.filter fun d ↦ ¬ q ∣ d

/-- Removing one factor injects the restricted support back into the sieve. -/
lemma normal_withFactor (D : ℕ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) * normal (withFactor (sieve D) q) ≤ normal (sieve D) := by
  let s := withFactor (sieve D) q
  have hdiv (d) (hd : d ∈ s) : q * (d / q) = d := Nat.mul_div_cancel' (mem_filter.mp hd).2
  have hi : Set.InjOn (fun d ↦ d / q) (s : Set ℕ) := by
    intro a ha b hb hab
    exact (hdiv a ha).symm.trans ((congrArg (q * ·) hab).trans (hdiv b hb))
  have hsub : s.image (· / q) ⊆ sieve D := by
    intro n hn
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hn
    obtain ⟨hd', hqd⟩ := mem_filter.mp hd
    obtain ⟨⟨_, hdD⟩, hs⟩ := mem_sieve.mp hd'
    have hs' := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hqd)
    exact mem_sieve.mpr ⟨⟨Nat.pos_of_ne_zero hs'.ne_zero, (Nat.div_le_self d q).trans hdD⟩, hs'⟩
  refine le_trans (le_of_eq ?_) (normal_mono hsub)
  rw [normal, normal, sum_image hi, mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have he : (q : ℝ) * ↑(d / q) = d := by exact_mod_cast hdiv d hd
  rw [← he, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- An absolute bound for the sum over the square part. -/
def squareBound : ℝ := 1 + ∑' k : ℕ, 1 / (k : ℝ)^2

lemma squareBound_pos : 0 < squareBound :=
  add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ ↦ by positivity)

lemma harmonic_le_normal (D : ℕ) : (harmonic D : ℝ) ≤ squareBound * normal (sieve D) := by
  let t := Icc 1 D ×ˢ sieve D
  let f : ℕ × ℕ → ℕ := fun x ↦ x.1^2 * x.2
  have hcover : Icc 1 D ⊆ t.image f := by
    intro n hn
    obtain ⟨hn₀, hnD⟩ := mem_Icc.mp hn
    obtain ⟨a, b, ha, hb, hab, hs⟩ := Nat.sq_mul_squarefree_of_pos hn₀
    have h : b^2 * a ≤ D := hab.le.trans hnD
    have haD := (Nat.le_mul_of_pos_left a (pow_pos hb 2)).trans h
    have hbD := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
      ((Nat.le_mul_of_pos_right _ ha).trans h)
    exact mem_image.mpr ⟨(b, a), mem_product.mpr ⟨mem_Icc.mpr ⟨hb, hbD⟩,
      mem_sieve.mpr ⟨⟨ha, haD⟩, hs⟩⟩, hab⟩
  have hsq : (∑ b ∈ Icc 1 D, 1 / (b : ℝ)^2) ≤ squareBound := by
    have hs : Summable fun b : ℕ ↦ 1 / (b : ℝ)^2 :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    exact (hs.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans (le_add_of_nonneg_left one_pos.le)
  calc
    _ = normal (Icc 1 D) := by simp [normal, harmonic_eq_sum_Icc]
    _ ≤ normal (t.image f) := normal_mono hcover
    _ ≤ ∑ x ∈ t, (f x : ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ ↦ by positivity)
    _ = (∑ b ∈ Icc 1 D, 1 / (b : ℝ)^2) * normal (sieve D) := by
      rw [normal, sum_mul_sum, sum_product]
      simp only [f, Nat.cast_mul, Nat.cast_pow, mul_inv, one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq (normal_nonneg _)

/-- The level leaves room for an error polynomial in `D`. -/
def level (P : ℕ) := Nat.nthRoot 14 P

lemma level_pow_le (P : ℕ) : level P ^ 14 ≤ P := Nat.pow_nthRoot_le (.inl (by decide))

lemma level_le (P : ℕ) : level P ≤ P :=
  (Nat.le_self_pow (by decide : 14 ≠ 0) _).trans (level_pow_le _)

lemma level_pos {P : ℕ} (hP : 0 < P) : 0 < level P :=
  (Nat.le_nthRoot_iff (by decide : 14 ≠ 0)).mpr (by simpa using (show 1 ≤ P from hP))

lemma tendsto_level : Tendsto level atTop atTop := by
  refine tendsto_atTop.mpr fun n ↦ ?_
  filter_upwards [eventually_ge_atTop (n^14)] with P hP
  exact (Nat.le_nthRoot_iff (by decide : 14 ≠ 0)).mpr hP

def scale : ℝ := 14 * squareBound

lemma scale_pos : 0 < scale := mul_pos (by norm_num) squareBound_pos

lemma log_le_scale_normal {P : ℕ} (hP : 0 < P) :
    Real.log P ≤ scale * normal (sieve (level P)) := by
  have h : P < (level P + 1)^14 := Nat.lt_pow_nthRoot_add_one (by decide) _
  calc
    _ ≤ Real.log (((level P + 1 : ℕ) : ℝ)^14) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h.le)
    _ = 14 * Real.log ((level P + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ 14 * (squareBound * normal (sieve (level P))) := mul_le_mul_of_nonneg_left
      ((log_add_one_le_harmonic _).trans (harmonic_le_normal _)) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

/-- A centered test for divisibility. -/
def test (p n : ℕ) : ℝ := (p : ℝ)⁻¹ - if p ∣ n then 1 else 0

def piece (d n : ℕ) : ℝ := ∏ p ∈ d.primeFactors, test p n

def score (s : Finset ℕ) (n : ℕ) : ℝ := ∑ d ∈ s, piece d n

lemma score_split (s : Finset ℕ) (q n : ℕ) :
    score (withFactor s q) n + score (withoutFactor s q) n = score s n :=
  sum_filter_add_sum_filter_not s (fun d ↦ q ∣ d) (fun d ↦ piece d n)

lemma abs_test_le {p : ℕ} (hp : 0 < p) (n : ℕ) : |test p n| ≤ 1 := by
  have hu := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp : (1 : ℝ) ≤ p)
  have hl : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  unfold test
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma abs_piece_le (d n : ℕ) : |piece d n| ≤ 1 := by
  rw [piece, abs_prod]
  exact prod_le_one (fun _ _ ↦ abs_nonneg _) fun _ hp ↦ abs_test_le (Nat.pos_of_mem_primeFactors hp) _

lemma score_prime {D p : ℕ} (hp : p.Prime) (hpD : D < p) :
    score (sieve D) p = normal (sieve D) := by
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨⟨_, hdD⟩, hs⟩ := mem_sieve.mp hd
  calc
    _ = ∏ q ∈ d.primeFactors, (q : ℝ)⁻¹ := by
      refine prod_congr rfl fun q hq ↦ ?_
      have hlt := (Nat.le_of_mem_primeFactors hq).trans_lt (hdD.trans_lt hpD)
      have hnd : ¬ q ∣ p := fun h ↦ hlt.ne ((hp.dvd_iff_eq
        (Nat.prime_of_mem_primeFactors hq).ne_one).mp h).symm
      rw [test, if_neg hnd, sub_zero]
    _ = _ := by rw [prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]

def weight (P n : ℕ) : ℝ :=
  scale / normal (sieve (level P)) * score (sieve (level P)) n ^ 2

lemma weight_nonneg (P n : ℕ) : 0 ≤ weight P n :=
  mul_nonneg (div_nonneg scale_pos.le (normal_nonneg _)) (sq_nonneg _)

lemma log_le_weight {P p : ℕ} (hP : 0 < P) (hpP : P < p) (hp : p.Prime) :
    Real.log P ≤ weight P p := by
  rw [weight, score_prime hp ((level_le P).trans_lt hpP)]
  have h : 0 < normal (sieve (level P)) := one_pos.trans_le (one_le_normal (level_pos hP))
  refine (log_le_scale_normal hP).trans_eq ?_
  field_simp

end ET.PE
