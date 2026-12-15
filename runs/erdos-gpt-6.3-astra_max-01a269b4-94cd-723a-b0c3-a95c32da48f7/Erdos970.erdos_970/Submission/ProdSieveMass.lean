import Submission.AuxDef

/-!
# Mass of the truncated product sieve

Think of the primes in `P` as being selected independently with probabilities `g`.
The total mass retained when we restrict the product of the selected primes to be
at most `D` controls the quality of the upper sieve. We bound the loss by the
first moment of the logarithm of that product.
-/

set_option autoImplicit false
noncomputable section
namespace E970.ProdSieve
open Finset Real Filter

/-- Probability that the set of selected primes is exactly `S`, for `S ⊆ P`. -/
def prob (P : Finset ℕ) (g : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∏ q ∈ S, g q) * ∏ q ∈ P \ S, (1 - g q)

/-- The family of subsets allowed in the sum before squaring. -/
def small (P : Finset ℕ) (D : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter fun S ↦ (∏ q ∈ S, q) ≤ D

def retained (P : Finset ℕ) (D : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ S ∈ small P D, prob P g S

lemma mem_small {P S : Finset ℕ} {D : ℕ} :
    S ∈ small P D ↔ S ⊆ P ∧ (∏ q ∈ S, q) ≤ D := by
  rw [small, mem_filter, mem_powerset]

private lemma prob_sum (P : Finset ℕ) (g : ℕ → ℝ) :
    ∑ S ∈ P.powerset, prob P g S = 1 := by
  unfold prob
  rw [← prod_add]
  simp

/-- The marginal for a single prime. In the product expansion, set the term
for not selecting this prime to zero. -/
private lemma prob_mem (P : Finset ℕ) (g : ℕ → ℝ) (p : ℕ) (hp : p ∈ P) :
    (∑ S ∈ P.powerset, if p ∈ S then prob P g S else 0) = g p := by
  calc
    _ = ∏ q ∈ P, (g q + if p = q then 0 else 1 - g q) := by
      rw [prod_add]
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases hs : p ∈ S
      · rw [if_pos hs, prob]
        congr 1
        exact prod_congr rfl fun q hq ↦ (if_neg (show p ≠ q by
          rintro rfl; exact (mem_sdiff.mp hq).2 hs)).symm
      · rw [if_neg hs, prod_eq_zero (mem_sdiff.mpr ⟨hp, hs⟩) (by simp), mul_zero]
    _ = ∏ q ∈ P, (if p = q then g q else 1) := by
      refine prod_congr rfl fun q _ ↦ ?_
      split <;> ring
    _ = _ := by rw [prod_ite_eq, if_pos hp]

private lemma log_moment (P : Finset ℕ) (g : ℕ → ℝ) :
    (∑ S ∈ P.powerset, prob P g S * ∑ q ∈ S, log q) = ∑ q ∈ P, g q * log q := by
  calc
    _ = ∑ S ∈ P.powerset, ∑ q ∈ P, (if q ∈ S then prob P g S else 0) * log q := by
      refine sum_congr rfl fun S hS ↦ ?_
      rw [mul_sum]
      simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powerset.mp hS)]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun q hq ↦ by rw [← sum_mul, prob_mem P g q hq]

/-- Markov's inequality for the logarithm of the product. -/
private lemma lost_mass {P : Finset ℕ} {D : ℕ} {g : ℕ → ℝ}
    (hP : ∀ q ∈ P, Nat.Prime q) (hD : 0 < D)
    (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q ≤ 1) :
    log D * (1 - retained P D g) ≤ ∑ q ∈ P, g q * log q := by
  rw [← log_moment, ← prob_sum P g, retained, small, sum_filter, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun S hS ↦ ?_
  have hs := mem_powerset.mp hS
  have hn : 0 ≤ prob P g S := mul_nonneg (prod_nonneg fun q hq ↦ (hg q (hs hq)).1)
    (prod_nonneg fun q hq ↦ sub_nonneg.mpr (hg q (mem_sdiff.mp hq).1).2)
  split
  · rw [sub_self, mul_zero]
    exact mul_nonneg hn (sum_nonneg fun q _ ↦ log_natCast_nonneg q)
  · rename_i hbig
    rw [sub_zero, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hn
    have hl := log_le_log (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr (le_of_not_ge hbig))
    rwa [Nat.cast_prod, Real.log_prod (fun q hq ↦ Nat.cast_ne_zero.mpr (hP q (hs hq)).ne_zero)] at hl

lemma le_one {q : ℕ} {a : ℝ} (hp : q.Prime) (ha : a ≤ 1 / ((q : ℝ) - 1)) : a ≤ 1 := by
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  exact ha.trans (div_le_self zero_le_one (by linarith))

/-- A common estimate for all the admissible choices of local density. -/
lemma eventually_log_bound (hm : Mert) :
    ∀ᶠ z : ℕ in atTop, ∀ g : ℕ → ℝ,
      (∀ q ∈ Nat.primesBelow z, 0 ≤ g q ∧ g q ≤ 1 / ((q : ℝ) - 1)) →
      (∑ q ∈ Nat.primesBelow z, g q * log q) ≤ 4 * log z := by
  obtain ⟨C, _, hC⟩ := hm
  have hlarge : ∀ᶠ z : ℕ in atTop, C ≤ log z :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop 2, hlarge] with z hz hl g hg
  have hz' : (1 : ℝ) < z := by exact_mod_cast (show 1 < z from hz)
  have hs := (abs_le.mp (hC (log z) (log_nonneg hz'.le))).2
  rw [exp_log (by linarith : (0 : ℝ) < z)] at hs
  calc
    _ ≤ ∑ q ∈ Nat.primesBelow z, 2 * (log q / (q : ℝ)) := by
      refine sum_le_sum fun q hq ↦ ?_
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesBelow.mp hq).2.two_le
      have hu : 1 / ((q : ℝ) - 1) ≤ 2 / (q : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact (mul_le_mul_of_nonneg_right ((hg q hq).2.trans hu)
        (log_natCast_nonneg q)).trans_eq (by ring)
    _ ≤ ∑ q ∈ pr 0 z, 2 * (log q / (q : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro q hq
        obtain ⟨hlt, hp⟩ := Nat.mem_primesBelow.mp hq
        exact mem_pr.mpr ⟨hp, Nat.cast_pos.mpr hp.pos, Nat.cast_le.mpr hlt.le⟩
      · exact fun q _ _ ↦ mul_nonneg (by norm_num) (div_nonneg (log_natCast_nonneg q)
          (Nat.cast_nonneg _))
    _ ≤ _ := by rw [← mul_sum]; linarith

/-- A large fixed power of `z` retains at least 99.99% of the mass. -/
lemma retained_lower {z k : ℕ} {g : ℕ → ℝ} (hz : 2 ≤ z) (hk : 40000 ≤ (k : ℝ))
    (hg : ∀ q ∈ Nat.primesBelow z, 0 ≤ g q ∧ g q ≤ 1 / ((q : ℝ) - 1))
    (hm : (∑ q ∈ Nat.primesBelow z, g q * log q) ≤ 4 * log z) :
    0.9999 ≤ retained (Nat.primesBelow z) (z ^ k) g := by
  have hz0 : 0 < z := by omega
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1 < z from hz))
  have h := (lost_mass (P := Nat.primesBelow z) (g := g)
    (fun _ hq ↦ (Nat.mem_primesBelow.mp hq).2) (pow_pos hz0 k)
    (fun q hq ↦ ⟨(hg q hq).1, le_one (Nat.mem_primesBelow.mp hq).2 (hg q hq).2⟩)).trans hm
  rw [Nat.cast_pow, log_pow, mul_right_comm] at h
  have h' := le_of_mul_le_mul_right h hl
  by_contra! hc
  have hlt := mul_lt_mul_of_pos_left
    (show (0.0001 : ℝ) < 1 - retained (Nat.primesBelow z) (z ^ k) g by linarith)
    (show 0 < (k : ℝ) by linarith)
  linarith only [h', hk, hlt]

end E970.ProdSieve
