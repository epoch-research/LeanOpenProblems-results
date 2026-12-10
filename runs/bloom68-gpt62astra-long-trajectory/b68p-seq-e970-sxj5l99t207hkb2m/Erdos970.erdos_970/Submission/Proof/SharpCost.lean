import Submission.Proof.SharpDefs

/-! # A linear bound for the absolute sieve cost

Expand each local factor as `1 + 2/(p-1)`. For a fixed subset `B` in this
expansion, the denominators of the admissible supersets are distinct positive
multiples of `denom B` up to `Q`. The resulting Euler product is uniformly bounded.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset

private noncomputable def extra (p : ℕ) : ℝ := 2 / ((p - 1 : ℕ) : ℝ)

private theorem extra_nonneg (p : ℕ) : 0 ≤ extra p := by unfold extra; positivity

private theorem expand_cost_term {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    wt A * (∏ p ∈ A, (1 + (p : ℝ))) = ∑ B ∈ A.powerset, ∏ p ∈ B, extra p := by
  rw [← prod_one_add, wt, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (hA p hp).one_lt
  rw [extra, Nat.cast_sub (hA p hp).one_le, Nat.cast_one]
  field_simp [(sub_pos.mpr hp').ne']
  ring

/-- The prime product embeds the supersets of `B` into the multiples of its denominator. -/
private theorem card_supersets_le_div {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (Q : ℕ) (B : Finset ℕ) :
    ((family s Q).filter (B ⊆ ·)).card ≤ Q / denom B := by
  have recover {A : Finset ℕ} (hA : A ∈ family s Q) : (denom A).primeFactors = A :=
    Nat.primeFactors_prod fun p hp => hs p ((mem_family.mp hA).1 hp)
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply card_le_card_of_injOn denom
  · intro A hA
    obtain ⟨hf, hBA⟩ := mem_filter.mp hA
    obtain ⟨hAs, hAQ⟩ := mem_family.mp hf
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨prod_pos (fun p hp => (hs p (hAs hp)).pos), hAQ⟩,
      prod_dvd_prod_of_subset B A id hBA⟩
  · intro A hA C hC he
    exact (recover (mem_filter.mp hA).1).symm.trans
      ((congrArg Nat.primeFactors he).trans (recover (mem_filter.mp hC).1))

private theorem cost_le_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Q : ℕ) :
    cost s Q ≤ (Q : ℝ) * ∏ p ∈ s, (1 + extra p / p) := by
  classical
  let F := family s Q
  let w (B : Finset ℕ) := ∏ p ∈ B, extra p
  calc
    cost s Q = ∑ A ∈ F, ∑ B ∈ A.powerset, w B := by
      refine sum_congr rfl fun A hA => expand_cost_term ?_
      exact fun p hp => hs p ((mem_family.mp hA).1 hp)
    _ = ∑ B ∈ s.powerset, ∑ A ∈ F with B ⊆ A, w B := by
      apply sum_comm'
      intro A B
      simp only [mem_filter, mem_powerset]
      exact ⟨fun ⟨hA, hBA⟩ => ⟨⟨hA, hBA⟩, hBA.trans (mem_family.mp hA).1⟩, fun h => h.1⟩
    _ ≤ ∑ B ∈ s.powerset, (Q : ℝ) / (denom B : ℝ) * w B := by
      refine sum_le_sum fun B _ => ?_
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p _ => extra_nonneg p)
      exact (Nat.cast_le.mpr (card_supersets_le_div hs Q B)).trans Nat.cast_div_le
    _ = _ := by
      rw [prod_one_add, mul_sum]
      refine sum_congr rfl fun B _ => ?_
      rw [prod_div_distrib, denom, Nat.cast_prod]
      dsimp only [w]
      ring

private theorem extra_div_eq_sub {p : ℕ} (hp : 2 ≤ p) :
    extra p / p = -extra (p + 1) - (-extra p) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p from hp)
  simp only [extra, Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  field_simp [(sub_pos.mpr hp').ne', (zero_lt_one.trans hp').ne']
  ring

/-- Enlarge the prime sum to an integer interval, where the exponent telescopes. -/
private theorem prod_le_exp_two {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, (1 + extra p / p) ≤ Real.exp 2 := by
  let N := s.sup id + 2
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hsN : s ⊆ Ico 2 N := by
    intro p hp
    have hmax : p ≤ s.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨(hs p hp).two_le, by dsimp [N]; omega⟩
  have hf (p : ℕ) : 0 ≤ extra p / p := div_nonneg (extra_nonneg p) (Nat.cast_nonneg p)
  refine (Real.prod_one_add_le_exp_sum s hf).trans (Real.exp_le_exp.mpr ?_)
  calc
    ∑ p ∈ s, extra p / p ≤ ∑ p ∈ Ico 2 N, extra p / p :=
      sum_le_sum_of_subset_of_nonneg hsN fun p _ _ => hf p
    _ = ∑ p ∈ Ico 2 N, (-extra (p + 1) - (-extra p)) :=
      sum_congr rfl fun p hp => extra_div_eq_sub (mem_Ico.mp hp).1
    _ = -extra N - (-extra 2) := sum_Ico_sub (fun p => -extra p) hN
    _ ≤ 2 := by
      have : extra 2 = 2 := by norm_num [extra]
      linarith [extra_nonneg N]

/-- The absolute cost grows at most linearly with the denominator cutoff. -/
theorem cost_le_exp_two {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Q : ℕ) :
    cost s Q ≤ Real.exp 2 * (Q : ℝ) := calc
  cost s Q ≤ (Q : ℝ) * ∏ p ∈ s, (1 + extra p / p) := cost_le_prod hs Q
  _ ≤ (Q : ℝ) * Real.exp 2 := mul_le_mul_of_nonneg_left (prod_le_exp_two hs) (Nat.cast_nonneg Q)
  _ = _ := mul_comm ..

/-- A numerical form of the linear cost bound. -/
theorem cost_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (Q : ℕ) : cost s Q ≤ 8 * (Q : ℝ) := by
  have he : Real.exp 1 ≤ 11 / 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he₂ : Real.exp 2 ≤ 8 := calc
    Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    _ ≤ (11 / 4 : ℝ) * (11 / 4) := mul_le_mul he he (Real.exp_pos 1).le (by norm_num)
    _ ≤ 8 := by norm_num
  exact (cost_le_exp_two hs Q).trans (mul_le_mul_of_nonneg_right he₂ (Nat.cast_nonneg Q))

end Erdos970.Research.Brun.Sharp
