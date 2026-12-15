import Submission.FactorLabels

/-! # Smoothness and pointwise size of a product weight -/

namespace Erdos1057.FactorLabels
open Finset Filter
variable {D X Y P k : ℕ} {C : ℝ} (v : FactorLabels D X Y P k C)

theorem smooth {z : ℕ} (hz : z ≤ X) (hw : v.weight z ≠ 0) :
    ∀ q ∈ (z-1).primeFactors, q ≤ Y := by
  unfold weight shiftWeight at hw
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨b,hb,h'⟩ := exists_ne_zero_of_sum_ne_zero h
  split at h' <;> [skip; contradiction]
  rename_i heq
  obtain ⟨hf,hu⟩ := mul_ne_zero_iff.mp h'
  unfold divisorLabel at hu
  obtain ⟨e,he,h''⟩ := exists_ne_zero_of_sum_ne_zero hu
  split at h'' <;> [skip; contradiction]
  rename_i heb
  have ha₀ : 0 < a := (mem_Ico.mp ha).1
  have he₀ : 0 < e := (mem_Ico.mp he).1
  obtain ⟨c,rfl⟩ := heb
  have heq' : a * e * c + 1 = z := by rwa [mul_assoc]
  have hc : c ≤ Y := by
    have := v.hprod a ha hf e he h''
    exact Nat.le_of_mul_le_mul_left (by omega : a*e*c ≤ a*e*Y) (by positivity)
  intro q hq
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  rw [← heq', Nat.add_sub_cancel] at hd
  rcases hpr.dvd_mul.mp hd with hab|hqc
  · rcases hpr.dvd_mul.mp hab with hqa|hqe
    · exact (v.hfSupp a ha hf).2.2 q hpr hqa
    · exact (v.huSupp e he h'').2 q hpr hqe
  · have hb₀ : 0 < e*c := (mem_Ico.mp hb).1
    exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_left hb₀) hqc).trans hc

/-- There is at most one complementary factor for each divisor. -/
private lemma sum_complements {z a B : ℕ} (ha : 0 < a) (f : ℕ → ℂ)
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ b ∈ Ico 1 (B+1), a*b+1 = z → ‖f b‖ ≤ M) :
    ‖∑ b ∈ Ico 1 (B+1), if a*b+1 = z then f b else 0‖ ≤
      if a ∈ (z-1).divisors then M else 0 := by
  rw [← sum_filter]
  by_cases hh : ((Ico 1 (B+1)).filter fun b => a*b+1 = z).Nonempty
  · obtain ⟨b,hb⟩ := hh
    obtain ⟨hB,he⟩ := mem_filter.mp hb
    have hd : a ∈ (z-1).divisors := by
      have hb₀ : 0 < b := (mem_Ico.mp hB).1
      rw [← he,Nat.add_sub_cancel]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right ..,by positivity⟩
    rw [if_pos hd, sum_eq_single_of_mem b hb]
    · exact h b hB he
    · intro c hc hc'
      exact False.elim (hc' (Nat.eq_of_mul_eq_mul_left ha
        (Nat.succ.inj ((mem_filter.mp hc).2.trans he.symm))))
  · rw [not_nonempty_iff_eq_empty.mp hh, sum_empty, norm_zero]
    split <;> simp [hm]

theorem pointwise (z : ℕ) : ‖v.weight z‖ ≤ C^2 * ((z-1).divisors.card:ℝ)^(2*k+2) := by
  let t : ℝ := (z-1).divisors.card
  have ht : 0 ≤ t := by unfold t; positivity
  let M := (C * t^k) * (C * t^(k+1))
  have hC := v.hc
  have hm : 0 ≤ M := by unfold M; positivity
  unfold weight shiftWeight
  calc
    _ ≤ ∑ a ∈ Ico 1 (v.A + 1), if a ∈ (z-1).divisors then M else 0 := by
      refine (norm_sum_le ..).trans (sum_le_sum ?_)
      intro a ha
      have ha₀ : 0 < a := (mem_Ico.mp ha).1
      refine sum_complements ha₀ (fun b => v.f a * divisorLabel v.J v.u b) hm ?_
      intro b hb he
      have hb₀ : 0 < b := (mem_Ico.mp hb).1
      have hna : (a.divisors.card : ℝ) ≤ t := by
        unfold t
        rw [← he,Nat.add_sub_cancel]
        exact Nat.cast_le.mpr (card_divisors_mono_dvd (by positivity) (dvd_mul_right ..))
      have hnb : (b.divisors.card : ℝ) ≤ t := by
        unfold t
        rw [← he,Nat.add_sub_cancel]
        exact Nat.cast_le.mpr (card_divisors_mono_dvd (by positivity) (dvd_mul_left ..))
      rw [norm_mul]
      refine (mul_le_mul (v.hf a ha) (v.hu.divisor v.hc v.B b hb) (norm_nonneg _)
        (by positivity)).trans ?_
      unfold M
      gcongr
    _ ≤ t * M := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (show ((Ico 1 (v.A+1)).filter fun a => a ∈ (z-1).divisors) ⊆ (z-1).divisors from
         fun _ ha => (mem_filter.mp ha).2))) hm
    _ = _ := by
      change t * ((C*t^k)*(C*t^(k+1))) = C^2 * t^(2*k+2)
      rw [pow_add t (2*k),pow_mul',pow_succ t k]
      ring

end Erdos1057.FactorLabels
