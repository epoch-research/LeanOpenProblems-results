import Submission.Season

/-! The odd prime lots supply the band of labels at the dyadic scales. -/
namespace E821
open Finset Real

private lemma label_marker {d l k C : ℕ} (b : Band) (hd : 0 < d)
    (hk : k = 2^l) (hc : 100*d ≤ C) (hlo : (l:ℝ)/(16*d) ≤ b.L) :
    (l.factorial:ℝ)*2^l / b.L^l ≤ (↑(k^C) : ℝ) := by
  have hL := b.Lpos
  have hl := (div_le_iff₀ (by positivity)).mp hlo
  have hdC : 32*d ≤ 2^C := (show 32*d ≤ C by omega).trans Nat.lt_two_pow_self.le
  calc
    _ ≤ (l:ℝ)^l * 2^l / b.L^l := by
      gcongr
      exact_mod_cast Nat.factorial_le_pow l
    _ = ((l:ℝ)*2 / b.L)^l := by rw [div_pow, mul_pow]
    _ ≤ (32*(d:ℝ))^l := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ hL]
      linarith only [hl]
    _ ≤ _ := by
      rw [hk, ← pow_mul, mul_comm l C, pow_mul]
      exact_mod_cast Nat.pow_le_pow_left hdC l

private lemma label_mean (b : Band) {l k K : ℕ} (hlk : l < k) (hbig : 100 ≤ k)
    (hkb : K^200000 ≤ 2^(k^2)) (hcost : exp (10*b.L) ≤ K)
    (hmin : ∀ p ∈ b.P, 2^(k^19) ≤ p) :
    |b.ave l (k^8) - b.main| ≤ 1/(K:ℝ)^100000 := by
  let B : ℕ := 2^(k^2)
  have hk0 : 0 < k := by omega
  have hkB : k ≤ B := (Nat.le_pow (by decide : 0 < 2)).trans Nat.lt_two_pow_self.le
  have h2 : 2 ≤ B := (show 2 ≤ k by omega).trans hkB
  have hB0 : 0 < B := by omega
  have hK0 : 0 < (K:ℝ) := (exp_pos _).trans_le hcost
  have hl : (l:ℝ)+1 ≤ B := by exact_mod_cast (show l+1 ≤ B from hlk.trans_le hkB)
  have hf : (l.factorial:ℝ)*2^l + 1 ≤ (B:ℝ)^3 := by
    have hfac : l.factorial ≤ B := by
      calc
        _ ≤ k^k := (Nat.factorial_le hlk.le).trans (Nat.factorial_le_pow k)
        _ ≤ (2^k)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
        _ = B := by unfold B; rw [← pow_mul, pow_two]
    have hpow : 2^l ≤ B := Nat.pow_le_pow_right (by decide) (hlk.le.trans (Nat.le_pow (by decide)))
    have h : l.factorial * 2^l ≤ B^2 := by rw [pow_two]; exact Nat.mul_le_mul hfac hpow
    exact_mod_cast (show l.factorial * 2^l + 1 ≤ B^3 from
      h.trans_lt (Nat.pow_lt_pow_right h2 (by decide)))
  have he : exp (2*b.L) ≤ K := (exp_le_exp.2 (by linarith only [b.Lpos])).trans hcost
  -- Both the truncation and the least prime save at least twenty powers of B.
  have ht : (B:ℝ)^20 ≤ (2:ℝ)^(k^8) := by
    unfold B
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    calc
      k^2 * 20 ≤ k^2 * k := Nat.mul_le_mul_left _ (by omega)
      _ = k^3 := (pow_succ k 2).symm
      _ ≤ k^8 := Nat.pow_le_pow_right hk0 (by decide)
  have hy : (B:ℝ)^20 ≤ (2:ℝ)^(k^19) := ht.trans (pow_le_pow_right₀ (by norm_num)
    (Nat.pow_le_pow_right hk0 (by decide : 8 ≤ 19)))
  have hB2 : (2:ℝ) ≤ B := by exact_mod_cast h2
  have hKB : (K:ℝ)^200000 ≤ B := by exact_mod_cast hkb
  refine (b.ave_error l (k^8) (2^(k^19)) (Nat.one_le_pow _ _ (by decide)) hmin).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (B:ℝ) * (B:ℝ)^3 * K * (1/(B:ℝ)^20 + 1/(B:ℝ)^20) := by gcongr
    _ ≤ _ := by rw [← two_mul]; grow [hB2, hKB]

/-- Choose the label band and control the marker and its mean at the scale `k^C`. -/
theorem label_choice {d : ℕ} (hd : Stocks d) (l k C : ℕ) (hk : k = 2^l) (hl : 16*d ≤ l)
    (hbig : 100 ≤ k) (hkl : 2*d*l ≤ k) (hc : 100*d ≤ C)
    (hkb : (k^C)^200000 ≤ (2:ℕ)^(k^2)) :
    ∃ b : Band, LabelsOK b l k (k^C) (2^(k^22)) := by
  have hd0 : 0 < d := hd.1
  have hk0 : 0 < k := by omega
  have hlk : l < k := by rw [hk]; exact Nat.lt_two_pow_self
  have hm := label_mass hd l (by omega) (by rw [← hk]; omega)
  rw [← hk] at hm
  have hm1 : 1 ≤ harm (labelSet k) := by
    refine le_trans ?_ hm.1
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hl
  let b : Band := ⟨labelSet k, fun _ hp => (field_coord hp).1, hm1⟩
  have hlo : (l:ℝ)/(16*d) ≤ b.L := hm.1
  have hhi : b.L ≤ 2*(d:ℝ)*l := hm.2
  have hmin (p : ℕ) (hp : p ∈ b.P) : 2^(k^19) ≤ p := by
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (field_coord hp).2.1
    exact (Nat.pow_le_pow_right hk0 (by decide : 19 ≤ 20)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hcost : exp (10*b.L) ≤ (↑(k^C):ℝ) := by
    have hlog : log (k:ℝ) = l * log 2 := by simp [hk, log_pow]
    have hc' : 100 * (d:ℝ) ≤ C := by exact_mod_cast hc
    rw [Nat.cast_pow, ← le_log_iff_exp_le (by positivity), log_pow, hlog]
    calc
      _ ≤ 100 * (d:ℝ) * (l * (1/5:ℝ)) := by linarith only [hhi]
      _ ≤ _ := by gcongr; linarith only [log_two_gt_d9]
  refine ⟨b, rfl, hmin, ?_, hcost, hhi.trans (by exact_mod_cast hkl), ?_,
    label_marker b hd0 hk hc hlo, label_mean b hlk hbig hkb hcost hmin⟩
  · intro p hp
    refine (field_coord hp).2.2.trans_le (Nat.pow_le_pow_right (by decide) ?_)
    rw [pow_succ k 21, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  · refine le_trans ?_ b.main_bounds.1
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _)
      ((exp_le_exp.2 (by linarith only [b.Lpos])).trans hcost)

end E821
