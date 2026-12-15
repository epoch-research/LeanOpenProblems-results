import Submission.Layout

/-! Coordinates and harmonic mass of the two colors of prime lots. -/
namespace E821
open Finset Real

lemma field_coord {m n c p : ℕ} (hp : p ∈ fieldLots m n c) :
    p.Prime ∧ 2^(4*m) ≤ p ∧ p < 2^(4*n) := by
  obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
  obtain ⟨hmi, hin⟩ := mem_Ico.mp (mem_filter.mp hi).1
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp (mem_filter.mp hp).1
  refine ⟨(mem_filter.mp hp).2, le_trans ?_ hlo, hhi.trans_le ?_⟩
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 hmi)
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 hin)

/-- The half-open intervals of distinct lots do not overlap. -/
private lemma lot_index {p i j : ℕ} (hi : p ∈ lot 4 i) (hj : p ∈ lot 4 j) : i = j := by
  obtain ⟨hli, hui⟩ := mem_Ico.mp (mem_filter.mp hi).1
  obtain ⟨hlj, huj⟩ := mem_Ico.mp (mem_filter.mp hj).1
  have hij := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hli.trans_lt huj)
  have hji := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlj.trans_lt hui)
  omega

lemma colors (m n u v : ℕ) : Disjoint (fieldLots m n 0) (fieldLots u v 1) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨i, hi, hip⟩ := mem_biUnion.mp hp
  obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hq
  obtain rfl := lot_index hip hjp
  exact Nat.zero_ne_one ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem field_mass {d : ℕ} (hd : Stocks d) (m n c : ℕ) (hm : d ≤ m) (h : m+3 ≤ n) (hc : c ≤ 1) :
    log ((n:ℝ)/m)/(4*d) ≤ harm (fieldLots m n c) ∧
    harm (fieldLots m n c) ≤ d*(1+log ((n:ℝ)/m)) := by
  rw [harm, fieldLots, sum_biUnion]
  · exact supply_sum_of_gap 4 d hd.1 hd.2 m n c hm h hc
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (lot_index hi hj)

/-- Rounding the block length down retains at least half the relative increment. -/
theorem block_mass {d : ℕ} (hd : Stocks d) (m D : ℕ) (hm : d ≤ m) (hD : 1 ≤ D) (hg : 4*D ≤ m) :
    baseLot d D ≤ harm (fieldLots m (m+m/D) 0) := by
  have hm0 : 0 < m := hd.1.trans hm
  have hq : 4 ≤ m/D := (Nat.le_div_iff_mul_le hD).2 hg
  have hfloor : m ≤ m/D * (2*D) := by
    have := Nat.lt_div_mul_add (a := m) hD
    rw [mul_left_comm]
    omega
  refine le_trans ?_ (field_mass hd m (m+m/D) 0 hm (by omega) (by decide)).1
  unfold baseLot
  refine div_le_div_of_nonneg_right (log_le_log (by positivity) ?_) (by positivity)
  rw [Nat.cast_add, add_div, div_self (by positivity)]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hfloor

/-- The ratio of the label endpoints is `k = 2^l`, so their log gap is `l * log 2`. -/
theorem label_mass {d : ℕ} (hd : Stocks d) (l : ℕ) (hl : 4 ≤ l) (hk : d ≤ 2^l) :
    (l:ℝ)/(16*d) ≤ harm (labelSet (2^l)) ∧ harm (labelSet (2^l)) ≤ 2*(d:ℝ)*l := by
  let k : ℕ := 2^l
  have hk4 : 4 ≤ k := hl.trans (Nat.lt_two_pow_self (n := l)).le
  have hkm : k ≤ k^20 := Nat.le_self_pow (by decide) k
  have hgap : k^20 + 3 ≤ k^21 := by
    rw [pow_succ k 20]
    have := Nat.mul_le_mul_left (k^20) hk4
    omega
  have hlog : log (k:ℝ) = l * log 2 := by simp [k, log_pow]
  have h := field_mass hd (k^20) (k^21) 1 (hk.trans hkm) hgap le_rfl
  push_cast at h
  rw [pow_succ (k:ℝ) 20, mul_div_cancel_left₀ _ (by positivity), hlog] at h
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · calc
      _ = (l:ℝ) * (1/4) / (4*d) := by ring
      _ ≤ _ := by
        gcongr
        linarith [log_two_gt_d9]
  · calc
      _ ≤ d*((l:ℝ) + l*1) := by
        gcongr
        · exact_mod_cast (show 1 ≤ l by omega)
        · linarith [log_two_lt_d9]
      _ = _ := by ring

end E821
