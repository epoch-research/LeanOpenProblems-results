import Submission.DRC.Bounds

/-! Natural-power budgets for the hit-or-store construction. -/

namespace EG.Routing
open DRC (pow_mono_exp pow_pos_nat)

private lemma coeff {m c i j : ℕ} (hc : c ≤ m) (hm : 0 < m) (hij : i+1 ≤ j) :
    c*m^i ≤ m^j := by
  calc c*m^i ≤ m*m^i := Nat.mul_le_mul_right _ hc
       _ = m^(i+1) := (pow_succ' ..).symm
       _ ≤ _ := pow_mono_exp hm hij

lemma pattern_budget {m : ℕ} (hm : 1024 ≤ m) :
    (2*(m^30000*(m^30000*m^30000)))*m^1109000 ≤ m^1200000 := by
  rw [Nat.mul_assoc, ← pow_add, ← pow_add, ← pow_add]
  exact coeff (by omega) (by omega) (by decide)

lemma exception_budget {m r : ℕ} (hm : 1024 ≤ m) (hr : r ≤ m^7100) :
    (r*r)*(2*m^1200000) ≤ m^1215000 := by
  calc (r*r)*(2*m^1200000) ≤ (m^7100*m^7100)*(2*m^1200000) := by gcongr
       _ = 2*m^(7100+7100+1200000) := by simp only [pow_add]; ac_rfl
       _ ≤ _ := coeff (by omega) (by omega) (by decide)

/-- The double-counting bound `k*m^d ≤ 2*m^f` implies `k ≤ m^h` when the
exponent sum `h+d` covers `f+1`. -/
lemma heavy_budget {m k d f h : ℕ} (hm : 1024 ≤ m) (hk : k*m^d ≤ 2*m^f)
    (hs : f+1 ≤ h+d) : k ≤ m^h := by
  apply Nat.le_of_mul_le_mul_right (c := m^d) _ (pow_pos_nat (by omega) _)
  rw [← pow_add]
  exact hk.trans (coeff (by omega) (by omega) hs)

lemma vertex_budget {m r : ℕ} (hm : 1024 ≤ m) (hr : r ≤ m^7100) :
    (r+(r*r)*3)*m^970002 + m^881668 ≤ m^985000 := by
  have hp := pow_mono_exp (m := m) (by omega) (by decide : 7100 ≤ 7100+7100)
  have h := Nat.mul_le_mul hr hr
  rw [← pow_add] at h
  calc
    _ ≤ (m^(7100+7100)+m^(7100+7100)*3)*m^970002 + m^881668 := by gcongr; exact hr.trans hp
    _ = 4*m^(7100+7100+970002) + m^881668 := by rw [pow_add m (7100+7100) 970002]; ring
    _ ≤ 4*m^(7100+7100+970002) + m^(7100+7100+970002) := by
      exact Nat.add_le_add_left (pow_mono_exp (by omega) (by decide)) _
    _ = 5*m^(7100+7100+970002) := by omega
    _ ≤ _ := coeff (by omega) (by omega) (by decide)

lemma spoil_budget {m : ℕ} (hm : 1024 ≤ m) :
    m^1007200 + m^87201*m^1000001 < m^1109000 := by
  rw [← pow_add]
  have h := pow_mono_exp (m := m) (by omega) (by decide : 1007200 ≤ 87201+1000001)
  calc m^1007200 + m^(87201+1000001) ≤ 2*m^(87201+1000001) := by omega
       _ ≤ m^1087300 := coeff (by omega) (by omega) (by decide)
       _ < _ := pow_lt_pow_right₀ (show 1 < m by omega) (by decide)

lemma link_budget {m r : ℕ} (hm : 1024 ≤ m) (hr : r ≤ m^7100) :
    r*513 + m^920000 + m^920000 < m^950000 := by
  have h : r*513 ≤ m^920000 := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left 513 hr).trans (coeff (by omega) (by omega) (by decide))
  calc r*513 + m^920000 + m^920000 ≤ m^920000 + m^920000 + m^920000 := by gcongr
       _ = 3*m^920000 := by rw [Nat.succ_mul, Nat.two_mul]
       _ ≤ m^920001 := coeff (by omega) (by omega) (by decide)
       _ < _ := pow_lt_pow_right₀ (show 1 < m by omega) (by decide)

end EG.Routing
