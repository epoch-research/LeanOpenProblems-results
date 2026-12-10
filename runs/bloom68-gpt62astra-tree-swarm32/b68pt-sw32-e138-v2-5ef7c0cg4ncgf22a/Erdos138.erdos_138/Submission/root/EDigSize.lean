import Submission.EDigDefs

/-! # Explicit bound for compressed digit data -/

namespace E138.Dig

def ub (B m k : ℕ) := m * radix k ^ m * B + 1

set_option maxHeartbeats 600000 in
lemma sig_size {B m k q : ℕ} (hk : 3 ≤ k) (hB : 0 < B) (hq : q ≤ (k+1)^80) :
    (ub B m k * ub B m k * q^m) * ((m+1)*(k+1)^4*(B+1)^4 + 1) ≤
      (B+1)^8 * (k+1)^(200*(m+1)) := by
  let Y := k + 1
  let Z := B + 1
  have hY2 : 2 ≤ Y := by dsimp [Y]; omega
  have hY : 1 ≤ Y := by omega
  have hZ : 1 ≤ Z := by dsimp [Z]; omega
  have hR : radix k ≤ Y^4 := by
    have h8 : 8 ≤ Y^2 := by
      dsimp [Y]; nlinarith [Nat.mul_le_mul hk hk]
    dsimp [radix]
    calc _ ≤ Y^2*k^2 + 1 := by gcongr
         _ ≤ Y^4 := by dsimp [Y]; ring_nf; omega
  have hm : m+1 ≤ Y^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc m+1+1 ≤ (m+1)*2 := by omega
           _ ≤ (m+1)*Y := Nat.mul_le_mul_left _ hY2
           _ ≤ Y^m * Y := Nat.mul_le_mul_right Y ih
           _ = Y^(m+1) := (pow_succ Y m).symm
  have hRpos : 0 < radix k ^ m := by unfold radix; positivity
  have hub : ub B m k ≤ Z * Y ^ (5*m) := by
    calc ub B m k ≤ (m+1) * radix k ^ m * Z := by unfold ub; dsimp [Z]; ring_nf; omega
         _ ≤ Y^m * (Y^4)^m * Z := by gcongr
         _ = Z * Y ^ (5*m) := by
           rw [←pow_mul, ←pow_add, show m + 4*m = 5*m by omega]
           exact Nat.mul_comm _ _
  have hq' : q^m ≤ Y^(80*m) := by
    rw [pow_mul]; gcongr
  have hprod : 0 < (m+1)*Y^4*Z^4 := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (pow_pos (by omega : 0 < Y) _)) (pow_pos (by omega : 0 < Z) _)
  have hs : (m+1)*Y^4*Z^4 + 1 ≤ Z^4 * Y^(m+5) := by
    calc _ ≤ ((m+1)*Y^4*Z^4)*2 := by omega
         _ ≤ ((m+1)*Y^4*Z^4)*Y := Nat.mul_le_mul_left _ hY2
         _ ≤ (Y^m*Y^4*Z^4)*Y := by gcongr
         _ = Z^4 * Y^(m+5) := by rw [pow_add]; ring
  change (ub B m k * ub B m k * q^m) * ((m+1)*Y^4*Z^4+1) ≤ Z^8 * Y^(200*(m+1))
  calc _ ≤ ((Z*Y^(5*m))*(Z*Y^(5*m))*Y^(80*m))*(Z^4*Y^(m+5)) :=
             Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hub hub) hq') hs
       _ = Z^6 * ((Y^(5*m)*Y^(5*m)*Y^(80*m))*Y^(m+5)) := by ring
       _ = Z^6 * Y^(91*m+5) := by
         rw [← pow_add, ← pow_add, ← pow_add]; congr 2; omega
       _ ≤ Z^8 * Y^(200*(m+1)) := by
         exact Nat.mul_le_mul (pow_le_pow_right₀ hZ (by decide : 6 ≤ 8))
           (pow_le_pow_right₀ hY (by omega))

end E138.Dig
