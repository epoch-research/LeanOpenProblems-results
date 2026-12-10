import FormalConjecturesUtil
/-! # Factorial-spaced pairwise coprime auxiliary moduli -/
namespace E138
def qFunc (m T : ℕ) (j : Fin m) : ℕ := m.factorial * (T + j.val) + 1
def qBound (m T : ℕ) : ℕ := m.factorial * (T + m) + 1
theorem qFunc_pos (m T : ℕ) (j : Fin m) : 0 < qFunc m T j := Nat.succ_pos _
theorem qFunc_le_qBound (m T : ℕ) (j : Fin m) : qFunc m T j ≤ qBound m T :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left j.isLt.le _)) 1
theorem le_qFunc (m T : ℕ) (j : Fin m) : T ≤ qFunc m T j := by
  have h := Nat.mul_le_mul_right (T+j.val) (Nat.factorial_pos m)
  simp at h
  unfold qFunc; omega
theorem qBound_ge_two (m T : ℕ) (ht : 0 < T) : 2 ≤ qBound m T := by
  have h := Nat.mul_le_mul_right (T+m) (Nat.factorial_pos m)
  simp at h
  unfold qBound; omega
theorem qFunc_coprime (m T : ℕ) : Pairwise (fun a b : Fin m => Nat.Coprime (qFunc m T a) (qFunc m T b)) := by
  have h_lt {i j : Fin m} (hij : i < j) : Nat.Coprime (qFunc m T i) (qFunc m T j) := by
    have hpos : 0 < j.val-i.val := Nat.sub_pos_of_lt hij
    have hle : j.val-i.val ≤ m := (Nat.sub_le ..).trans j.isLt.le
    have hf : (qFunc m T i).Coprime m.factorial := by simp [qFunc]
    have hq : qFunc m T j = qFunc m T i + m.factorial*(j.val-i.val) := by
      have hh : j.val=i.val+(j.val-i.val) := by have := hij.le; omega
      unfold qFunc; nth_rw 1 [hh]; ring
    rw [hq,Nat.coprime_self_add_right]
    exact hf.mul_right (hf.of_dvd_right (Nat.dvd_factorial hpos hle))
  intro i j hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact h_lt h
  · exact (h_lt h).symm
theorem pow_le_prod_qFunc (m T : ℕ) : T^m ≤ ∏ j, qFunc m T j := by
  simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun (j : Fin m) _ => le_qFunc m T j)
end E138
