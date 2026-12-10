import FormalConjecturesUtil

/-! A numerical closure estimate for the cardinality bound in Erdős problem 126. -/

namespace Erdos126

lemma numeric_cardinality_closure {k N h m L : ℝ}
    (hk : 1 ≤ k) (hN : 0 < N) (hh : 0 < h) (hm : 0 ≤ m)
    (hL : L ≤ 2 * h) (hheight : h ≤ (k ^ 2 + 1) * m)
    (hcombined : N * m ≤
      k * (2 * (k * N * L / (16 * k ^ 4) + k ^ 2 * (16 * k ^ 4) * L))) :
    N ≤ 256 * k ^ 9 := by
  have hkpos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hkne : k ≠ 0 := ne_of_gt hkpos
  have hk2 : 1 ≤ k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
  have hheight' : h ≤ 2 * k ^ 2 * m := by
    calc
      h ≤ (k ^ 2 + 1) * m := hheight
      _ ≤ (2 * k ^ 2) * m :=
        mul_le_mul_of_nonneg_right (by linarith only [hk2]) hm
  have hbound : N * h ≤ (N / 4 + 64 * k ^ 9) * (2 * h) := by
    calc
      N * h ≤ N * (2 * k ^ 2 * m) :=
        mul_le_mul_of_nonneg_left hheight' hN.le
      _ = (2 * k ^ 2) * (N * m) := by ring
      _ ≤ (2 * k ^ 2) *
          (k * (2 * (k * N * L / (16 * k ^ 4) + k ^ 2 * (16 * k ^ 4) * L))) :=
        mul_le_mul_of_nonneg_left hcombined (by positivity)
      _ = (N / 4 + 64 * k ^ 9) * L := by
        field_simp [hkne]
        ring
      _ ≤ (N / 4 + 64 * k ^ 9) * (2 * h) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
  have hfinal : N * h ≤ (256 * k ^ 9) * h := by
    nlinarith only [hbound]
  exact (mul_le_mul_iff_left₀ hh).mp hfinal

end Erdos126
