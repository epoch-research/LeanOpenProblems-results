import Submission.ParamRare
import Submission.Param10
import Submission.Param22
import Submission.Param24

/-! # Simultaneous parameter bounds for the tag map and sparse splice -/
namespace E138
open Filter Finset

/-- The interval exponent `L` determines fixed digit and chart counts. After all other fixed
constants have been chosen, the radix and pairwise coprime auxiliary moduli can be chosen
for every sufficiently large scale. -/
theorem parameters (L : ℕ) : ∃ s B m : ℕ, 2 ≤ s ∧ 1 ≤ B ∧ 1 ≤ m ∧
    ∀ K C : ℕ, ∀ᶠ t : ℕ in atTop,
      let k := B*m*t
      let N : ℕ := 2^(L*k)
      ∃ (R Q : ℕ) (q : Fin m → ℕ), 1 < R ∧ 2 ≤ Q ∧
        (∀ j, 0 < q j ∧ q j ≤ Q) ∧ Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)) ∧
        K*N < R^B ∧ 16*B*R^2*k^4 < ∏ j, q j ∧
        2*(((N+1)^2 : ℕ) : ℝ)*(1/(s:ℝ))^(k/16) +
        2*((((k+1)^C * Q^(3*m+8*(B+1)^2)) : ℕ) : ℝ)*(1-1/(s:ℝ))^(k/2) < 1 := by
  let s : ℕ := 2^(128*(L+1))
  let B := 128*s*(L+1)
  let m := (B+1)^3
  have hs : 2 ≤ s := (show 2 = (2:ℕ)^1 by norm_num) ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 128*(L+1) by omega))
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide : 0<128) (lt_of_lt_of_le (by decide : 0<2) hs)) (L.succ_pos)
  have hm : 0 < m := pow_pos B.succ_pos 3
  refine ⟨s,B,m,hs,hB,hm,?_⟩
  intro K C
  filter_upwards [param22_gap B m L K hB hm, param10_generic B m L hB hm,
    rare_term_eventual L s C hs, eventually_gt_atTop (0:ℕ)] with t hgap hgen hrare ht
  let k := B*m*t
  let N : ℕ := 2^(L*k)
  let R : ℕ := 2^((L+1)*m*t)
  let T : ℕ := 2^(3*(L+1)*t)
  let Q := qBound m T
  have hgap' : K*N < R^B ∧ 16*B*R^2*k^4 < T^m := by simpa only [R,N,k,T,mul_assoc] using hgap
  have hgen' : 2 * (((N+1)^2:ℕ):ℝ) * (1/(s:ℝ))^(k/16) < 1/2 := by simpa only [k,N,s,mul_assoc] using hgen
  have hrare' : 2 * ((((k+1)^C * Q^(3*m+8*(B+1)^2)):ℕ):ℝ) * (1-1/(s:ℝ))^(k/2) < 1/2 := hrare
  refine ⟨R,Q,qFunc m T,?_,qBound_ge_two m T (pow_pos (by decide : 0 < (2:ℕ)) _),
    fun j ↦ ⟨qFunc_pos m T j,qFunc_le_qBound m T j⟩,qFunc_coprime m T,hgap'.1,
    hgap'.2.trans_le (pow_le_prod_qFunc m T),?_⟩
  · exact Nat.one_lt_pow (Nat.mul_pos (Nat.mul_pos L.succ_pos hm) ht).ne' (by decide)
  · linarith only [hgen',hrare']
end E138
