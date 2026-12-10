import FormalConjecturesUtil

/-! # Staggered floor charts of a nearly integral rotation -/
namespace Erdos138.Stagger21
open Finset
private lemma sum_periodic_rises {m : ℕ} (f : ℕ → ℤ) (hf : ∀ j, f (j+m) = f j + 1) (e : ℕ) :
    ∑ j ∈ range m, (f (e+j) - f j) = (e : ℤ) := by
  induction e with
  | zero => simp
  | succ e he =>
      have hs := Finset.sum_range_sub (fun j => f (e+j)) m
      simp only [Nat.add_zero, hf, add_sub_cancel_left] at hs
      have hc (j : ℕ) : f (e+1+j) - f j = (f (e+(j+1)) - f (e+j)) + (f (e+j) - f j) := by
        rw [show e+1+j = e+(j+1) by omega]; abel
      simp_rw [hc]
      rw [sum_add_distrib, hs, he]
      push_cast; abel

theorem one_coord {k m e : ℕ} (hm : 0 < m) (x y : ℝ) (z : ℤ)
    (h : |y-z| *k*m ≤ (e : ℝ)) :
    ∃ S : Finset (Fin m), S.card ≤ 2*e ∧ ∀ j : Fin m, j ∉ S → ∀ t : ℕ, t < k →
       ⌊x + t*y + (j.val : ℝ)/m⌋ = ⌊x + (j.val : ℝ)/m⌋ + (t : ℤ)*z := by
  classical
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let f (j : ℕ) : ℤ := ⌊x - (e:ℝ)/m + (j : ℝ)/m⌋
  have finc : Monotone f := fun i j hij => Int.floor_le_floor (by gcongr)
  have hperiod : ∀ j, f (j+m) = f j + 1 := by
    intro j
    unfold f
    rw [Nat.cast_add, add_div, div_self hm'.ne', ← add_assoc, Int.floor_add_one]
  let S := univ.filter (fun j : Fin m => f j.val < f (2*e+j.val))
  refine ⟨S, ?_, ?_⟩
  · have hsum : ∑ j : Fin m, (f (2*e+j.val) - f j.val) = (2*e : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f (2*e+j) - f j)]
      exact sum_periodic_rises f hperiod _
    have hcard : (S.card : ℤ) ≤ ((2*e : ℕ) : ℤ) := by
      dsimp only [S]
      rw [← Finset.sum_boole, ← hsum]
      apply sum_le_sum
      intro j hj
      have hle := finc (show j.val ≤ 2*e+j.val by omega)
      split <;> omega
    exact_mod_cast hcard
  intro j hj t ht
  have heq : f (2*e+j.val) = f j.val := by
    have hle := finc (show j.val ≤ 2*e+j.val by omega)
    simpa [S, le_antisymm_iff, hle] using (show f (2*e+j.val) ≤ f j.val from by simpa [S] using hj)
  have hs : |(t : ℝ)*(y-z)| ≤ (e : ℝ)/m := by
    rw [le_div_iff₀ hm', abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
    refine le_trans ?_ h
    rw [mul_comm (t : ℝ)]; gcongr
  have h0 : (0:ℝ) ≤ (e:ℝ)/m := by positivity
  have hleft : x - e/m + (j.val : ℝ)/m ≤ x + t*(y-z) + (j.val : ℝ)/m := by
    linarith [(abs_le.mp hs).1]
  have hright : x + t*(y-z) + (j.val : ℝ)/m ≤ x - e/m + ((2*e+j.val : ℕ):ℝ)/m := by
    push_cast; rw [add_div, mul_div_assoc]; linarith [(abs_le.mp hs).2]
  have hleft' : x - e/m + (j.val : ℝ)/m ≤ x + (j.val : ℝ)/m := by linarith
  have hright' : x + (j.val : ℝ)/m ≤ x - e/m + ((2*e+j.val : ℕ):ℝ)/m := by
    push_cast; rw [add_div, mul_div_assoc]; linarith
  have hmid : ⌊x + t*(y-z) + (j.val:ℝ)/m⌋ = f j.val :=
    le_antisymm ((Int.floor_le_floor hright).trans heq.le) (Int.floor_le_floor hleft)
  have hmid' : ⌊x + (j.val : ℝ)/m⌋ = f j.val :=
    le_antisymm ((Int.floor_le_floor hright').trans heq.le) (Int.floor_le_floor hleft')
  rw [show x + (t : ℝ)*y + (j.val:ℝ)/m = (x + t*(y-z) + (j.val:ℝ)/m) + (((t:ℤ)*z : ℤ):ℝ) by
      push_cast; ring, Int.floor_add_intCast, hmid, hmid']

theorem exists_bad_charts {ι : Type*} [Fintype ι] {k m e : ℕ} (hm : 0 < m)
    (x y : ι → ℝ) (z : ι → ℤ) (h : ∀ i, |y i - z i| *k*m ≤ (e : ℝ)) :
    ∃ S : Finset (Fin m), S.card ≤ Fintype.card ι*(2*e) ∧ ∀ j : Fin m, j ∉ S →
      ∀ (i : ι) (t : ℕ), t < k → ⌊x i + t*y i + (j.val : ℝ)/m⌋ =
         ⌊x i + (j.val : ℝ)/m⌋ + (t : ℤ)*z i := by
  classical
  choose T hT hT' using fun i => one_coord hm (x i) (y i) (z i) (h i)
  refine ⟨univ.biUnion T, card_biUnion_le.trans ?_, ?_⟩
  · calc ∑ i, (T i).card ≤ ∑ _i : ι, 2*e := sum_le_sum fun i _ => hT i
         _ = _ := by simp
  · intro j hj i t ht
    exact hT' i j (fun hji => hj (mem_biUnion.mpr ⟨i, mem_univ _, hji⟩)) t ht
/-- Convenient real tolerance version: `e=⌈η*m⌉`. -/
theorem exists_bad_charts_of_tolerance {ι : Type*} [Fintype ι] {k m : ℕ}
    (hm : 0 < m) (η : ℝ) (x y : ι → ℝ) (z : ι → ℤ) (h : ∀ i, |y i - z i| *k ≤ η) :
    ∃ S : Finset (Fin m), S.card ≤ Fintype.card ι*(2*⌈η*m⌉₊) ∧ ∀ j : Fin m, j ∉ S →
      ∀ (i : ι) (t : ℕ), t < k → ⌊x i + t*y i + (j.val : ℝ)/m⌋ =
         ⌊x i + (j.val : ℝ)/m⌋ + (t : ℤ)*z i := by
  apply exists_bad_charts hm
  exact fun i => (mul_le_mul_of_nonneg_right (h i) (Nat.cast_nonneg _)).trans (Nat.le_ceil _)

end Erdos138.Stagger21
