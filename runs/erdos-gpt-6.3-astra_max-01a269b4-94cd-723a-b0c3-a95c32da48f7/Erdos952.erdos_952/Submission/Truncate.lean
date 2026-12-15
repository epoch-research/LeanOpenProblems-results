import Submission.Harness
/-! Truncation of predictions in the positive case. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h b l u c : ℕ} {I : Finset SP} {z : Path} {g : Pred}

/-- Trimming bounds each weight by `E c / i.p`, so the mass bound on `f`
controls the height of the mixed test. -/
private def trimmedTest (c : ℕ) {i : SP} (f : Test i b) (v : F i → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hv' : ∑ a, v a ≤ 1) : Test i c where
  val := mix (trim c v) f
  lo := mix_nn (trim_nn c hv) f
  hi x := by
    have hp : 0 < (i.p:ℝ) := Nat.cast_pos.mpr i.prime.pos
    have hcap (a : F i) : trim c v a ≤ E c / i.p := by
      rw [le_div_iff₀ hp, mul_comm, trim]
      split
      · simp
      · rename_i ha
        exact le_of_not_gt ha
    calc
      _ ≤ ∑ a, (E c / i.p) * f (a+x) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hcap a) (f.lo _)
      _ ≤ E c := by
        rw [← mul_sum, shift_sum]
        exact (mul_le_mul_of_nonneg_left f.mass (by positivity)).trans (div_mul_cancel₀ _ hp.ne').le
  mass := mix_mass (trim_nn c hv) ((sum_le_sum fun a _ ↦ trim_le c hv a).trans hv') f

/-- Every removed translation contributes at most its weight times the block peak. -/
private theorem trim_loss (u c : ℕ) (z : Path) (f : Tests b) (i : SP) (t : ℕ)
    {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) :
    (𝔼 s ∈ blk u t, mix v (f i) (pos z i s)) -
    (𝔼 s ∈ blk u t, mix (trim c v) (f i) (pos z i s)) ≤ peak u z f i t * heavy c v := by
  have he : heavy c v = ∑ a, (v a - trim c v a) := by
    rw [sum_sub_distrib, ← trim_sum c v, add_sub_cancel_left]
  unfold mix
  rw [expect_sum_comm, expect_sum_comm, he, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← mul_expect, ← mul_expect, ← sub_mul, mul_comm (peak u z f i t)]
  exact mul_le_mul_of_nonneg_left (peak_ge ..) (sub_nonneg.mpr (trim_le c hv a))

theorem truncate_R (hu : u ≤ l) (w : Walk K (2^l) z) (hI : I.Nonempty) (hg : Good l g)
    (f : Tests b) {T L V : ℝ} (ht : 0 ≤ T)
    (htail : ∀ t ∈ times l, (𝔼 i ∈ I, if T < peak u z f i t then peak u z f i t else 0) ≤ L)
    (hv : (𝔼 i ∈ I, 𝔼 t ∈ times l, heavy c (g i t)) ≤ V) :
    ∃ z' : Path, Walk K (2^u) z' ∧ ∃ f' : Tests c,
      R I l u z f g clear ≤ score I u z' f' clear + T*V + L := by
  let A (i : SP) (t : ℕ) := 𝔼 s ∈ blk u t, mix (trim c (g i t)) (f i) (pos z i s)
  obtain ⟨t, ht', ha⟩ := ex_avg_le (times_ne l) (fun t ↦ 𝔼 i ∈ I, A i t)
  rw [expect_comm (times l) I] at ha
  let f' : Tests c := fun i ↦ trimmedTest c (f i) (g i t) (hg i t ht').1 (hg i t ht').2
  let z' : Path := fun s ↦ z (start u t + s)
  refine ⟨z', w.sub (start_le hu ht'), f', ?_⟩
  have hs : (𝔼 i ∈ I, 𝔼 a ∈ times l, A i a) ≤ score I u z' f' clear := by
    refine ha.trans ?_
    rw [score, avg_le_sum hI, card_mul_expect]
    refine sum_le_sum fun i _ ↦ ?_
    unfold A
    rw [avg_blk_shift]
    exact le_rfl
  calc
    R I l u z f g clear ≤ 𝔼 i ∈ I, 𝔼 a ∈ times l, (A i a + T * heavy c (g i a) +
        if T < peak u z f i a then peak u z f i a else 0) := by
      refine expect_le_expect fun i _ ↦ expect_le_expect fun a ha' ↦ ?_
      obtain ⟨hn, hm⟩ := hg i a ha'
      rw [add_assoc, ← sub_le_iff_le_add']
      refine (trim_loss u c z f i a hn).trans ?_
      split
      · exact (mul_le_of_le_one_right (peak_nn ..) ((heavy_le c hn).trans hm)).trans
          (le_add_of_nonneg_left (mul_nonneg ht (heavy_nn c hn)))
      · rename_i hp
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt hp) (heavy_nn c hn)
    _ ≤ _ := by
      simp_rw [expect_add_distrib, ← mul_expect]
      refine add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left hv ht)) ?_
      rw [expect_comm]
      exact expect_le (times_ne l) htail
end Moat
