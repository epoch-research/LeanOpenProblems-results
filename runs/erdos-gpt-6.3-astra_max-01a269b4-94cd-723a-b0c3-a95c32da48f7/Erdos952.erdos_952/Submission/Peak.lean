import Submission.Harness
/-! Selecting a translated block from a tail bound for shift maxima. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h b l u v q a : ℕ} {I : Finset SP} {z : Path}

/-- Translate tests independently to realize any given selection of peaks. -/
theorem realize_peak {t : ℕ} (ht : t ∈ times l) (hu : u ≤ l) (w : Walk K (2^l) z)
    (I : Finset SP) (f : Tests b) :
    ∃ z' : Path, Walk K (2^u) z' ∧ ∃ f' : Tests b,
      score I u z' f' clear = 𝔼 i ∈ I, peak u z f i t := by
  choose A hA using fun i ↦ peak_choice u z f i t
  refine ⟨_, w.sub (start_le hu ht), fun i ↦ (f i).shift (A i), ?_⟩
  refine expect_congr rfl fun i _ ↦ ?_
  rw [← hA i, avg_blk_shift]
  rfl

/-- The largest dyadic threshold below a tail value already pays for it. -/
private theorem dyadic_majorant (q b : ℕ) {x : ℝ} (hx : x ≤ E b) :
    (if E q < x then x else 0) ≤
      ∑ y ∈ Icc q b, if E y ≤ x then E ((y:ℤ)+1) else 0 := by
  rw [← sum_filter]
  split
  · rename_i ht
    have hqb : q ≤ b := by exact_mod_cast E_le.mp (ht.le.trans hx)
    let S := (Icc q b).filter fun y : ℕ ↦ E y ≤ x
    have hs : S.Nonempty := ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hqb⟩, ht.le⟩⟩
    obtain ⟨y, hy, hmax⟩ := exists_max_image S id hs
    refine le_trans ?_ (single_le_sum (f := fun y : ℕ ↦ E ((y:ℤ)+1)) (fun _ _ ↦ E_nonneg _) hy)
    by_contra! hnext
    have hsucc : E ↑(y+1) ≤ x := by simpa using hnext.le
    have hsb : y+1 ≤ b := by exact_mod_cast E_le.mp (hsucc.trans hx)
    have hqy := (mem_Icc.mp (mem_filter.mp hy).1).1
    exact Nat.not_succ_le_self y (hmax (y+1) (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega, hsb⟩, hsucc⟩))
  · exact sum_nonneg fun _ _ ↦ E_nonneg _

/-- Select a high bin; a may be negative. -/
theorem peak_tail (sc : Scale K j h) (hb : b ≤ j+1)
    (hn : E ((j:ℤ)-v) ≤ (I.card:ℝ)) (f : Tests b) (z : Path) (t u q : ℕ) (a : ℤ)
    (ht : E a < 𝔼 i ∈ I, if E q < peak u z f i t then peak u z f i t else 0) :
    ∃ y : ℕ, q ≤ y ∧ y ≤ b ∧ ∃ J ⊆ I,
      E ((j:ℤ)-v+a-y-3*h) ≤ (J.card:ℝ) ∧ ∀ i ∈ J, E y ≤ peak u z f i t := by
  have hh := sc.hbig
  have hbins : ((Icc q b).card:ℝ) ≤ E ((h:ℤ)+1) := by
    have hj := sc.hj
    have hc : (Icc q b).card ≤ j+j := by rw [Nat.card_Icc]; omega
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_add]
    exact E_sum_le sc.jE sc.jE
  by_contra hnobin
  apply ht.not_ge
  rw [avg_le_sum (card_nonempty hn)]
  calc
    _ ≤ ∑ i ∈ I, ∑ y ∈ Icc q b,
        if E y ≤ peak u z f i t then E ((y:ℤ)+1) else 0 :=
      sum_le_sum fun i _ ↦ dyadic_majorant q b (peak_le u z f i t)
    _ ≤ ∑ _y ∈ Icc q b, E ((j:ℤ)-v+a-3*h+1) := by
      rw [sum_comm]
      refine sum_le_sum fun y hy ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      let J := I.filter fun i ↦ E y ≤ peak u z f i t
      obtain ⟨hqy, hyb⟩ := mem_Icc.mp hy
      have hJ : (J.card:ℝ) ≤ E ((j:ℤ)-v+a-y-3*h) := by
        refine le_of_not_ge fun hgood ↦ hnobin ⟨y, hqy, hyb, J, filter_subset .., hgood, ?_⟩
        exact fun _ hi ↦ (mem_filter.mp hi).2
      refine (mul_le_mul_of_nonneg_right hJ (E_nonneg _)).trans ?_
      rw [E_mul, E_le]; omega
    _ ≤ (I.card:ℝ) * E a := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hbins (E_nonneg _)).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right hn (E_nonneg _)))
      rw [E_mul, E_mul, E_le]; omega

/-- Select a smaller dyadic block. -/
theorem score_block (hu : u ≤ l) (w : Walk K (2^l) z) (I : Finset SP) (f : Tests b) :
    ∃ z' : Path, Walk K (2^u) z' ∧ score I l z f clear ≤ score I u z' f clear := by
  obtain ⟨t, ht, hs⟩ := ex_avg_le (times_ne l)
    (fun t ↦ 𝔼 i ∈ I, 𝔼 s ∈ blk u t, f i (pos z i s))
  rw [expect_comm (times l) I] at hs
  simp_rw [avg_blk hu] at hs
  refine ⟨_, w.sub (start_le hu ht), hs.trans (le_of_eq ?_)⟩
  refine expect_congr rfl fun i _ ↦ ?_
  rw [avg_blk_shift]
  rfl
end Moat
