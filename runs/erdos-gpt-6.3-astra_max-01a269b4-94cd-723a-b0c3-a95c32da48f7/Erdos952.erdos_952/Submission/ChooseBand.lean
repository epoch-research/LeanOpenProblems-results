import Submission.Ordering
import Submission.Budget
import Submission.Family
/-! The reciprocal mass available to one chain forces a band with many
light predictions and negligible transport cost on the short levels. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators
variable {K l j h : ℕ} {z : Path} {D : Pref} {I : Finset SP}

private theorem bad_band (hI : Band j I) (hi : I.Nonempty) (l : ℕ) (z : Path) (D : Pref)
    (hbad : ¬ (((1:ℝ)/4000 ≤ 𝔼 i ∈ I, light (501*j/1000) l z D i) ∧
      ∑ i ∈ I, budget l (predict l z clear D) i ≤ E (-60) * (I.card / E j))) :
    ∑ i ∈ I, (light (501*slot i/1000) l z D i - 1/2000) / E (slot i) ≤
      E 60 * (∑ i ∈ I, budget l (predict l z clear D) i) - ((I.card:ℝ) / E j) / 4000 := by
  have he : ∑ i ∈ I, (light (501*slot i/1000) l z D i - 1/2000) / E (slot i) =
      ((∑ i ∈ I, light (501*j/1000) l z D i) - I.card * (1/2000:ℝ)) / E j := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun i h ↦ by rw [hI.slot_eq h]
  rw [he,sub_div,mul_div_right_comm (I.card:ℝ) (1/2000)]
  by_cases hc : ∑ i ∈ I, budget l (predict l z clear D) i ≤ E (-60) * (I.card / E j)
  · have hx := le_of_not_ge fun h ↦ hbad ⟨h,hc⟩
    rw [avg_le_sum hi] at hx
    have hn : 0 ≤ E 60 * ∑ i ∈ I, budget l (predict l z clear D) i :=
      mul_nonneg (E_nonneg _) (sum_nonneg fun _ _ ↦ budget_nn ..)
    have hd := div_le_div_of_nonneg_right hx (E_nonneg j)
    rw [mul_div_right_comm] at hd
    linarith only [hn,hd]
  have hx := (sum_le_sum (s:=I) (g:=fun _ ↦ (1:ℝ)) fun i _ ↦ light_le (501*j/1000) l z D i)
  rw [sum_const, nsmul_eq_mul, mul_one] at hx
  have hn := mul_le_mul_of_nonneg_left (le_of_not_ge hc) (E_nonneg 60)
  rw [← mul_assoc, E_mul, show 60+(-60)=(0:ℤ) by decide, E_zero, one_mul] at hn
  linarith only [hn, div_le_div_of_nonneg_right hx (E_nonneg j),
    div_nonneg (Nat.cast_nonneg I.card) (E_nonneg j)]

theorem choose_band {S : Finset ℕ} {F : ℕ → Finset SP}
    (hK : 1 ≤ K) (hh : 100 ≤ h) (hk : K ≤ 2^h)
    (hf : ∀ j ∈ S, Ready K j h ∧ Band j (F j) ∧ E ((j:ℤ)-h) ≤ ((F j).card:ℝ))
    (hm : 4000 * (E 60 * (100000*((K:ℝ)+1))) < ∑ j ∈ S, ((F j).card:ℝ) / E j)
    (w : Walk K (2^l) z) (hl : ∑ i ∈ S.biUnion F, slot i ≤ l) :
    let D := before (S.biUnion F)
    ∃ j ∈ S, ((1:ℝ)/4000 ≤ 𝔼 i ∈ F j, light (501*j/1000) l z D i) ∧
      ∑ i ∈ F j, budget l (predict l z clear D) i ≤ E (-60) * ((F j).card / E j) := by
  intro D
  have hd : (S : Set ℕ).PairwiseDisjoint F := by
    rw [pairwiseDisjoint_iff]
    rintro a ha b hb ⟨i,hi⟩
    exact ((hf a ha).2.1.slot_eq (mem_inter.mp hi).1).symm.trans ((hf b hb).2.1.slot_eq (mem_inter.mp hi).2)
  have hp (i) (hi : i ∈ S.biUnion F) : 10^6*h ≤ slot i := by
    obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
    rw [(hf j hj).2.1.slot_eq hi]; have := (hf j hj).1.room; omega
  have hn := many_light hh hk w hp hl
  have hu := total_budget w hK (ordered (S.biUnion F))
  rw [sum_biUnion hd] at hn hu
  by_contra hno
  have hall := sum_le_sum (s:=S) fun j hj ↦ bad_band (hf j hj).2.1 (card_nonempty (hf j hj).2.2)
    l z D (fun h ↦ hno ⟨j,hj,h⟩)
  rw [sum_sub_distrib, ← mul_sum, ← sum_div] at hall
  have h := (sub_nonneg.mp (hn.trans hall)).trans (mul_le_mul_of_nonneg_left hu (E_nonneg _))
  exact hm.not_ge ((div_le_iff₀' (by norm_num : 0 < (4000:ℝ))).mp h)
end Moat.Start
