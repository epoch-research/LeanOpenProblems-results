import Submission.Finite
/-! # Near-maximal normalized incidence counts -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}
open Filter

private lemma peak_ratio_le (he : 0 < ε) (hA : Reg Q d a L A) (hB : Reg Q d b L B)
    {R : ℝ} (hLR : L ≤ R) :
    count (main Q d a b L A B) / fee L a b ε ≤ R ^ a * R ^ b := by
  classical
  have hsub : main Q d a b L A B ⊆ A ×ˢ B := by
    unfold main clean
    exact (filter_subset _ _).trans (filter_subset _ _)
  calc
    _ ≤ count (main Q d a b L A B) :=
      div_le_self (cnt0 _) ((one_le_pow₀ hA.one).trans (fee_le hA.one he a b))
    _ ≤ count (A ×ˢ B) := cnt_mono hsub
    _ = count A * count B := cnt_product A B
    _ ≤ _ := mul_le_mul (hA.raise hLR).size (hB.raise hLR).size (cnt0 _)
      (pow_nonneg (hA.raise hLR).Lpos.le _)

private lemma choose_peak (he : 0 < ε) (r : ℝ) (hr : 0 < r)
    (hw : ∃ (R : ℝ) (U V : Family I), Reg Q d a R U ∧ Reg Q d b R V ∧
      r * fee R a b ε < count (main Q d a b R U V)) :
    ∃ (L : ℝ) (A B : Family I), Reg Q d a L A ∧ Reg Q d b L B ∧
      r < count (main Q d a b L A B) / fee L a b ε ∧
      ∀ (M : ℝ) (X Y : Family I), M ≤ L → Reg Q d a M X → Reg Q d b M Y →
        count (main Q d a b M X Y) / fee M a b ε ≤
          2 * (count (main Q d a b L A B) / fee L a b ε) := by
  obtain ⟨R, U, V, hU, hV, hbig⟩ := hw
  let S : Set ℝ := {x | ∃ (M : ℝ) (X Y : Family I), M ≤ R ∧ Reg Q d a M X ∧
    Reg Q d b M Y ∧ x = count (main Q d a b M X Y) / fee M a b ε}
  have hb : BddAbove S := by
    refine ⟨R ^ a * R ^ b, ?_⟩
    rintro x ⟨M, X, Y, hM, hX, hY, rfl⟩
    exact peak_ratio_le he hX hY hM
  have hmem : count (main Q d a b R U V) / fee R a b ε ∈ S :=
    ⟨R, U, V, le_rfl, hU, hV, rfl⟩
  have hs : r < sSup S :=
    ((lt_div_iff₀ (fee_pos hU.Lpos a b ε)).mpr hbig).trans_le (le_csSup hb hmem)
  -- Keep the original threshold as well as half the supremum.
  obtain ⟨x, ⟨L, A, B, hL, hA, hB, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup ⟨_, hmem⟩ (max_lt hs (half_lt_self (hr.trans hs)))
  obtain ⟨hlarge, hhalf⟩ := max_lt_iff.mp hx
  refine ⟨L, A, B, hA, hB, hlarge, ?_⟩
  intro M X Y hM hX hY
  refine (le_csSup hb ?_).trans ?_
  · exact ⟨M, X, Y, hM.trans hL, hX, hY, rfl⟩
  · exact ((div_lt_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hhalf).le

private lemma scale_peak {x y : ℝ} (ha : 1 ≤ a) (hL : 0 < L) (hD : 0 < D)
    (h : x / fee (L / D) a b ε ≤ 2 * (y / fee L a b ε)) :
    x * D ^ ((a : ℝ) + b - 1 + ε) ≤ 2 * y := by
  have hf : D ^ ((a : ℝ) + b - 1 + ε) * fee (L / D) a b ε = fee L a b ε := by
    have hab : 1 ≤ a + b := ha.trans (Nat.le_add_right a b)
    have hcast : (a : ℝ) + b - 1 = ((a + b - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
    rw [Real.rpow_add hD, hcast, Real.rpow_natCast]
    change fee D a b ε * fee (L / D) a b ε = fee L a b ε
    rw [← fee_mul (div_pos hL hD) hD, mul_div_cancel₀ _ hD.ne']
  have hp := fee_pos (div_pos hL hD) a b ε
  rw [← mul_div_assoc, div_le_div_iff₀ hp (fee_pos hL a b ε), ← hf, ← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ hp).mp h

lemma peaks (he : 0 < ε) (hr : Restore Q d a b ε)
    (fail : ¬∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (A B : Family I), Reg Q d a L A → Reg Q d b L B →
      count (main Q d a b L A B) ≤ C * fee L a b ε) :
    ∃ (U : Ultrafilter ℕ) (L : ℕ → ℝ) (A B : ℕ → Family I),
      (∀ n, Reg Q d a (L n) (A n)) ∧ (∀ n, Reg Q d b (L n) (B n)) ∧
      (Extremal Prod.fst Prod.snd U (fun n => main Q d a b (L n) (A n) (B n)) L a b ε) ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ n in (U : Filter ℕ),
        20 * (L n)^(a+b-1) < c * count (main Q d a b (L n) (A n) (B n)) := by
  push Not at fail
  choose L A B hA hB hbig hmax using fun n : ℕ =>
    choose_peak he ((n : ℝ) + 1) (by positivity) (fail _ (by positivity))
  let U := hyperfilter ℕ
  let s := fun n => main Q d a b (L n) (A n) (B n)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) (U : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  have hratio : Tendsto (fun n => count (s n) / fee (L n) a b ε) (U : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun n : ℕ => ((lt_add_one (n : ℝ)).trans (hbig n)).le) hn
  have hlim : Tendsto L (U : Filter ℕ) atTop := by
    refine tendsto_atTop.2 fun R => ?_
    filter_upwards [hratio.eventually_gt_atTop (R ^ a * R ^ b)] with n hg
    exact le_of_not_gt fun hl => hg.not_ge (peak_ratio_le he (hA n) (hB n) hl.le)
  refine ⟨U, L, A, B, hA, hB, ⟨he, hlim, ?_, ?_⟩, ?_⟩
  · filter_upwards [hratio.eventually_gt_atTop 0] with n hg
    have hpos := (div_pos_iff_of_pos_right (fee_pos (hA n).Lpos a b ε)).mp hg
    have hl : (s n).image Prod.fst ⊆ A n :=
      image_subset_iff.mpr fun _ h => (mem_clean.mp (mem_main.mp h).1).1
    have hr' : (s n).image Prod.snd ⊆ B n :=
      image_subset_iff.mpr fun _ h => (mem_clean.mp (mem_main.mp h).1).2.1
    exact ⟨cnt_pos.mp hpos, (cnt_mono hl).trans (hA n).size, (cnt_mono hr').trans (hB n).size⟩
  · intro D hD
    obtain ⟨C, _, hC⟩ := hr D hD
    have hD0 := zero_lt_one.trans hD
    let w := D ^ ((a : ℝ) + b - 1 + ε)
    have hw : 0 < w := Real.rpow_pos_of_pos hD0 _
    filter_upwards [hlim.eventually_ge_atTop D, hratio.eventually_gt_atTop (C * w)] with n hL hg
    intro t ht hf hs
    obtain ⟨X, Y, hX, hY, hrest⟩ := hC _ hL _ _ (hA n) (hB n) t ht hf hs
    have hM : L n / D ≤ L n := div_le_self (hA n).Lpos.le hD.le
    have hb := scale_peak (hA n).pos (hA n).Lpos hD0 (hmax n _ X Y hM hX hY)
    have herr := (lt_div_iff₀ (fee_pos (hA n).Lpos a b ε)).mp hg
    calc
      count t * w ≤ _ := mul_le_mul_of_nonneg_right hrest hw.le
      _ ≤ 2 * count (s n) + count (s n) := by
        rw [add_mul, mul_right_comm C]
        exact add_le_add hb herr.le
      _ ≤ 4 * count (s n) := by linarith only [cnt0 (s n)]
  · intro c hc
    filter_upwards [hratio.eventually_gt_atTop (20 / c)] with n hg
    rw [div_lt_div_iff₀ hc (fee_pos (hA n).Lpos a b ε), mul_comm _ c] at hg
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (fee_le (hA n).one he a b)
      (by norm_num : (0 : ℝ) ≤ 20)) hg
end Erdos1083.Inc
