import Submission.EndgameConsequences
import Submission.GraphTable
import Submission.TableRows
import Submission.RowDecode
import Submission.LatinMetric
import Submission.Rounding

/-! Independent integration check, starting from a sequence of actual graphs, not from
an assumed chart, decoder, order-rounding or family rigidity theorem. -/

open Filter SimpleGraph E713 E713.Scale E713.Endgame
open scoped Topology

namespace E713.FamilyOrder

open scoped Classical in
/-- An arbitrary positive tolerance works eventually on the full, possibly nonmonotone
sequence. Powers are compared in both directions without dividing by the host order. -/
theorem eventual_chart_order (n : ℕ → ℕ) (F : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hs : ∀ i, SqFree (F i)) (hf : ∀ i, B.Free (F i))
    (hd : LowerDense n (fun i ↦ (F i).edgeFinset.card)) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    ∀ᶠ i in atTop, ∃ a : ℕ, (1-τ)*Real.sqrt (n i) ≤ (2 : ℝ)^a ∧
      (1-τ)*(2 : ℝ)^a ≤ Real.sqrt (n i) := by
  let l := τ/100
  have hl : 0 < l := by dsimp [l]; positivity
  have hl' : l ≤ 1/100 := by dsimp [l]; linarith
  have hbudget : 4*l ≤ τ := by dsimp [l]; linarith
  let ρ := l^2
  have hρ : 0 < ρ := sq_pos_of_pos hl
  have hρl : ρ ≤ l := sq_le hl.le (by linarith)
  let e := ρ^4/10000
  have he : 0 < e := by dsimp only [e]; positivity
  have heρ : e ≤ ρ := by
    have h := pow_le_of_le_one hρ.le (show ρ ≤ 1 by linarith) (by decide : 4 ≠ 0)
    dsimp only [e]; linarith
  have he1 : e < 1/10 := by linarith
  have hη : e^2 ≤ e := sq_le he.le (by linarith)
  obtain ⟨δ, hδ, N, hN⟩ := graph_table (sq_pos_of_pos he) (hη.trans he1.le)
  filter_upwards [hn.eventually_ge_atTop N, hn.eventually_gt_atTop 0, hd δ hδ] with i hi hnpos hnear
  obtain ⟨M, T, hMlo, hMhi, hfill⟩ := hN (F i) hi (hs i) (hf i)
    (by simpa only [CapClip.rate, mul_assoc] using hnear)
  have hrad : 0 < Real.sqrt (n i) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)
  have hM : 0 < (M : ℝ) := hrad.trans_le hMlo
  obtain ⟨Q⟩ := T.denseRows (Nat.cast_pos.mp hM) he he1 hfill
  have hcard : 0 < Q.A.card := Nat.cast_pos.mp ((mul_pos (by linarith) hM).trans_le Q.card_ge)
  obtain ⟨a, ha, ha'⟩ := rounding_pow (rawHammingBiDist M) Q.A (eps := ρ*M) (lam := l)
    (mul_nonneg hρ.le hM.le) hcard hl hl' (fun u hu v hv huv ↦ by
      rw [rawHammingBiDist_d, ← mul_assoc]
      exact (mul_lt_mul_of_pos_right (by linarith : 45*ρ < 1-2*e) hM).trans_le (Q.err_separation hu hv huv))
    (fun u hu ↦ by
      rw [rawHammingBiDist_d, ← mul_assoc]
      exact (Q.inv_bound u hu).trans (mul_le_mul_of_nonneg_right (by linarith) hM.le)) (by
      simpa only [rawHammingBiDist_d, not_exists, not_and, not_le] using
        Q.bad_pairs_le (Nat.cast_pos.mp hM) hρ (by linarith) he.le (le_refl e))
  refine ⟨a, ?_, ?_⟩
  · calc
      _ ≤ ((1-l)*(1-e))*Real.sqrt (n i) := mul_le_mul_of_nonneg_right
        (by nlinarith only [hbudget, heρ, hρl, mul_nonneg hl.le he.le, hl.le]) hrad.le
      _ = (1-l)*((1-e)*Real.sqrt (n i)) := mul_assoc ..
      _ ≤ (1-l)*(Q.A.card : ℝ) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hMlo (by linarith)).trans Q.card_ge) (by linarith)
      _ ≤ _ := ha
  · apply le_of_mul_le_mul_left (a := 1+e^2) _ (by positivity)
    calc
      _ = ((1+e^2)*(1-τ))*(2 : ℝ)^a := by ring
      _ ≤ (1-2*l)*(2 : ℝ)^a := mul_le_mul_of_nonneg_right
        (by nlinarith only [hbudget, hη, heρ, hρl, hl.le, mul_nonneg (sq_nonneg e) hτ.le]) (by positivity)
      _ ≤ (Q.A.card : ℝ) := ha'
      _ ≤ (M : ℝ) := by exact_mod_cast Q.card_le
      _ ≤ _ := hMhi

/-- Choose one error schedule and one exponent for each index (including the finite prefix). -/
theorem dyadic_family : FamilyScale := by
  intro n F hn hs hf hd
  let P (i : ℕ) (t : ℝ) := ∃ a : ℕ, (1-t)*Real.sqrt (n i) ≤ (2 : ℝ)^a ∧
    (1-t)*(2 : ℝ)^a ≤ Real.sqrt (n i)
  have init (i : ℕ) : P i 1 := ⟨0, by simp, by simp⟩
  obtain ⟨t, ht, hw⟩ := diagonal_error (P := P) init (fun _ h h' ↦ eventual_chart_order n F hn hs hf hd h h')
  choose a ha hb using fun i ↦ (hw i).2
  exact ⟨a, ratio_one_of_mutual_lower (Eventually.of_forall fun i ↦ by positivity) ht
    (Eventually.of_forall hb) (Eventually.of_forall ha)⟩

end E713.FamilyOrder
