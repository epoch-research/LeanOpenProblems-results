import Submission.KeyEntropy13
import Submission.RollQuant20
import Submission.RollCore

/-! # Actual endpoint estimates for the rolling-epoch graph -/

namespace Erdos66.Roll
open Finset Filter
open scoped Topology
open Schedule20
variable (M : Model)

/-- Exactly the forward vertex support used by `Star22.newKeys`. The inexpensive direction
fixes the key of the earlier epoch, so its top quotient costs at most three options. -/
lemma Model.newKeys_card (hl : Monotone M.left) {r s n : ℕ} (hrs : r ≤ s)
    (E : Finset (ℕ × ℕ)) (i : Key) (hE : E ⊆ antidiagonal n) :
    (((E.filter (fun e ↦ M.key r e.1 = i)).image (fun e ↦ M.key s e.2)).card : ℝ) ≤
      (3 * (M.tagCap s : ℝ)) * ((M.L s : ℝ) / (M.L r : ℝ)) := by
  classical
  let S := (E.filter (fun e ↦ M.key r e.1 = i)).image (fun e ↦ M.key s e.2)
  have hs : ∀ j ∈ S, M.edges r s E i j ≠ 0 := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    obtain ⟨he,hi⟩ := mem_filter.mp he
    exact card_ne_zero.mpr ⟨e, mem_filter.mpr ⟨he,hi,rfl⟩⟩
  have h := M.card_right_neighbors_le E i S (dvd_refl _) (M.L_dvd_L hl hrs)
    (fun e he ↦ mem_antidiagonal.mp (hE he))
  rw [Finset.filter_eq_self.mpr hs] at h
  have hu : (M.U r / M.U s) ≤ 1 := calc
    _ ≤ _ := Nat.div_le_div_right (c:=M.U s) (M.U_mono hrs)
    _ = 1 := Nat.div_self (M.U_pos s)
  have hh : (S.card : ℝ) ≤ (M.L s/M.L r : ℕ) * (3 : ℝ) * M.tagCap s := by
    exact_mod_cast h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : M.U r / M.U s + 2 ≤ 3)))
  apply hh.trans
  rw [Nat.cast_div (M.L_dvd_L hl hrs) (by exact_mod_cast M.L_ne_zero r)]
  apply le_of_eq; ring

private lemma tag_budget {M : Model} (H : Rates M)
    (hb : ∀ᶠ t : ℕ in atTop, Real.log (M.tagCap t) ≤ ell M t /(200*((width M t : ℝ)+2)^10)) :
    ∀ᶠ t in atTop, Real.log (M.tagCap t) ≤ Real.log (M.L t) / 2 := by
  filter_upwards [hb, eta_bounds H, tendsto_atTop.mp H.width_inf 1] with t ht heta hwidth
  have hd : 1 ≤ (width M t:ℝ) := by exact_mod_cast hwidth
  have hd' : 0 < (width M t:ℝ) := by linarith
  have hdecay : ((width M t:ℝ))⁻¹ ≤ (width M t:ℝ) ^ (-(1/8:ℝ)) := by
    rw [← Real.rpow_neg_one]; apply Real.rpow_le_rpow_of_exponent_le hd; norm_num
  have hsize : (width M t:ℝ) ≤ ((width M t:ℝ) + 2) ^ 10 := by
    calc _ ≤ _ := le_add_of_nonneg_right (by norm_num : 0 ≤ (2:ℝ))
         _ ≤ _ := le_self_pow₀ (by linarith) (by norm_num)
  have hnum : 4 * ((width M t:ℝ)) ≤ 200 * ((width M t:ℝ) + 2) ^ 10 := by nlinarith
  have hbase : ell M t / (200 * ((width M t:ℝ)+2)^10) ≤ ((width M t:ℝ))⁻¹ /4 * ell M t := by
    rw [inv_eq_one_div]
    field_simp [hd'.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hnum (ell_pos H t).le]
  calc Real.log (M.tagCap t) ≤ _ := ht
       _ ≤ _ := hbase
       _ ≤ eta M t / 2 * ell M t :=
         mul_le_mul_of_nonneg_right (by linarith [heta.1]) (ell_pos H _).le
       _ = Real.log (M.L t) / 2 := by rw [← eta_mul_ell H]; ring

/-- Uniform over both near epochs, all endpoint filters (including orientation choices) and
all target integers. Its only non-`Rates` hypothesis is the per-wall tag-budget estimate. -/
lemma Model.stage_near_card {M : Model} (H : Rates M)
    (hb : ∀ᶠ t : ℕ in atTop, Real.log (M.tagCap t) ≤ ell M t /(200*((width M t : ℝ)+2)^10)) :
    ∀ᶠ v : ℕ in atTop, ∀ r ≤ v, v ≤ r+1 → ∀ keys : Finset Key,
      (∀ i ∈ keys, ∃ x < M.N (r+1), M.key r x = i) →
      (keys.card : ℝ) ≤ Real.exp (4 * Real.log (M.L v)) := by
  apply M.eventually_near_card M.U_pos (M.L_mono H.mono) _
    (fun r ↦ (M.U_mono (Nat.le_succ _)).trans (M.U_le_N _)) _ (tag_budget H hb)
  · exact Eventually.of_forall fun r ↦ H.seed_big.trans_le (M.U_mono (Nat.zero_le _))
  · filter_upwards [ell_mesh H, (theta_div_eta_zero H).eventually_le_const (by norm_num : (0:ℝ) < 1/8)]
      with r hm hθ
    have he := (div_le_iff₀ (eta_pos H r)).mp hθ
    have he' := mul_le_mul_of_nonneg_right he (ell_pos H r).le
    change ell M (r+1) - ell M r ≤ _
    rw [← eta_mul_ell H]
    nlinarith [hm.2]

/-- Exactly `M.src24` in `RollGraph24` (keeping this lemma independent of probability imports). -/
lemma Model.stage_src_card {M : Model} (H : Rates M)
    (hb : ∀ᶠ t : ℕ in atTop, Real.log (M.tagCap t) ≤ ell M t /(200*((width M t : ℝ)+2)^10)) :
    ∀ᶠ v : ℕ in atTop, ∀ r ≤ v, v ≤ r+1 → ∀ n s keep (E : Finset (ℕ × ℕ)),
      E ⊆ M.pairs n r s keep →
      (((E.image (fun e ↦ M.key r e.1)).card : ℝ) ≤ Real.exp (4 * Real.log (M.L v))) := by
  classical
  filter_upwards [M.stage_near_card H hb] with v hv r hr hvr n s k E hE
  apply hv r hr hvr
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact ⟨e.1, (mem_filter.mp (hE he)).2.2.1, rfl⟩

/-- The uncompressed estimate for rare graph pieces: every vertex actually used by a target
in epoch `v` is represented by at least one integer below `N (v+1)`. -/
lemma Model.stage_src_raw {M : Model} (H : Rates M) :
    ∀ᶠ v : ℕ in atTop, ∀ n < M.N (v+1), ∀ r (E : Finset (ℕ × ℕ)),
      E ⊆ antidiagonal n →
      (((E.image (fun e ↦ M.key r e.1)).card : ℝ) ≤ Real.exp (2 * ell M v)) := by
  classical
  filter_upwards [ell_mesh H, theta_small H] with v hmesh hθ n hn r E hE
  have h := M.card_keys_le_raw (r:=r) (n:=n) (E.image (fun e ↦ M.key r e.1)) (by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    have := mem_antidiagonal.mp (hE he)
    exact ⟨e.1, by omega, rfl⟩)
  have he : ell M (v+1) ≤ 2 * ell M v := hmesh.2.trans
    (mul_le_mul_of_nonneg_right (by linarith [hθ.2]) (ell_pos H _).le)
  calc _ ≤ ((M.N (v+1) : ℕ) : ℝ) := by exact_mod_cast h.trans hn
       _ = Real.exp (ell M (v+1)) := (Real.exp_log (by exact_mod_cast M.N_pos _)).symm
       _ ≤ _ := Real.exp_le_exp.mpr he

/-- Source-list entropy for a good graph, in the exact `8 * log L` convention of the
probability budget. -/
lemma Model.stage_src_good {M : Model} (H : Rates M)
    (hb : ∀ᶠ t : ℕ in atTop, Real.log (M.tagCap t) ≤ ell M t /(200*((width M t : ℝ)+2)^10)) :
    ∀ᶠ v : ℕ in atTop, ∀ r ≤ v, v ≤ r+1 → ∀ n s keep (E : Finset (ℕ × ℕ)),
      E ⊆ M.pairs n r s keep →
      (((E.image (fun e ↦ M.key r e.1)).card : ℝ) ≤ Real.exp (8 * Real.log (M.L v))) := by
  filter_upwards [M.stage_src_card H hb] with v hv r hr hrv n s k E he
  apply (hv r hr hrv n s k E he).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [Real.log_nonneg (show (1:ℝ) ≤ M.L v by exact_mod_cast M.L_pos v)]

end Erdos66.Roll

#print axioms Erdos66.Roll.Model.newKeys_card
#print axioms Erdos66.Roll.Model.stage_src_card

#print axioms Erdos66.Roll.Model.stage_src_raw
#print axioms Erdos66.Roll.Model.stage_src_good
