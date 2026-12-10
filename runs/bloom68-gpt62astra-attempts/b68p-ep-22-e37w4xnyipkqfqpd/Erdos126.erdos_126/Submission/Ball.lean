import Submission.Defs

/-! A cardinality bound from an average height bound and separation by local weights. -/

namespace Erdos126Aux

/-- Choose a row of sum at most `K * r`. Each point outside its open ball
contributes at least `r` to that sum. -/
private theorem exists_center (A : Finset ℕ) (h : ℕ → ℕ → ℝ) (hA : A.Nonempty)
    (r K : ℝ) (hr : 0 < r) (hnonneg : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ h a b)
    (havg : (∑ a ∈ A, ∑ b ∈ A, h a b) ≤ (A.card : ℝ) * (K * r)) :
    ∃ c ∈ A, ((A \ A.filter (fun b ↦ h c b < r)).card : ℝ) ≤ K := by
  classical
  obtain ⟨c, hc, hrow⟩ : ∃ c ∈ A, (∑ b ∈ A, h c b) ≤ K * r := by
    apply Finset.exists_le_of_sum_le hA (g := fun _ ↦ K * r)
    simpa only [Finset.sum_const, nsmul_eq_mul] using havg
  let B := A.filter (fun b ↦ h c b < r)
  refine ⟨c, hc, le_of_mul_le_mul_right ?_ hr⟩
  calc
    ((A \ B).card : ℝ) * r = ∑ _b ∈ A \ B, r := by simp [nsmul_eq_mul]
    _ ≤ ∑ b ∈ A \ B, h c b := by
      refine Finset.sum_le_sum fun b hb ↦ le_of_not_gt ?_
      obtain ⟨hbA, hbB⟩ := Finset.mem_sdiff.mp hb
      exact fun hlt ↦ hbB (Finset.mem_filter.mpr ⟨hbA, hlt⟩)
    _ ≤ ∑ b ∈ A, h c b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun b hb _ ↦ hnonneg c hc b hb
    _ ≤ K * r := hrow

/-- A low average height bounds the complement of a small ball, while separation
of the local weights bounds the ball itself by the number of labels. -/
theorem card_bound_of_height (A S : Finset ℕ) (h : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℕ → ℝ)
    (H : ℝ) (hH : 0 < H) (hs : 0 < S.card) (hdia : ∃ u ∈ A, ∃ v ∈ A, h u v = H)
    (hcomm : ∀ a b, h a b = h b a) (hzero : ∀ a, h a a = 0)
    (hnonneg : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ h a b)
    (htri : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, h a c ≤ h a b + h b c)
    (havg : (∑ a ∈ A, ∑ b ∈ A, h a b) ≤ 4 * (A.card : ℝ) * (S.card : ℝ)^2 * H)
    (hwt : ∀ z ∈ A, ∀ b ∈ A, z ≠ b → h z b ≤ ∑ p ∈ S, w p z b)
    (hsep : ∀ p ∈ S, ∀ z ∈ A, ∀ b ∈ A, ∀ d ∈ A, b ≠ d → min (w p z b) (w p z d) ≤ h b d) :
    A.card ≤ S.card + 32 * S.card^3 := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := hdia
  let s : ℝ := S.card
  have hs1 : 1 ≤ s := Nat.one_le_cast.mpr hs
  have hspos : 0 < s := zero_lt_one.trans_le hs1
  let r := H / (8 * s)
  have hr : 0 < r := div_pos hH (by positivity)
  have hscale : r * (8 * s) = H := div_mul_cancel₀ H (by positivity)
  have hbudget : 4 * (A.card : ℝ) * s^2 * H = A.card * ((32 * s^3) * r) := by
    rw [← hscale]
    ring
  obtain ⟨c, hc, hout⟩ := exists_center A h ⟨u, hu⟩ r (32 * s^3) hr hnonneg
    (havg.trans_eq hbudget)
  let B := A.filter (fun b ↦ h c b < r)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hsmall {b : ℕ} (hb : b ∈ B) : h c b < r := (Finset.mem_filter.mp hb).2
  have hcomp : (A \ B).card ≤ 32 * S.card^3 := by
    change ((A \ B).card : ℝ) ≤ 32 * (S.card : ℝ)^3 at hout
    exact_mod_cast hout
  -- At least one diameter endpoint is far from the center.
  obtain ⟨z, hz, hcz⟩ : ∃ z ∈ A, H / 2 ≤ h c z := by
    by_cases hcu : H / 2 ≤ h c u
    · exact ⟨u, hu, hcu⟩
    refine ⟨v, hv, ?_⟩
    have ht := htri u hu c hc v hv
    rw [huv, hcomm u c] at ht
    linarith only [ht, not_le.mp hcu]
  have hr_le : r ≤ H / 8 := by
    linarith only [mul_le_mul_of_nonneg_right hs1 hr.le, hscale]
  -- From that endpoint each ball point has some local weight above `2 * r`.
  have hlarge : ∀ b ∈ B, ∃ p ∈ S, 2 * r < w p z b := by
    intro b hb
    have ht := htri c hc b (hBA hb) z hz
    rw [hcomm b z] at ht
    have hfar : H / 4 < h z b := by linarith only [hcz, hsmall hb, hr_le, ht, hH]
    have hne : z ≠ b := by
      rintro rfl
      rw [hzero] at hfar
      linarith only [hfar, hH]
    apply Finset.exists_lt_of_sum_lt (f := fun _ ↦ 2 * r)
    calc
      (∑ _p ∈ S, 2 * r) = s * (2 * r) := by simp [s, nsmul_eq_mul]
      _ = H / 4 := by linarith only [hscale]
      _ < h z b := hfar
      _ ≤ ∑ p ∈ S, w p z b := hwt z hz b (hBA hb) hne
  choose! label hlabel hweight using hlarge
  have hcard : B.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn label (fun b hb ↦ hlabel b hb) ?_
    intro b hb d hd heq
    by_contra hbd
    have hpair : h b d < 2 * r := by
      have ht := htri b (hBA hb) c hc d (hBA hd)
      rw [hcomm b c] at ht
      linarith only [ht, hsmall hb, hsmall hd]
    have hwb := hweight b hb
    rw [heq] at hwb
    exact hpair.not_ge <| (lt_min hwb (hweight d hd)).le.trans
      (hsep (label d) (hlabel d hd) z hz b (hBA hb) d (hBA hd) hbd)
  calc
    A.card = (A \ B).card + B.card := (Finset.card_sdiff_add_card_eq_card hBA).symm
    _ ≤ 32 * S.card^3 + S.card := Nat.add_le_add hcomp hcard
    _ = _ := Nat.add_comm _ _

end Erdos126Aux
