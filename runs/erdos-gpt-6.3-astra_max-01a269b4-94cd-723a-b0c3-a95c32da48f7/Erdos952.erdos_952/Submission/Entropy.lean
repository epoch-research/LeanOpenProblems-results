import Submission.Finite

/-! Finite entropy difference estimate. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {α β γ δ ι : Type*}

def hell [Fintype β] (f g : β → ℝ) := ∑ a, (Real.sqrt (f a) - Real.sqrt (g a))^2

theorem hell_symm [Fintype β] (f g : β → ℝ) : hell f g = hell g f := by
  unfold hell
  exact sum_congr rfl fun a _ ↦ by ring

theorem hell_tri [Fintype β] (f g h : β → ℝ) : hell f h ≤ 2*(hell f g + hell g h) := by
  unfold hell
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  linear_combination sq_nonneg (Real.sqrt (f a) - 2 * Real.sqrt (g a) + Real.sqrt (h a))

theorem hell_comp [Fintype β] (f g : β → ℝ) (e : β ≃ β) : hell (f ∘ e) (g ∘ e) = hell f g :=
  e.sum_comp (fun a ↦ (Real.sqrt (f a) - Real.sqrt (g a))^2)

variable [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ι]
/-- Conditional entropy of D given X. -/
def info (S : Finset α) (X : α → β) (D : α → γ) :=
    𝔼 t ∈ S, Real.log (((cell S X t).card:ℝ) / (cell S (fun a ↦ (X a, D a)) t).card)

private theorem info_eq_avg (S : Finset α) (X : α → β) (D : α → γ) :
    info S X D = 𝔼 t ∈ S, -Real.log (law (cell S X t) D (D t)) := by
  unfold info
  refine expect_congr rfl fun t _ ↦ ?_
  rw [← Real.log_inv, law, inv_div]
  simp [cell, filter_filter]

theorem info_nn (S : Finset α) (X : α → β) (D : α → γ) : 0 ≤ info S X D := by
  rw [info_eq_avg]
  exact expect_nonneg fun _ _ ↦ neg_nonneg.mpr (Real.log_nonpos (law_nn ..) (law_le ..))

theorem info_congr (S : Finset α) (X : α → β) (X' : α → ι) (D : α → γ)
    (h : ∀ t ∈ S, ∀ u ∈ S, X t = X u ↔ X' t = X' u) : info S X D = info S X' D := by
  rw [info_eq_avg, info_eq_avg]
  refine expect_congr rfl fun t ht ↦ ?_
  have he : cell S X t = cell S X' t := filter_congr fun u hu ↦ h u hu t ht
  rw [he]

private theorem info_log_card (S : Finset α) (X : α → β) (D : α → γ) :
    info S X D = (𝔼 t ∈ S, Real.log (cell S X t).card) -
      (𝔼 t ∈ S, Real.log (cell S (fun a ↦ (X a,D a)) t).card) := by
  unfold info
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun t ht ↦ Real.log_div
    (Nat.cast_pos.mpr (card_pos.mpr (cell_ne ht X))).ne'
    (Nat.cast_pos.mpr (card_pos.mpr (cell_ne ht (fun a ↦ (X a,D a))))).ne'

/-- Swapping the roles of the two observations leaves the entropy drop unchanged. -/
private theorem info_swap (S : Finset α) (X : α → β) (D : α → γ) (Y : α → δ) :
    info S X D - info S (fun t ↦ (X t,Y t)) D =
    info S X Y - info S (fun t ↦ (X t,D t)) Y := by
  have hc (t : α) : cell S (fun a ↦ ((X a,Y a),D a)) t =
      cell S (fun a ↦ ((X a,D a),Y a)) t := by
    ext u
    simp [cell, and_assoc, and_comm, and_left_comm]
  simp_rw [info_log_card, hc]
  ring

/-- Sum over any finite set containing the observations, without assuming a finite codomain. -/
private theorem law_sum_on {S : Finset α} {Y : α → β} {U : Finset β}
    (hU : ∀ t ∈ S, Y t ∈ U) (f : β → ℝ) :
    ∑ y ∈ U, law S Y y * f y = 𝔼 t ∈ S, f (Y t) := by
  simp_rw [law_avg, expect_mul]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun t ht ↦ by simp [hU t ht]

private theorem law_total_on {S : Finset α} {Y : α → β} {U : Finset β}
    (hs : S.Nonempty) (hU : ∀ t ∈ S, Y t ∈ U) : ∑ y ∈ U, law S Y y = 1 := by
  simpa [expect_const hs] using law_sum_on hU (fun _ ↦ 1)

private theorem sqrt_sub_sq_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p * (Real.log p - Real.log q) + q - p := by
  have hp' := Real.sqrt_pos_of_pos hp
  have hq' := Real.sqrt_pos_of_pos hq
  have hm : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    rw [← mul_div_assoc, div_eq_iff hp'.ne', mul_right_comm, Real.mul_self_sqrt hp.le]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hp.le
  rw [Real.log_div hq'.ne' hp'.ne', Real.log_sqrt hq.le, Real.log_sqrt hp.le,
    mul_sub p (Real.sqrt q / Real.sqrt p), hm] at h
  linear_combination 2 * h + Real.sq_sqrt hp.le + Real.sq_sqrt hq.le

/-- The Hellinger estimate for a subprobability `q` positive on the observed support. -/
private theorem sum_hell_le_log {S : Finset α} (hs : S.Nonempty) (Y : α → β) (U : Finset β)
    (hU : ∀ t ∈ S, Y t ∈ U) (q : β → ℝ) (hnn : ∀ y ∈ U, 0 ≤ q y)
    (hq : ∀ t ∈ S, 0 < q (Y t)) (hmass : ∑ y ∈ U, q y ≤ 1) :
    ∑ y ∈ U, (Real.sqrt (law S Y y) - Real.sqrt (q y))^2 ≤
    𝔼 t ∈ S, (Real.log (law S Y (Y t)) - Real.log (q (Y t))) := by
  calc
    _ ≤ ∑ y ∈ U, (law S Y y * (Real.log (law S Y y) - Real.log (q y)) + q y - law S Y y) := by
      refine sum_le_sum fun y hy ↦ ?_
      rcases (S.filter fun t ↦ Y t = y).eq_empty_or_nonempty with he | ⟨t, ht⟩
      · -- On an unobserved atom only the mass correction `q y` remains.
        have hp : law S Y y = 0 := by simp [law, he]
        simp [hp, Real.sq_sqrt (hnn y hy)]
      obtain ⟨htS, rfl⟩ := mem_filter.mp ht
      exact sqrt_sub_sq_le (law_pos htS Y) (hq t htS)
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib,
        law_sum_on hU (fun y ↦ Real.log (law S Y y) - Real.log (q y)), law_total_on hs hU]
      linarith only [hmass]

/-- Apply the estimate cell by cell to a reference law depending only on `X`. -/
private theorem info_gap (S : Finset α) (X : α → β) (D : α → γ) (U : Finset γ)
    (hU : ∀ t ∈ S, D t ∈ U) (q : α → γ → ℝ) (hnn : ∀ t ∈ S, ∀ d ∈ U, 0 ≤ q t d)
    (hq : ∀ t ∈ S, 0 < q t (D t)) (hmass : ∀ t ∈ S, ∑ d ∈ U, q t d ≤ 1)
    (hc : ∀ t ∈ S, ∀ u ∈ cell S X t, q u = q t) :
    (𝔼 t ∈ S, ∑ d ∈ U, (Real.sqrt (law (cell S X t) D d) - Real.sqrt (q t d))^2) ≤
    (𝔼 t ∈ S, -Real.log (q t (D t))) - info S X D := by
  rw [info_eq_avg, ← expect_sub_distrib]
  simp_rw [neg_sub_neg]
  let f (t u : α) := Real.log (law (cell S X t) D (D u)) - Real.log (q t (D u))
  have hf : ∀ t ∈ S, ∀ u ∈ cell S X t, f u u = f t u := by
    intro t ht u hu
    simp only [f, cell_same hu, hc t ht u hu]
  calc
    _ ≤ 𝔼 t ∈ S, 𝔼 u ∈ cell S X t, f t u := by
      refine expect_le_expect fun t ht ↦ ?_
      refine sum_hell_le_log (cell_ne ht X) D U (fun u hu ↦ hU u (cell_sub S X t hu))
        (q t) (hnn t ht) ?_ (hmass t ht)
      intro u hu
      rw [← hc t ht u hu]
      exact hq u (cell_sub S X t hu)
    _ = _ := avg_cell' S X f hf

private theorem info_hell_on (S : Finset α) (X : α → β) (D : α → γ) (Y : α → δ)
    (U : Finset δ) (hU : ∀ t ∈ S, Y t ∈ U) :
    (𝔼 t ∈ S, ∑ y ∈ U, (Real.sqrt (law (cell S (fun a ↦ (X a,D a)) t) Y y) -
      Real.sqrt (law (cell S X t) Y y))^2) ≤
    info S X D - info S (fun t ↦ (X t,Y t)) D := by
  rw [info_swap, info_eq_avg S X Y]
  refine info_gap S (fun a ↦ (X a,D a)) Y U hU (fun t ↦ law (cell S X t) Y)
    (fun _ _ _ _ ↦ law_nn ..) (fun t ht ↦ law_pos (cell_mem ht X) Y) ?_ ?_
  · intro t ht
    exact (law_total_on (cell_ne ht X) (Y := Y) (U := U) fun u hu ↦ hU u (cell_sub S X t hu)).le
  · intro t _ u hu
    have hu' : u ∈ cell S X t :=
      mem_filter.mpr ⟨(mem_filter.mp hu).1, (Prod.mk.inj (mem_filter.mp hu).2).1⟩
    rw [cell_same hu']

theorem info_step (S : Finset α) (X : α → β) (D : α → γ) (Y : α → δ) :
    info S (fun t ↦ (X t,Y t)) D ≤ info S X D := by
  apply sub_nonneg.mp
  refine le_trans ?_ (info_hell_on S X D Y (S.image Y) fun _ ht ↦ mem_image_of_mem Y ht)
  exact expect_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem info_hell [Fintype δ] (S : Finset α) (X : α → β) (D : α → γ) (Y : α → δ) :
    (𝔼 t ∈ S, hell (law (cell S (fun a ↦ (X a,D a)) t) Y) (law (cell S X t) Y)) ≤
    info S X D - info S (fun t ↦ (X t,Y t)) D :=
  info_hell_on S X D Y univ (fun _ _ ↦ mem_univ _)

/-- Cross-entropy upper bound, for any candidate distribution on D. -/
theorem info_le (S : Finset α) (X : α → β) (D : α → γ) (q : γ → ℝ)
    (hq : ∀ t ∈ S, 0 < q (D t)) (h : ∑ d ∈ S.image D, q d ≤ 1) :
    info S X D ≤ 𝔼 t ∈ S, -Real.log (q (D t)) := by
  have hnn : ∀ d ∈ S.image D, 0 ≤ q d := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact (hq t ht).le
  apply sub_nonneg.mp
  refine le_trans ?_ (info_gap S X D (S.image D) (fun _ ht ↦ mem_image_of_mem D ht)
    (fun _ ↦ q) (fun _ _ ↦ hnn) hq (fun _ _ ↦ h) (fun _ _ _ _ ↦ rfl))
  exact expect_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem info_card {S : Finset α} (hs : S.Nonempty) (X : α → β) (D : α → γ) :
    info S X D ≤ Real.log ((S.image D).card:ℝ) := by
  have hc : 0 < ((S.image D).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hs.image D))
  refine (info_le S X D (fun _ ↦ ((S.image D).card:ℝ)⁻¹) (fun _ _ ↦ inv_pos.mpr hc) ?_).trans ?_
  · simp [nsmul_eq_mul, hc.ne']
  · simp [Real.log_inv, expect_const hs]

end Moat
