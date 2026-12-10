import Submission.HNSix.RawMesh

/-! Packing disks of radius `1 / 2` in the square, counted separately for each hue. -/

namespace HNSix.Degree

open Set Metric MeasureTheory

private lemma packing_core_volume {t : ℝ} (ht : t ≤ 2000 - t) :
    volume (Core t) = ENNReal.ofReal ((2000 - t - t) ^ 2) := by
  let J := Icc t (2000 - t)
  calc
    volume (Core t) = volume (J ×ˢ J) :=
      Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    _ = _ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp only [J, Real.volume_Icc, pow_two, ENNReal.ofReal_mul (sub_nonneg.mpr ht)]

private lemma packing_disk_subset {x : ℂ} (hx : x ∈ Core 0) :
    ball x (1 / 2) ⊆ Core (-(1 / 2)) := by
  intro y hy
  have hn : ‖y - x‖ < 1 / 2 := by simpa only [mem_ball, dist_eq_norm] using hy
  have hr := abs_lt.mp ((Complex.abs_re_le_norm (y - x)).trans_lt hn)
  have hi := abs_lt.mp ((Complex.abs_im_le_norm (y - x)).trans_lt hn)
  simp only [Complex.sub_re] at hr
  simp only [Complex.sub_im] at hi
  simp only [Core, Complex.mem_reProdIm, mem_Icc, sub_zero] at hx ⊢
  exact ⟨⟨by linarith [hx.1.1, hr.1], by linarith [hx.1.2, hr.2]⟩,
         ⟨by linarith [hx.2.1, hi.1], by linarith [hx.2.2, hi.2]⟩⟩

private lemma packing_disk_area (x : ℂ) :
    ENNReal.ofReal (31 / 40) ≤ volume (ball x (1 / 2)) := by
  calc
    _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ 2) * Real.pi) :=
      ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_d2])
    _ = _ := by
      rw [Complex.volume_ball, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      simp [← NNReal.coe_real_pi]

/-- Disjoint disks of radius `1 / 2` around one hue fit in the square of side `2001`. -/
private lemma packing_one_hue {t : Finset ℂ} (ht : ∀ x ∈ t, x ∈ Core 0)
    (hd : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 1 ≤ dist x y) :
    (t.card : ℝ) * (31 / 40) ≤ 2001 ^ 2 := by
  have hdis : (t : Set ℂ).PairwiseDisjoint (fun x => ball x (1 / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hd x hx y hy hxy]
  have hsub : (⋃ x ∈ t, ball x (1 / 2)) ⊆ Core (-(1 / 2)) :=
    iUnion₂_subset fun x hx => packing_disk_subset (ht x hx)
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
  calc
    ENNReal.ofReal ((t.card : ℝ) * (31 / 40)) = ∑ _x ∈ t, ENNReal.ofReal (31 / 40) := by
      simp [ENNReal.ofReal_mul (show 0 ≤ (t.card : ℝ) by positivity), nsmul_eq_mul]
    _ ≤ ∑ x ∈ t, volume (ball x (1 / 2)) := Finset.sum_le_sum fun x _ => packing_disk_area x
    _ = volume (⋃ x ∈ t, ball x (1 / 2)) :=
      (measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)).symm
    _ ≤ volume (Core (-(1 / 2))) := measure_mono hsub
    _ = ENNReal.ofReal ((2001 : ℝ) ^ 2) := by rw [packing_core_volume (by norm_num)]; norm_num

/-- Five separated hue classes cannot supply enough area to cover the inner square. -/
theorem packing_impossible {s : Finset ℂ} {q : ℂ → Finset H} {A : ℂ → Set ℂ}
    (hs : ∀ x ∈ s, x ∈ Core 0)
    (hsep : ∀ i, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → i ∈ q x → i ∈ q y → 1 ≤ dist x y)
    (hA : Core 8 ⊆ ⋃ x ∈ s, A x)
    (harea : ∀ x ∈ s, volume (A x) ≤ ENNReal.ofReal (0.15 * (q x).card)) : False := by
  classical
  let centers (i : H) := s.filter fun x => i ∈ q x
  have bound (i : H) : ((centers i).card : ℝ) * (31 / 40) ≤ 2001 ^ 2 := by
    apply packing_one_hue
    · exact fun x hx => hs x (Finset.mem_filter.mp hx).1
    · intro x hx y hy hxy
      obtain ⟨hxs, hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys, hyi⟩ := Finset.mem_filter.mp hy
      exact hsep i x hxs y hys hxy hxi hyi
  have hcount : (∑ x ∈ s, (q x).card) = ∑ i : H, (centers i).card := by
    simpa [centers, Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := Finset.univ)
        (fun x (i : H) => i ∈ q x))
  have hcountR : (∑ x ∈ s, ((q x).card : ℝ)) = ∑ i : H, ((centers i).card : ℝ) := by
    exact_mod_cast hcount
  have htotal : (∑ x ∈ s, ((q x).card : ℝ)) * (31 / 40) ≤ 5 * 2001 ^ 2 := by
    rw [hcountR, Finset.sum_mul]
    simpa [H, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset H)) fun i _ => bound i)
  have hcover : (1984 : ℝ) ^ 2 ≤ 0.15 * ∑ x ∈ s, ((q x).card : ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.15)
      (Finset.sum_nonneg fun x _ => Nat.cast_nonneg (q x).card))).mp
    calc
      ENNReal.ofReal ((1984 : ℝ) ^ 2) = volume (Core 8) := by
        rw [packing_core_volume (by norm_num)]; norm_num
      _ ≤ volume (⋃ x ∈ s, A x) := measure_mono hA
      _ ≤ ∑ x ∈ s, volume (A x) := measure_biUnion_finset_le s A
      _ ≤ ∑ x ∈ s, ENNReal.ofReal (0.15 * (q x).card) := Finset.sum_le_sum harea
      _ = _ := by
        rw [Finset.mul_sum]
        exact (ENNReal.ofReal_sum_of_nonneg fun x _ =>
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.15) (Nat.cast_nonneg (q x).card)).symm
  linarith only [htotal, hcover]

end HNSix.Degree
