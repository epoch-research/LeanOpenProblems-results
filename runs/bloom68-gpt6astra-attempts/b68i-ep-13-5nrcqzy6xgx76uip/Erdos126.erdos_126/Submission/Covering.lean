import Submission.Common

namespace Erdos126Proof

/-- A maximal strict separated subset of a finite set gives a cover by closed balls. -/
private theorem exists_separated_cover {ι : Type*} (A : Finset ι)
    (h : ι → ι → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h_self : ∀ x ∈ A, h x x = 0)
    (h_symm : ∀ x ∈ A, ∀ y ∈ A, h x y = h y x) :
    ∃ T : Finset ι, T ⊆ A ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r < h x y) ∧
      (∀ x ∈ A, ∃ t ∈ T, h t x ≤ r) := by
  classical
  let separated : Finset ι → Prop :=
    fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r < h x y
  let candidates := A.powerset.filter separated
  have hcandidates : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates, separated]
  obtain ⟨T, hT, hmax⟩ := candidates.exists_max_image Finset.card hcandidates
  have hTA : T ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hsep : separated T := (Finset.mem_filter.mp hT).2
  refine ⟨T, hTA, hsep, ?_⟩
  intro x hx
  by_contra hnot
  have hfar : ∀ t ∈ T, r < h t x := by
    intro t ht
    exact lt_of_not_ge fun htx => hnot ⟨t, ht, htx⟩
  have hxT : x ∉ T := by
    intro hxT
    have hxx := hfar x hxT
    rw [h_self x hx] at hxx
    linarith
  have hinsert : insert x T ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hTA), ?_⟩
    intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with hyx | hyT
    · subst y
      rcases Finset.mem_insert.mp hz with hzx | hzT
      · exact (hyz hzx.symm).elim
      · rw [h_symm x hx z (hTA hzT)]
        exact hfar z hzT
    · rcases Finset.mem_insert.mp hz with hzx | hzT
      · subst z
        exact hfar y hyT
      · exact hsep y hyT z hzT hyz
  have hcard := hmax (insert x T) hinsert
  rw [Finset.card_insert_of_notMem hxT] at hcard
  omega

/-- Abstract polynomial covering bound.

The kernel `h` is a metric on `A`, and `c` agrees with it up to a factor of two
away from the diagonal.  The hereditary aspect-ratio and far-cluster bounds
imply a bound independent of the diameter of `A`.

No symmetry or triangle inequality for `c` is required. -/
theorem abstract_covering_bound {ι : Type*} (A : Finset ι) (s : ℕ)
    (h c : ι → ι → ℝ) (hs : 1 ≤ s)
    (h_self : ∀ x ∈ A, h x x = 0)
    (h_nonneg : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ h x y)
    (h_symm : ∀ x ∈ A, ∀ y ∈ A, h x y = h y x)
    (h_pos : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0 < h x y)
    (h_triangle : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, h x z ≤ h x y + h y z)
    (c_self : ∀ x ∈ A, c x x = 0)
    (h_compare : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      h x y / 2 ≤ c x y ∧ c x y ≤ 2 * h x y)
    (h_aspect : ∀ B : Finset ι, B ⊆ A → ∀ α β : ℝ, 0 < α → 0 ≤ β →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → α ≤ c x y ∧ c x y ≤ β) →
      (B.card : ℝ) ≤ 1 + (s : ℝ) ^ 2 * β / α)
    (h_cluster : ∀ B : Finset ι, B ⊆ A → ∀ x ∈ A, x ∉ B →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ y ∈ B, ∀ z ∈ B, c y z ≤ δ) →
      (∀ b ∈ B, (s : ℝ) * δ < c x b) → B.card ≤ s) :
    (A.card : ℝ) ≤ 129 * (s : ℝ) ^ 4 := by
  classical
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hsR
  have hs4 : (1 : ℝ) ≤ (s : ℝ) ^ 4 := one_le_pow₀ hsR
  by_cases hsmall : A.card ≤ 1
  · have hsmallR : (A.card : ℝ) ≤ 1 := by exact_mod_cast hsmall
    linarith
  -- Choose an attained positive diameter.
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (lt_of_not_ge hsmall)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ :=
    (A.product A).exists_max_image (fun p : ι × ι => h p.1 p.2)
      ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩⟩
  have ha : a ∈ A := (Finset.mem_product.mp hab).1
  have hb : b ∈ A := (Finset.mem_product.mp hab).2
  let D := h a b
  have hDmax : ∀ x ∈ A, ∀ y ∈ A, h x y ≤ D := by
    intro x hx y hy
    exact hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  have hDpos : 0 < D := (h_pos u hu v hv huv).trans_le (hDmax u hu v hv)
  have hDnonneg : 0 ≤ D := h_nonneg a ha b hb
  let r : ℝ := D / (32 * (s : ℝ))
  have hr : 0 < r := div_pos hDpos (by positivity)
  have hr_eq : 32 * (s : ℝ) * r = D := by
    dsimp [r]
    field_simp
  have hr_le_sr : r ≤ (s : ℝ) * r := by
    simpa using mul_le_mul_of_nonneg_right hsR hr.le
  have hr_small : r < D / 2 := by nlinarith
  have hgap : 4 * (s : ℝ) * r < D / 4 - r / 2 := by nlinarith
  -- Extend the comparison to the diagonal using both zero-diagonal hypotheses.
  have hc : ∀ x ∈ A, ∀ y ∈ A,
      h x y / 2 ≤ c x y ∧ c x y ≤ 2 * h x y := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst y
      simp [h_self x hx, c_self x hx]
    · exact h_compare x hx y hy hxy
  let ball : ι → Finset ι := fun z => A.filter (fun y => h z y ≤ r)
  -- Every small closed ball has at most `s` points, by the cluster hypothesis.
  have hball : ∀ z ∈ A, (ball z).card ≤ s := by
    intro z hz
    have hfar_center : ∃ x ∈ A, D / 2 ≤ h x z := by
      by_cases haz : D / 2 ≤ h a z
      · exact ⟨a, ha, haz⟩
      · refine ⟨b, hb, ?_⟩
        have ht := h_triangle a ha z hz b hb
        rw [h_symm z hz b hb] at ht
        change D ≤ h a z + h b z at ht
        linarith
    obtain ⟨x, hxA, hxz⟩ := hfar_center
    have hxball : x ∉ ball z := by
      intro hxball
      have hzx : h z x ≤ r := (Finset.mem_filter.mp hxball).2
      rw [h_symm z hz x hxA] at hzx
      linarith
    refine h_cluster (ball z) (Finset.filter_subset _ _) x hxA hxball
      (4 * r) (by positivity) ?_ ?_
    · intro y hy w hw
      obtain ⟨hyA, hyr⟩ := Finset.mem_filter.mp hy
      obtain ⟨hwA, hwr⟩ := Finset.mem_filter.mp hw
      have ht := h_triangle y hyA z hz w hwA
      rw [h_symm y hyA z hz] at ht
      have hcw := (hc y hyA w hwA).2
      nlinarith
    · intro y hy
      obtain ⟨hyA, hyr⟩ := Finset.mem_filter.mp hy
      have ht := h_triangle x hxA y hyA z hz
      rw [h_symm y hyA z hz] at ht
      have hcx := (hc x hxA y hyA).1
      nlinarith
  -- Choose a maximal separated set and count the resulting cover.
  obtain ⟨T, hTA, hsep, hcover⟩ :=
    exists_separated_cover A h r hr.le h_self h_symm
  have hcover_subset : A ⊆ T.biUnion ball := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := hcover x hx
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hx, htx⟩⟩
  have hcard : A.card ≤ T.card * s :=
    (Finset.card_le_card hcover_subset).trans
      (Finset.card_biUnion_le_card_mul T ball s (fun z hz => hball z (hTA hz)))
  -- The aspect-ratio bound controls the number of balls in the cover.
  have hTbound : (T.card : ℝ) ≤ 1 + 128 * (s : ℝ) ^ 3 := by
    have haspect := h_aspect T hTA (r / 2) (2 * D) (by positivity)
      (by positivity) (by
        intro x hx y hy hxy
        have hxysep := hsep x hx y hy hxy
        have hxycomp := hc x (hTA hx) y (hTA hy)
        have hxymax := hDmax x (hTA hx) y (hTA hy)
        constructor <;> nlinarith [hxycomp.1, hxycomp.2])
    have hratio : (s : ℝ) ^ 2 * (2 * D) / (r / 2) = 128 * (s : ℝ) ^ 3 := by
      apply (div_eq_iff (ne_of_gt (half_pos hr))).2
      rw [← hr_eq]
      ring
    rwa [hratio] at haspect
  have hcardR : (A.card : ℝ) ≤ (T.card : ℝ) * (s : ℝ) := by
    exact_mod_cast hcard
  have hs_le_fourth : (s : ℝ) ≤ (s : ℝ) ^ 4 := le_self_pow₀ hsR (by norm_num)
  calc
    (A.card : ℝ) ≤ (T.card : ℝ) * (s : ℝ) := hcardR
    _ ≤ (1 + 128 * (s : ℝ) ^ 3) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hTbound hspos.le
    _ = (s : ℝ) + 128 * (s : ℝ) ^ 4 := by ring
    _ ≤ 129 * (s : ℝ) ^ 4 := by linarith

end Erdos126Proof
