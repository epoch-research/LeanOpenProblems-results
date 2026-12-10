import Submission.E773.TorsionKernel

/-! # Character sums and coprime reindexing on torsion grids

The canonical character summed over a positive grid detects divisibility of the integer
frequency. On grids of coprime denominators, addition and subtraction have no collisions
and preserve the lower bound on the additive order of the second point.
-/

namespace E773.GridOps10

open scoped BigOperators

/-- Orthogonality on the `c`-torsion grid, for signed frequencies `h`. -/
theorem sum_e_zsmul {c : ℕ} (hc : 0 < c) (h : ℤ) :
    (∑ b ∈ torsionGrid c, e (h • b)) = if (c : ℤ) ∣ h then (c : ℂ) else 0 := by
  classical
  let t : T := ((1 / (c : ℝ) : ℝ) : T)
  have ht : addOrderOf t = c := AddCircle.addOrderOf_period_div hc
  have hgrid : torsionGrid c = (Finset.range c).image (fun k : ℕ => k • t) := by
    apply Finset.image_congr
    intro k _
    simpa only [mul_one] using AddCircle.natCast_div_mul_eq_nsmul (1 : ℝ) (c : ℝ) 1 k
  have hinj : Set.InjOn (fun k : ℕ => k • t) (Finset.range c) := by
    simpa only [Finset.coe_range, ht] using (nsmul_injOn_Iio_addOrderOf (x := t))
  have hdiv : (c : ℤ) ∣ h ↔ h • t = 0 := by
    simpa only [ht] using (addOrderOf_dvd_iff_zsmul_eq_zero (x := t) (i := h))
  calc
    _ = ∑ k ∈ Finset.range c, e (h • (k • t)) := by rw [hgrid, Finset.sum_image hinj]
    _ = ∑ k ∈ Finset.range c, e (h • t) ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_comm h k t, TorsionKernel.e_nsmul]
    _ = _ := by
      by_cases hd : (c : ℤ) ∣ h
      · simp [hd, hdiv.mp hd, TorsionKernel.e_zero]
      · have hct : c • t = 0 := ht ▸ addOrderOf_nsmul_eq_zero t
        have hp : e (h • t) ^ c = 1 := by
          rw [← TorsionKernel.e_nsmul, smul_comm c h t, hct, smul_zero, TorsionKernel.e_zero]
        rw [if_neg hd, geom_sum_eq (TorsionKernel.e_ne_one (fun hz => hd (hdiv.mpr hz))), hp]
        simp

private theorem neg_mem_grid {q : ℕ} (hq : 0 < q) {x : T} (hx : x ∈ torsionGrid q) :
    -x ∈ torsionGrid q := by
  apply (mem_torsionGrid_iff hq).2
  rw [smul_neg, (mem_torsionGrid_iff hq).1 hx, neg_zero]

private theorem neg_mem_high {q Q : ℕ} (hq : 0 < q) {x : T}
    (hx : x ∈ (torsionGrid q).filter (Q < addOrderOf ·)) :
    -x ∈ (torsionGrid q).filter (Q < addOrderOf ·) := by
  obtain ⟨hx, hQ⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨neg_mem_grid hq hx, by rwa [addOrderOf_neg]⟩

/-- Reindex a nested sum by an injection on the product before restricting its second factor. -/
private theorem sum_product_image_le {B W' W V : Finset T} (φ : T → T → T)
    (hinj : Set.InjOn (fun p : T × T => φ p.1 p.2) ↑(B ×ˢ W)) (hW : W' ⊆ W)
    (hmem : ∀ {b w}, b ∈ B → w ∈ W' → φ b w ∈ V) (f : T → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ b ∈ B, ∑ w ∈ W', f (φ b w)) ≤ ∑ v ∈ V, f v := by
  classical
  let ψ (p : T × T) := φ p.1 p.2
  have hi : Set.InjOn ψ ↑(B ×ˢ W') :=
    hinj.mono (Finset.coe_subset.mpr (Finset.product_subset_product_right hW))
  calc
    _ = ∑ p ∈ B ×ˢ W', f (ψ p) := (Finset.sum_product' B W' _).symm
    _ = ∑ v ∈ (B ×ˢ W').image ψ, f v := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr
      (fun p hp => hmem (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2))
      (fun v _ _ => hf v)

section Coprime

variable {c m : ℕ} (hc : 0 < c) (hm : 0 < m) (hcm : c.Coprime m)
include hc hm hcm

/-- The two summands have coprime orders, so their sum has the product order. -/
theorem addOrderOf_add_eq_mul {b w : T} (hb : b ∈ torsionGrid c) (hw : w ∈ torsionGrid m) :
    addOrderOf (b + w) = addOrderOf b * addOrderOf w :=
  (AddCommute.all b w).addOrderOf_add_eq_mul_addOrderOf_of_coprime <|
    hcm.of_dvd (addOrderOf_of_mem_torsionGrid hc hb).2 (addOrderOf_of_mem_torsionGrid hm hw).2

/-- Addition maps any grid point and any high-order point to the high part of the product grid. -/
theorem add_mem_high {Q : ℕ} {b w : T} (hb : b ∈ torsionGrid c)
    (hw : w ∈ (torsionGrid m).filter (Q < addOrderOf ·)) :
    b + w ∈ (torsionGrid (c * m)).filter (Q < addOrderOf ·) := by
  obtain ⟨hw, hQ⟩ := Finset.mem_filter.mp hw
  have hob := addOrderOf_of_mem_torsionGrid hc hb
  have how := addOrderOf_of_mem_torsionGrid hm hw
  have he := addOrderOf_add_eq_mul hc hm hcm hb hw
  refine Finset.mem_filter.mpr ⟨(mem_torsionGrid_iff (Nat.mul_pos hc hm)).2 ?_, ?_⟩
  · rw [← addOrderOf_dvd_iff_nsmul_eq_zero, he]
    exact Nat.mul_dvd_mul hob.2 how.2
  · rw [he]
    exact hQ.trans_le (Nat.le_mul_of_pos_left _ hob.1)

/-- The AM–GM orientation: the high-order point minus the first point stays high. -/
theorem sub_mem_high {Q : ℕ} {b w : T} (hb : b ∈ torsionGrid c)
    (hw : w ∈ (torsionGrid m).filter (Q < addOrderOf ·)) :
    w - b ∈ (torsionGrid (c * m)).filter (Q < addOrderOf ·) := by
  simpa only [sub_eq_add_neg, add_comm w (-b)] using
    add_mem_high hc hm hcm (neg_mem_grid hc hb) hw

/-- The opposite subtraction orientation also stays high. -/
theorem sub_rev_mem_high {Q : ℕ} {b w : T} (hb : b ∈ torsionGrid c)
    (hw : w ∈ (torsionGrid m).filter (Q < addOrderOf ·)) :
    b - w ∈ (torsionGrid (c * m)).filter (Q < addOrderOf ·) := by
  simpa only [sub_eq_add_neg] using add_mem_high hc hm hcm hb (neg_mem_high hm hw)

/-- Addition is injective even on the full product of coprime grids. -/
theorem add_injOn : Set.InjOn (fun p : T × T => p.1 + p.2) ↑(torsionGrid c ×ˢ torsionGrid m) := by
  rintro ⟨b, w⟩ hp ⟨b', w'⟩ hp' he
  obtain ⟨hb, hw⟩ := Finset.mem_product.mp hp
  obtain ⟨hb', hw'⟩ := Finset.mem_product.mp hp'
  change b + w = b' + w' at he
  -- The common difference lies in both kernels, hence its order divides gcd(c,m) = 1.
  have hd : b - b' = w' - w := sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm b' w'))
  have hbc : c • (b - b') = 0 := by
    rw [nsmul_sub, (mem_torsionGrid_iff hc).mp hb, (mem_torsionGrid_iff hc).mp hb', sub_self]
  have hbm : m • (b - b') = 0 := by
    rw [hd, nsmul_sub, (mem_torsionGrid_iff hm).mp hw', (mem_torsionGrid_iff hm).mp hw, sub_self]
  have hbb := sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcm
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hbc) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hbm)))
  subst b'
  exact Prod.ext rfl (add_left_cancel he)

/-- Injectivity for the difference `w - b`, also on the full product. -/
theorem sub_injOn : Set.InjOn (fun p : T × T => p.2 - p.1) ↑(torsionGrid c ×ˢ torsionGrid m) := by
  rintro ⟨b, w⟩ hp ⟨b', w'⟩ hp' he
  obtain ⟨hb, hw⟩ := Finset.mem_product.mp hp
  obtain ⟨hb', hw'⟩ := Finset.mem_product.mp hp'
  change w - b = w' - b' at he
  have hh : (-b, w) = (-b', w') := by
    apply add_injOn hc hm hcm
    · exact Finset.mem_product.mpr ⟨neg_mem_grid hc hb, hw⟩
    · exact Finset.mem_product.mpr ⟨neg_mem_grid hc hb', hw'⟩
    · simpa only [sub_eq_add_neg, add_comm w (-b), add_comm w' (-b')] using he
  simpa only [Prod.mk.injEq, neg_inj] using hh

/-- Injectivity for the reverse difference `b - w`. -/
theorem sub_rev_injOn : Set.InjOn (fun p : T × T => p.1 - p.2) ↑(torsionGrid c ×ˢ torsionGrid m) := by
  intro p hp p' hp' he
  exact sub_injOn hc hm hcm hp hp' ((sub_eq_sub_iff_comm _ _ _).mp he)

/-- Sum a nonnegative function over the collision-free image of `(b,w) ↦ b + w`. -/
theorem sum_add_le {Q : ℕ} (f : T → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ b ∈ torsionGrid c, ∑ w ∈ (torsionGrid m).filter (Q < addOrderOf ·), f (b + w)) ≤
      ∑ v ∈ (torsionGrid (c * m)).filter (Q < addOrderOf ·), f v :=
  sum_product_image_le (· + ·) (add_injOn hc hm hcm) (Finset.filter_subset _ _)
    (add_mem_high hc hm hcm) f hf

/-- The subtraction bound in the orientation needed for AM–GM: `w - b`. -/
theorem sum_sub_le {Q : ℕ} (f : T → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ b ∈ torsionGrid c, ∑ w ∈ (torsionGrid m).filter (Q < addOrderOf ·), f (w - b)) ≤
      ∑ v ∈ (torsionGrid (c * m)).filter (Q < addOrderOf ·), f v :=
  sum_product_image_le (fun b w => w - b) (sub_injOn hc hm hcm) (Finset.filter_subset _ _)
    (sub_mem_high hc hm hcm) f hf

/-- Companion to `sum_sub_le` for the opposite difference `b - w`. -/
theorem sum_sub_rev_le {Q : ℕ} (f : T → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ b ∈ torsionGrid c, ∑ w ∈ (torsionGrid m).filter (Q < addOrderOf ·), f (b - w)) ≤
      ∑ v ∈ (torsionGrid (c * m)).filter (Q < addOrderOf ·), f v :=
  sum_product_image_le (· - ·) (sub_rev_injOn hc hm hcm) (Finset.filter_subset _ _)
    (sub_rev_mem_high hc hm hcm) f hf

end Coprime
end E773.GridOps10
