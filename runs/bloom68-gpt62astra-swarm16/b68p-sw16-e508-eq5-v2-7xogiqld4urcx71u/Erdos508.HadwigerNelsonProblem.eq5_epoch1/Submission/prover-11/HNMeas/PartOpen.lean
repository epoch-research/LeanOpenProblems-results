import Submission.HNMeas.Partition

/-! # An open representative for the last class of a partition -/

open Set Filter MeasureTheory CircleSmooth CircleShadow
open scoped BigOperators

namespace OptMin

/-- A continuous `[0,1]` mask positive exactly on the given open set. -/
private theorem exists_open_mask {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    ∃ m : ℂ → ℝ, Continuous m ∧ (∀ x, 0 ≤ m x) ∧ (∀ x, m x ≤ 1) ∧
      ∀ x, 0 < m x ↔ x ∈ Ω := by
  by_cases hu : Ω = univ
  · subst Ω
    exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun _ => le_rfl, by simp⟩
  · refine ⟨fun x => min 1 (Metric.infDist x Ωᶜ),
      continuous_const.min (Metric.continuous_infDist_pt _),
      fun _ => le_min zero_le_one Metric.infDist_nonneg, fun _ => min_le_left _ _, ?_⟩
    intro x
    simp only [lt_min_iff, zero_lt_one, true_and,
      ← hΩ.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hu), notMem_compl_iff]

/-- If every possible shift out of class `r` is null, `r` agrees almost everywhere
with an open, unit-independent subset of `Ω`. -/
theorem open_last_of_null_shift {n : ℕ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (A : Part n Ω) (r : Fin n)
    (hshift : ∀ i : Fin n, i ≠ r → ∀ V : Set ℂ, MeasurableSet V → V ⊆ A.s r →
      (∀ᵐ x ∂volume, x ∈ A.s i → 0 < CircleSmooth.n V x →
        ∃ j : Fin n, j ≠ i ∧ j ≠ r ∧ CircleSmooth.n (A.s j) x = 0) → volume V = 0) :
    ∃ O : Set ℂ, IsOpen O ∧ O ⊆ Ω ∧ A.s r =ᵐ[volume] O ∧
      (∀ x ∈ O, ∀ y ∈ O, ‖x-y‖ ≠ 1) := by
  classical
  obtain ⟨m, hm, hm0, hm1, hmpos⟩ := exists_open_mask hΩ
  let t (i : Fin n) := Finset.univ.erase i
  have ht {i j : Fin n} : j ∈ t i ↔ j ≠ i := by simp [t]
  let mass (j : Fin n) := CircleSmooth.n (A.s j)
  let β (i : Fin n) (x : ℂ) := m x * ∏ j ∈ t i, mass j x
  have hn0 (j : Fin n) (x : ℂ) : 0 ≤ mass j x := measureReal_nonneg
  have hn1 (j : Fin n) (x : ℂ) : mass j x ≤ 1 := (le_abs_self _).trans (abs_n_le_one _ _)
  have hmeas (i) : Measurable (β i) :=
    hm.measurable.mul ((t i).measurable_fun_prod fun j _ => measurable_n (A.meas j))
  have h0 (i x) : 0 ≤ β i x := mul_nonneg (hm0 x) (Finset.prod_nonneg fun j _ => hn0 j x)
  have h1 (i x) : β i x ≤ 1 := mul_le_one₀ (hm1 x) (Finset.prod_nonneg fun j _ => hn0 j x)
    (Finset.prod_le_one (fun j _ => hn0 j x) fun j _ => hn1 j x)
  have hcont (i) : Continuous (T (β i)) := continuous_mask_prod_circle_mass (t i)
    (fun j _ => A.meas j) hm (fun x => (abs_of_nonneg (hm0 x)).le.trans (hm1 x))

  -- Off class `i`, either the mask vanishes or the point's own color has zero mass.
  have hself : ∀ᵐ x ∂volume, ∀ j, x ∈ A.s j → mass j x = 0 :=
    ae_all_iff.2 fun j => (apart_iff _ _).mp (A.apart j)
  have hoff (i) : ∀ᵐ x ∂volume, x ∉ A.s i → β i x = 0 := by
    filter_upwards [A.cov, hself] with x hc hz hi
    by_cases hx : x ∈ Ω
    · obtain ⟨j, hj⟩ := hc hx
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have hprod : ∏ k ∈ t i, mass k x = 0 := Finset.prod_eq_zero (ht.mpr hji) (hz j hj)
      simp [β, hprod]
    · have hmx : m x = 0 := le_antisymm (le_of_not_gt ((hmpos x).not.mpr hx)) (hm0 x)
      simp [β, hmx]
  have hexcl (i) : ∀ᵐ x ∂volume, x ∈ A.s i → T (β i) x = 0 := by
    filter_upwards [A.apart i, ae_sample_add (hoff i)] with x ha hs hx
    apply (kernel_null_iff (hmeas i) (h0 i) (h1 i) x).2
    filter_upwards [ha hx, hs] with u hu hsu using hsu hu

  -- Test the zero locus on `r`. A point of `i` seeing it has positive `r`-mass;
  -- the reversed zero shadow forces a vanishing factor of a distinct third color.
  have hpos (i : Fin n) (hir : i ≠ r) : ∀ᵐ x ∂volume, x ∈ A.s r → 0 < T (β i) x := by
    let V := A.s r ∩ {x | T (β i) x = 0}
    have hV : MeasurableSet V := (A.meas r).inter (isClosed_eq (hcont i) continuous_const).measurableSet
    have hVr : V ⊆ A.s r := inter_subset_left
    have hrev := reverse_zero_shadow (hmeas i) (h0 i) (h1 i) hV (ae_of_all _ fun _ hx => hx.2)
    have hnull : volume V = 0 := by
      apply hshift i hir V hV hVr
      filter_upwards [hrev] with x hrevx hi hp
      have hr : 0 < mass r x := hp.trans_le (measureReal_mono (preimage_mono hVr))
      have hz : β i x = 0 := le_antisymm (le_of_not_gt fun hb => hp.ne' (hrevx hb)) (h0 i x)
      have hprod : ∏ j ∈ t i, mass j x = 0 :=
        (mul_eq_zero.mp hz).resolve_left ((hmpos x).mpr (A.sub i hi)).ne'
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod
      exact ⟨j, ht.mp hj, fun e => hr.ne' (e ▸ hj0), hj0⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hr
    exact lt_of_le_of_ne (integral_nonneg fun u => h0 i (x+u)) (fun he => hx ⟨hr, he.symm⟩)

  let O := Ω ∩ ⋂ i : {j : Fin n // j ≠ r}, {x | 0 < T (β i.val) x}
  have ho : IsOpen O := hΩ.inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcont i.val))
  have hp : ∀ᵐ x ∂volume, ∀ i : {j : Fin n // j ≠ r}, x ∈ A.s r → 0 < T (β i.val) x :=
    ae_all_iff.2 fun i => hpos i.val i.property
  have heq : A.s r =ᵐ[volume] O := by
    filter_upwards [A.cov, hp, ae_all_iff.2 hexcl] with x hcov hpx hzx
    apply propext
    constructor
    · intro hx
      exact ⟨A.sub r hx, mem_iInter.2 fun i => hpx i hx⟩
    · intro hx
      obtain ⟨i, hi⟩ := hcov hx.1
      by_cases hir : i = r
      · exact hir ▸ hi
      · have hpi : 0 < T (β i) x := mem_iInter.mp hx.2 ⟨i, hir⟩
        exact (hpi.ne' (hzx i hi)).elim
  exact ⟨O, ho, inter_subset_left, heq, open_free_of_apart ho ((A.apart r).congr heq heq)⟩

end OptMin

#print axioms OptMin.open_last_of_null_shift
