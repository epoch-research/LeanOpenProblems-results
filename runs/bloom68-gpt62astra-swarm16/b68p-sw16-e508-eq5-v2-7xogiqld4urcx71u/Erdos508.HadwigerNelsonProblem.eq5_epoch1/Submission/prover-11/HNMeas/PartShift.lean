import Submission.HNMeas.Partition

/-! # Shifting a measurable set out of a minimal partition class -/

open Set MeasureTheory CircleShadow

namespace OptMin

private theorem apart_mono {s t s' t' : Set ℂ} (h : Apart s t) (hs : s' ⊆ s) (ht : t' ⊆ t) :
    Apart s' t' := by
  filter_upwards [h] with x hx hxs
  filter_upwards [hx (hs hxs)] with u hu
  exact fun hxu => hu (ht hxu)

private theorem apart_union_self {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hss : Apart s s) (htt : Apart t t) (hst : Apart s t) : Apart (s ∪ t) (s ∪ t) := by
  filter_upwards [hss, hst, Apart.symm hs ht hst, htt] with x h₁ h₂ h₃ h₄ hx
  rcases hx with hx | hx
  · filter_upwards [h₁ hx, h₂ hx] with u hu hv
    exact fun h => h.elim hu hv
  · filter_upwards [h₃ hx, h₄ hx] with u hu hv
    exact fun h => h.elim hu hv

/-- Remove `W` from all old classes before adding pairwise disjoint subsets of `W`. -/
private theorem reassign_disjoint {α ι : Type*} {a m : ι → Set α} {W : Set α}
    (ha : Pairwise (fun j k => Disjoint (a j) (a k)))
    (hm : Pairwise (fun j k => Disjoint (m j) (m k))) (hw : ∀ j, m j ⊆ W) :
    Pairwise (fun j k => Disjoint ((a j \ W) ∪ m j) ((a k \ W) ∪ m k)) := by
  have sep (j k) : Disjoint (a j \ W) (m k) := disjoint_left.2 fun _ hx hy => hx.2 (hw k hy)
  intro j k hjk
  exact (((ha hjk).mono sdiff_subset sdiff_subset).union_right (sep j k)).union_left
    ((sep k j).symm.union_right (hm hjk))

/-- If almost every displaced point has an available third class with zero circle mass,
then minimality of the donor class forces the set being shifted to be null. -/
theorem null_if_shift {n : ℕ} {Ω : Set ℂ} (A : Part n Ω) {i r : Fin n} (hne : i ≠ r)
    {V : Set ℂ} (hm : MeasurableSet V) (hs : V ⊆ A.s r)
    (ha : ∀ᵐ x ∂volume, x ∈ A.s i → 0 < CircleSmooth.n V x →
      ∃ j : Fin n, j ≠ i ∧ j ≠ r ∧ CircleSmooth.n (A.s j) x = 0)
    (hmin : ∀ B : Part n Ω, B.s r ⊆ A.s r → volume (A.s r \ B.s r) = 0) : volume V = 0 := by
  classical
  let D := A.s i ∩ {x | 0 < CircleSmooth.n V x}
  have hD : MeasurableSet D := (A.meas i).inter (measurableSet_lt measurable_const
    (CircleSmooth.measurable_n hm))
  have hDA : D ⊆ A.s i := inter_subset_left
  have hIV : Disjoint (A.s i) V := (A.disj hne).mono_right hs
  have hAD (j) (hji : j ≠ i) : Disjoint (A.s j) D := (A.disj hji).mono_right hDA

  -- `E j` contains the points seeking reassignment that could go to `j`.
  -- `disjointed E j` keeps exactly those for which `j` is the least possible index.
  let E (j : Fin n) : Set ℂ := if j = i then V else if j = r then ∅
    else D ∩ {x | CircleSmooth.n (A.s j) x = 0}
  have hE (j) : MeasurableSet (E j) := by
    dsimp only [E]
    split_ifs
    · exact hm
    · exact MeasurableSet.empty
    · exact hD.inter (measurableSet_eq_fun (CircleSmooth.measurable_n (A.meas j)) measurable_const)
  have hM (j) : MeasurableSet (disjointed E j) :=
    disjointedRec (fun _ k ht => MeasurableSet.diff ht (hE k)) (hE j)
  have hED (j) (hji : j ≠ i) : E j ⊆ D := by
    simp only [E, if_neg hji]
    split_ifs
    · exact empty_subset _
    · exact inter_subset_left
  have hMW (j) : disjointed E j ⊆ D ∪ V := by
    refine (disjointed_subset E j).trans ?_
    by_cases hji : j = i
    · simpa only [E, if_pos hji] using (subset_union_right : V ⊆ D ∪ V)
    · exact (hED j hji).trans subset_union_left

  let C (j : Fin n) := (A.s j \ (D ∪ V)) ∪ disjointed E j
  -- The first-choice rule never discards any of V: no other index is eligible there.
  have hMi : disjointed E i = V := by
    have hi : E i = V := if_pos rfl
    refine (disjointed_eq_self fun j hji => ?_).trans hi
    rw [hi]
    exact hIV.mono_left ((hED j hji.ne).trans hDA)
  have hCi : C i = (A.s i \ D) ∪ V := by
    dsimp only [C]
    rw [hMi, ← Set.sdiff_sdiff, Set.sdiff_union_self]
  have hCr : C r = A.s r \ V := by
    have her : E r = ∅ := by simp [E, hne.symm]
    have hMr : disjointed E r = ∅ := subset_empty_iff.1 (her ▸ disjointed_subset E r)
    dsimp only [C]
    rw [hMr, union_empty, ← Set.sdiff_sdiff, sdiff_eq_left.mpr (hAD r hne.symm)]
  have hCj (j) (hji : j ≠ i) (hjr : j ≠ r) : C j = A.s j ∪ disjointed E j := by
    dsimp only [C]
    rw [sdiff_eq_left.mpr ((hAD j hji).union_right ((A.disj hjr).mono_right hs))]

  have hcov : ∀ᵐ x ∂volume, x ∈ Ω → ∃ j, x ∈ C j := by
    filter_upwards [A.cov, ha] with x hcx hax hxΩ
    by_cases hw : x ∈ D ∪ V
    · have he : x ∈ ⋃ j, E j := by
        rcases hw with hd | hv
        · obtain ⟨j, hji, hjr, hz⟩ := hax hd.1 hd.2
          apply mem_iUnion_of_mem j
          simpa only [E, if_neg hji, if_neg hjr] using
            (show x ∈ D ∩ {y | CircleSmooth.n (A.s j) y = 0} from ⟨hd, hz⟩)
        · exact mem_iUnion_of_mem i (by simpa only [E, if_pos rfl] using hv)
      rw [← iUnion_disjointed] at he
      obtain ⟨j, hj⟩ := mem_iUnion.mp he
      exact ⟨j, Or.inr hj⟩
    · obtain ⟨j, hj⟩ := hcx hxΩ
      exact ⟨j, Or.inl ⟨hj, hw⟩⟩

  have hApart (j) : Apart (C j) (C j) := by
    by_cases hji : j = i
    · subst j
      rw [hCi]
      apply apart_union_self ((A.meas i).diff hD) hm
        (apart_mono (A.apart i) sdiff_subset sdiff_subset) (apart_mono (A.apart r) hs hs)
      apply (apart_iff _ _).2
      refine ae_of_all _ fun x hx => le_antisymm (le_of_not_gt ?_) measureReal_nonneg
      exact fun hp => hx.2 ⟨hx.1, hp⟩
    by_cases hjr : j = r
    · subst j
      rw [hCr]
      exact apart_mono (A.apart r) sdiff_subset sdiff_subset
    · have hem : disjointed E j ⊆ D ∩ {x | CircleSmooth.n (A.s j) x = 0} := by
        simpa only [E, if_neg hji, if_neg hjr] using disjointed_subset E j
      have hsub : disjointed E j ⊆ A.s i := hem.trans (inter_subset_left.trans hDA)
      rw [hCj j hji hjr, union_comm (A.s j)]
      exact apart_union_self (hM j) (A.meas j) (apart_mono (A.apart i) hsub hsub) (A.apart j)
        ((apart_iff _ _).2 (ae_of_all _ fun _ hx => (hem hx).2))

  have hWΩ : D ∪ V ⊆ Ω := union_subset (hDA.trans (A.sub i)) (hs.trans (A.sub r))
  let B : Part n Ω := {
    s := C
    meas := fun j => ((A.meas j).diff (hD.union hm)).union (hM j)
    disj := reassign_disjoint A.disj (disjoint_disjointed E) hMW
    sub := fun j => union_subset (sdiff_subset.trans (A.sub j)) ((hMW j).trans hWΩ)
    cov := hcov
    apart := hApart }
  have hr : B.s r = A.s r \ V := hCr
  have hh := hmin B (hr ▸ sdiff_subset)
  rwa [hr, Set.sdiff_sdiff_cancel_left hs] at hh

end OptMin
