import Submission.StarWindowReturnClassification
import Submission.StarWindowSourceBounds

/-!
# The COMPLETE physical endpoint source, derived from actual frozen lists

This module supplies the missing aggregate inequality rather than assuming it.
Internal original endpoints are charged to distinct original selected-source
edges. Normal and exceptional endpoints are the two actual returned lists;
old normal ports are interiors and never enter this endpoint ledger. The
numeric tariff is then applied at the actual helper degree, with `h/4` used
ONLY at returned good anchors.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn.Frozen
open StarWindowAtom StarWindowColor StarWindowSource
variable {V I H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq H]
variable {G : SimpleGraph V} {A S X : Finset V} {home : V → Option H}
variable {B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)}
variable (F : Frozen B.partition home I)

lemma endpointCount_mono {D E : Finset I} (hDE : D ⊆ E) (v : V) :
    F.endpointCount D v ≤ F.endpointCount E v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hDE)

/-- The aggregate endpoint ledger is charged to actual internal ports and the
two disjoint return SYSTEMS, not to the number of original ordinary ports. -/
lemma endpointCount_decomposition (Q : Geometry G A S X home B F) (v : V) :
    F.endpointCount Finset.univ v ≤
      B.partition.portCount F.atom F.internalList v +
        F.returnedCount F.sharedList v + F.returnedCount F.exceptionalList v := by
  have hs : Finset.univ.filter (fun i => v ∈ (F.paths i).endpoints) ⊆
      (F.internalList.filter fun i => v ∈ (F.atom i).val.ports) ∪
        (F.sharedList.filter fun i => v ∈ F.returned i) ∪
        (F.exceptionalList.filter fun i => v ∈ F.returned i) := by
    intro i hi
    have hv := (Finset.mem_filter.mp hi).2
    rcases Q.retained i with hk | hk | hk
    · have hr := F.returns_none_of_internal Q hk
      have hp : v ∈ (F.atom i).val.ports := by simpa [F.endpoints_eq, returned, hr] using hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨by simp [internalList, hk], hp⟩))
    · have hp : v ∈ F.returned i := by rwa [F.endpoints_eq_returned Q (by simp [hk])] at hv
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp [exceptionalList, hk], hp⟩)
    · have hp : v ∈ F.returned i := by rwa [F.endpoints_eq_returned Q (by simp [hk])] at hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨by simp [sharedList, hk], hp⟩))
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

lemma internal_endpoint_count (v : V) :
    B.partition.portCount F.atom F.internalList v ≤ selectedCount S (internalRow G home v) :=
  B.partition.portCount_le_selected F.atom F.injective F.internalList (internalRow G home)
    (fun _ hi b => F.internal_port_rows hi b) v

lemma returnedCount_off_anchor (Q : Geometry G A S X home B F) (D : Finset I) {v : V} (hv : v ∉ A) :
    F.returnedCount D v = 0 := by
  unfold returnedCount
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact hv (F.returned_anchors Q i (Finset.mem_filter.mp hi).2)

lemma shared_endpoints_count (Q : Geometry G A S X home B F) (v : V) :
    F.endpointCount F.sharedList v = F.returnedCount F.sharedList v := by
  unfold endpointCount returnedCount
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hv⟩
    have hk := (Finset.mem_filter.mp hi).2
    exact ⟨hi, by rwa [F.endpoints_eq_returned Q (by simp [hk])] at hv⟩
  · rintro ⟨hi, hv⟩
    have hk := (Finset.mem_filter.mp hi).2
    exact ⟨hi, by rwa [F.endpoints_eq_returned Q (by simp [hk])]⟩

/-- The physical complete-source inequality (6.1), including BOTH return lists.
The two load premises are actual frozen counts, provided by successful return
histories; they are not an assumed bound on the conclusion's full source. -/
theorem complete_endpoint_source (Q : Geometry G A S X home B F)
    {p s B₀ : ℝ} (hB : 0 ≤ B₀) (dH : V → ℝ)
    (hscalar : ∀ v, (selectedCount S (internalRow G home v) : ℝ) ≤ 2 * p * dH v + s)
    (hN : ∀ v ∈ A, (F.returnedCount F.sharedList v : ℝ) ≤ B₀)
    (hX : ∀ v ∈ A, (F.returnedCount F.exceptionalList v : ℝ) ≤ B₀) (v : V) :
    (F.endpointCount Finset.univ v : ℝ) ≤ 2 * p * dH v + s + if v ∈ A then 2 * B₀ else 0 := by
  have hd : (F.endpointCount Finset.univ v : ℝ) ≤
      B.partition.portCount F.atom F.internalList v +
        F.returnedCount F.sharedList v + F.returnedCount F.exceptionalList v := by
    exact_mod_cast F.endpointCount_decomposition Q v
  have hi : (B.partition.portCount F.atom F.internalList v : ℝ) ≤ 2 * p * dH v + s :=
    (show (B.partition.portCount F.atom F.internalList v : ℝ) ≤ selectedCount S (internalRow G home v) by
      exact_mod_cast F.internal_endpoint_count v).trans (hscalar v)
  by_cases hv : v ∈ A
  · rw [if_pos hv]
    linarith [hN v hv, hX v hv]
  · rw [if_neg hv]
    rw [F.returnedCount_off_anchor Q F.sharedList hv,
      F.returnedCount_off_anchor Q F.exceptionalList hv, Nat.cast_zero] at hd
    linarith

/-- Complete frozen endpoint tariff, now with its full physical source premise
DISCHARGED. Only selected-anchor receivers use the `h/4` post-puncture bound. -/
theorem complete_endpoint_tariff (Q : Geometry G A S X home B F)
    {p s B₀ d0 h : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hB : 0 ≤ B₀) (hd0 : 0 < d0) (hh : 0 < h)
    (dH dR : V → ℝ)
    (hscalar : ∀ v, (selectedCount S (internalRow G home v) : ℝ) ≤ 2 * p * dH v + s)
    (hN : ∀ v ∈ A, (F.returnedCount F.sharedList v : ℝ) ≤ B₀)
    (hX : ∀ v ∈ A, (F.returnedCount F.exceptionalList v : ℝ) ≤ B₀)
    (hgate : 2 * s / d0 + 8 * B₀ / h ≤ p) (v : V)
    (hpos : 0 < dR v) (hhalf : dH v ≤ 2 * dR v) (hmin : d0 / 2 ≤ dR v)
    (hanchor : v ∈ A → h / 4 ≤ dR v) :
    (F.endpointCount Finset.univ v : ℝ) / dR v ≤ 5 * p := by
  have hb := F.complete_endpoint_source Q hB dH hscalar hN hX v
  by_cases hv : v ∈ A
  · simp only [if_pos hv] at hb
    exact endpoint_source_anchor hd0 hpos hp hs hB hh hb hhalf hmin (hanchor hv) hgate
  · simp only [if_neg hv, add_zero] at hb
    exact endpoint_source_nonanchor hd0 hpos hp hs hB hh hb hhalf hmin hgate
end StarWindowReturn.Frozen
