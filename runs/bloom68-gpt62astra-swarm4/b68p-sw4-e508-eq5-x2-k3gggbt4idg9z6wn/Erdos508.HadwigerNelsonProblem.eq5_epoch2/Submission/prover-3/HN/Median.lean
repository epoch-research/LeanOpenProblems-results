import Submission.HN.MedianTree

/-! # Order-two charts for locally tree-supported weights

`median_open_cover` gives the five relatively open sets. The parameter space can be
any pseudometric space, in particular a compact triangle with its subtype topology.
The same cutoff works for any family of radii for which the hypotheses hold uniformly:
there is no radius loss. The quantitative threshold `α` may be any number in `(0, 1/5]`.
-/

namespace HN

open Set Metric Filter
open scoped Topology ENNReal

/-- No point belongs to three sets with distinct indices. -/
def NoTriple {I X : Type*} (U : I → Set X) : Prop :=
  ∀ x i j k, i ≠ j → i ≠ k → j ≠ k → x ∈ U i → x ∈ U j → x ∈ U k → False

/-- Intrinsic, extension-independent closed median core (closedness is proved below). -/
def medianCore {X : Type*} (m : X → Ink → ℝ) (H : X → SimpleGraph Ink) (i : Ink) : Set X :=
  {x | Median.ActiveMedian (H x) (m x) i}

/-- The intrinsic cores form a closed cover of order two. Only positive vertices need to be
reachable from one another; we do not need to forbid edges touching zero-weight vertices. -/
theorem median_closed_cover {X : Type*} [TopologicalSpace X] (m : X → Ink → ℝ)
    (H : X → SimpleGraph Ink) {α β : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 5) (hβ : 0 < β)
    (hm : Continuous m) (hw : ∀ x i, 0 ≤ m x i) (hs : ∀ x, ∑ i, m x i = 1)
    (hr : ∀ x i j, 0 < m x i → 0 < m x j → (H x).Reachable i j)
    (hlocal : ∀ x, ∃ T : SimpleGraph Ink, T.IsTree ∧ ∀ᶠ y in 𝓝 x, H y ≤ T)
    (hcut : ∀ x, MedianCut (H x) (m x) α β) :
    (∀ i, IsClosed (medianCore m H i)) ∧ (∀ x, ∃ i, x ∈ medianCore m H i) ∧
      NoTriple (medianCore m H) ∧ (∀ i x, x ∈ medianCore m H i → min β α ≤ m x i) := by
  have bound x {T : SimpleGraph Ink} (hT : T.IsTree) (hle : H x ≤ T) i
      (hi : Median.Minimizes T (m x) i) : min β α ≤ m x i :=
    Median.mass_at_minimizer hT hle (hw x) (hs x) hα' (hcut x) hi
  have pos x {T : SimpleGraph Ink} (hT : T.IsTree) (hle : H x ≤ T) i
      (hi : Median.Minimizes T (m x) i) : 0 < m x i :=
    (lt_min hβ hα).trans_le (bound x hT hle i hi)
  have chart x {T : SimpleGraph Ink} (hT : T.IsTree) (hle : H x ≤ T) i :
      x ∈ medianCore m H i ↔ Median.Minimizes T (m x) i :=
    Median.activeMedian_iff hT hle (hw x) (hr x) (pos x hT hle) i
  have cont (T : SimpleGraph Ink) i : Continuous (fun x ↦ Median.cost T (m x) i) :=
    continuous_finsetSum _ (fun z _ ↦ ((continuous_apply z).comp hm).mul continuous_const)
  have closedChart (T : SimpleGraph Ink) i : IsClosed {x | Median.Minimizes T (m x) i} := by
    unfold Median.Minimizes
    rw [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le (cont T i) (cont T j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro x hx
    obtain ⟨T, hT, hle⟩ := hlocal x
    have hx' : x ∈ {y | Median.Minimizes T (m y) i}ᶜ :=
      fun h ↦ hx ((chart x hT hle.self_of_nhds i).mpr h)
    filter_upwards [hle, (closedChart T i).isOpen_compl.mem_nhds hx'] with y hy hy'
    exact fun h ↦ hy' ((chart y hT hy i).mp h)
  · intro x
    obtain ⟨T, hT, hle⟩ := hlocal x
    obtain ⟨i, hi⟩ := Median.exists_minimizes T (m x)
    exact ⟨i, (chart x hT hle.self_of_nhds i).mpr hi⟩
  · intro x i j k hij hik hjk hi hj hk
    obtain ⟨T, hT, hle⟩ := hlocal x
    have he := hle.self_of_nhds
    exact Median.no_three_minimizes hT (hw x) (pos x hT he) hij hik hjk
      ((chart x hT he i).mp hi) ((chart x hT he j).mp hj) ((chart x hT he k).mp hk)
  · intro i x hi
    obtain ⟨T, hT, hle⟩ := hlocal x
    exact bound x hT hle.self_of_nhds i ((chart x hT hle.self_of_nhds i).mp hi)

/-- Thicken finitely many order-two closed sets inside prescribed open supersets without
creating any triple overlaps. Each index must be strictly closer than the further of
*every* pair of other indices. Extended distances also handle empty cores. -/
theorem thicken_noTriple {X I : Type*} [PseudoEMetricSpace X] [Finite I] (C O : I → Set X)
    (hC : ∀ i, IsClosed (C i)) (hO : ∀ i, IsOpen (O i)) (hCO : ∀ i, C i ⊆ O i)
    (hord : NoTriple C) : ∃ U : I → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, C i ⊆ U i) ∧
      NoTriple U ∧ (∀ i, U i ⊆ O i) := by
  let d (i : I) (x : X) := infEDist x (C i)
  let U (i : I) := O i ∩ {x | ∀ j k, i ≠ j → i ≠ k → j ≠ k → d i x < max (d j x) (d k x)}
  have hd i : Continuous (d i) := continuous_infEDist
  have hdpos {i x} (hn : x ∉ C i) : 0 < d i x :=
    pos_iff_ne_zero.mpr (fun h ↦ hn ((mem_iff_infEDist_zero_of_closed (hC i)).mpr h))
  refine ⟨U, ?_, ?_, ?_, fun _ _ hx ↦ hx.1⟩
  · intro i
    apply (hO i).inter
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (hd i) ((hd j).max (hd k))
  · intro i x hx
    refine ⟨hCO i hx, fun j k hij hik hjk ↦ ?_⟩
    have hi : d i x = 0 := infEDist_zero_of_mem hx
    rw [hi, lt_sup_iff]
    by_cases hj : x ∈ C j
    · exact Or.inr (hdpos (fun hk ↦ hord x i j k hij hik hjk hx hj hk))
    · exact Or.inl (hdpos hj)
  · intro x i j k hij hik hjk hi hj hk
    have hi' := hi.2 j k hij hik hjk
    have hj' := hj.2 i k hij.symm hjk hik
    have hk' := hk.2 i j hik.symm hjk.symm hij
    rcases le_total (d i x) (d j x) with h | h
    · rw [max_eq_right h] at hk'
      exact hj'.not_ge (max_le h hk'.le)
    · rw [max_eq_left h] at hk'
      exact hi'.not_ge (max_le h hk'.le)

/-- **Local tree chart theorem.** On each open star `U i`, the weight of `i` is strictly
larger than any prescribed common cutoff `c < min β α`. For the `1/20` cut test take
`α = 1/20` and `c = min β (1/20) / 2`. No compactness of `X` is needed. -/
theorem median_open_cover {X : Type*} [PseudoMetricSpace X] (m : X → Ink → ℝ)
    (H : X → SimpleGraph Ink) {α β c : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 5) (hβ : 0 < β)
    (hc : c < min β α) (hm : Continuous m) (hw : ∀ x i, 0 ≤ m x i) (hs : ∀ x, ∑ i, m x i = 1)
    (hr : ∀ x i j, 0 < m x i → 0 < m x j → (H x).Reachable i j)
    (hlocal : ∀ x, ∃ T : SimpleGraph Ink, T.IsTree ∧ ∀ᶠ y in 𝓝 x, H y ≤ T)
    (hcut : ∀ x, MedianCut (H x) (m x) α β) :
    ∃ U : Ink → Set X, (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ NoTriple U ∧
      (∀ i x, x ∈ U i → c < m x i) := by
  obtain ⟨hC, hcov, hord, hmass⟩ := median_closed_cover m H hα hα' hβ hm hw hs hr hlocal hcut
  obtain ⟨U, hU, hCU, htwo, hUO⟩ := thicken_noTriple (medianCore m H) (fun i ↦ {x | c < m x i})
    hC (fun i ↦ isOpen_lt continuous_const ((continuous_apply i).comp hm))
    (fun i x hx ↦ hc.trans_le (hmass i x hx)) hord
  refine ⟨U, hU, fun x ↦ ?_, htwo, fun i _ hx ↦ hUO i hx⟩
  obtain ⟨i, hi⟩ := hcov x
  exact ⟨i, hCU i hi⟩

/-- A local common forest is already enough: extend it, once per neighborhood, inside the
complete graph. No extension choices need to be compatible on overlaps. -/
theorem local_spanning_tree_of_local_forest {X V : Type*} [TopologicalSpace X] [Nonempty V]
    {H : X → SimpleGraph V}
    (h : ∀ x, ∃ F : SimpleGraph V, F.IsAcyclic ∧ ∀ᶠ y in 𝓝 x, H y ≤ F) :
    ∀ x, ∃ T : SimpleGraph V, T.IsTree ∧ ∀ᶠ y in 𝓝 x, H y ≤ T := by
  intro x
  obtain ⟨F, hF, hle⟩ := h x
  obtain ⟨T, hFT, -, hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show F ≤ ⊤ from le_top) hF
  exact ⟨T, hT, hle.mono fun _ hy ↦ hy.trans hFT⟩

/-- The `1/20` disk-mass chart, with its common positive constant made explicit. -/
theorem median_open_cover_twentieth {X : Type*} [PseudoMetricSpace X] (m : X → Ink → ℝ)
    (H : X → SimpleGraph Ink) {β : ℝ} (hβ : 0 < β) (hm : Continuous m)
    (hw : ∀ x i, 0 ≤ m x i) (hs : ∀ x, ∑ i, m x i = 1)
    (hr : ∀ x i j, 0 < m x i → 0 < m x j → (H x).Reachable i j)
    (hlocal : ∀ x, ∃ T : SimpleGraph Ink, T.IsTree ∧ ∀ᶠ y in 𝓝 x, H y ≤ T)
    (hcut : ∀ x, MedianCut (H x) (m x) (1/20) β) :
    ∃ U : Ink → Set X, (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ NoTriple U ∧
      (∀ i x, x ∈ U i → min β (1/20) / 2 ≤ m x i) := by
  have hα : (0 : ℝ) < 1/20 := by norm_num
  obtain ⟨U, hU, hcov, ho, hmass⟩ := median_open_cover m H hα (by norm_num) hβ
    (half_lt_self (lt_min hβ hα)) hm hw hs hr hlocal hcut
  exact ⟨U, hU, hcov, ho, fun i x hx ↦ (hmass i x hx).le⟩

end HN
