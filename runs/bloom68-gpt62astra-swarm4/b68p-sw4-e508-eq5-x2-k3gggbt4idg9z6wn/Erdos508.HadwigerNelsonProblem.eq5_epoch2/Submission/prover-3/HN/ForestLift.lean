import Submission.HN.Width
import Submission.HN.Median
import Submission.HN.Transition
import Submission.Cluster.Triangle

/-! The covering argument on one large triangle. -/
namespace HN
open HNCluster Metric Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable def plot (x : Triangle) : Plane :=
  ((8 * x.1 0 : ℝ) : ℂ) + ((8 * x.1 1 : ℝ) : ℂ) * Complex.I

theorem continuous_plot : Continuous plot := by
  have hc (i : Fin 3) : Continuous (fun x : Triangle ↦ x.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  unfold plot
  exact (Complex.continuous_ofReal.comp (continuous_const.mul (hc 0))).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul (hc 1))).mul continuous_const)

abbrev chartWindow := Set.range plot

theorem compact_chartWindow : IsCompact chartWindow := isCompact_range continuous_plot

private theorem misses_face (U : Set Triangle)
    (hs : ∀ x ∈ U, ∀ y ∈ U, dist (plot x) (plot y) ≤ 2) :
    ∃ i, ∀ x : Triangle, x ∈ U → 0 < x.1 i := by
  by_contra! h
  obtain ⟨x0,h0,e0⟩ := h 0
  obtain ⟨x1,h1,e1⟩ := h 1
  obtain ⟨x2,h2,e2⟩ := h 2
  have hr : (plot x2 - plot x0).re ≤ 2 := (Complex.re_le_norm _).trans
    (by simpa only [dist_eq_norm] using hs _ h2 _ h0)
  have hi : (plot x2 - plot x1).im ≤ 2 := (Complex.im_le_norm _).trans
    (by simpa only [dist_eq_norm] using hs _ h2 _ h1)
  simp [plot] at hr hi
  have he := x2.2.2
  rw [Fin.sum_univ_three] at he
  linarith

private theorem no_open_small (U : Ink → Set Triangle) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (hord : NoTriple U)
    (hs : ∀ i x, ∀ y ∈ connectedComponentIn (U i) x,
                  ∀ z ∈ connectedComponentIn (U i) x, dist (plot y) (plot z) ≤ 2) : False := by
  classical
  let : LocallyPathConnectedSpace Triangle := (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
  let F (U : Set Triangle) : Fin 3 := if h : ∃ i, ∀ x : Triangle, x ∈ U → 0 < x.1 i then h.choose else 0
  let f i x := F (connectedComponentIn (U i) x)
  have hf i y : ∀ x ∈ connectedComponentIn (U i) y, 0 < x.1 (f i y) := by
    have hh := misses_face _ (hs i y)
    dsimp only [f,F]
    rw [dif_pos hh]
    exact hh.choose_spec
  let A (l : Fin 3) := ⋃ i, ⋃ x ∈ {x : Triangle | f i x = l}, connectedComponentIn (U i) x
  have ho (l : Fin 3) : IsOpen (A l) := isOpen_iUnion fun i ↦ isOpen_iUnion fun x ↦ isOpen_iUnion
    fun _ ↦ (hU i).connectedComponentIn
  have hc (x : Triangle) : ∃ i, x ∈ A i := by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨f i x, mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨x,rfl,mem_connectedComponentIn hi⟩⟩⟩
  have hface l (x : Triangle) (hx : x ∈ A l) : 0 < x.1 l := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp hi
    exact hy ▸ hf i y x hyx
  obtain ⟨x,hx⟩ := triangle_three_open A ho hc hface
  have hex (l : Fin 3) : ∃ i y, f i y = l ∧ x ∈ connectedComponentIn (U i) y := by
    obtain ⟨i, h⟩ := mem_iUnion.mp (hx l)
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp h
    exact ⟨i,y,hy,hyx⟩
  choose i y hf' hy using hex
  have hing : Function.Injective i := by
    intro j k hjk
    have heq : connectedComponentIn (U (i k)) (y j) = connectedComponentIn (U (i k)) (y k) := by
      exact (connectedComponentIn_eq (hjk ▸ hy j)).trans (connectedComponentIn_eq (hy k)).symm
    have hfEq : f (i j) (y j) = f (i k) (y k) := by
      change F _ = F _
      rw [hjk, heq]
    exact (hf' j).symm.trans (hfEq.trans (hf' k))
  exact hord x (i 0) (i 1) (i 2) (hing.ne (by decide)) (hing.ne (by decide)) (hing.ne (by decide))
    ((connectedComponentIn_subset _ _) (hy 0)) ((connectedComponentIn_subset _ _) (hy 1))
    ((connectedComponentIn_subset _ _) (hy 2))

open Transition
/-- A compact triangle cannot carry locally forest-valued disk-overlap data at every sufficiently small radius if the uniformly bounded disk-energy and own-color hypotheses hold. -/
theorem no_forest_masks {c : Plane → Ink} {w : Ink → Plane → ℝ} {g : Finset Ink → Plane → ℝ} {M : ℝ}
    (hc : ∀ i, NullMeasurableSet (color c i) volume) (hind : ∀ i, Independent (color c i))
    (hf : MaskFamily w g) (hown : ∀ᵐ z ∂volume, w (c z) z = 1) (hM : 0 ≤ M)
    (hE : ChartEnergy g M chartWindow)
    (hloc : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : Triangle, ∃ F : SimpleGraph Ink,
      F.IsAcyclic ∧ ∀ᶠ y in 𝓝 x, diskGraph c w (plot y) r ≤ F) : False := by
  have hα : (0 : ℝ) < 1/20 := by norm_num
  have b := chart_protocol_masks hc hf hown hM hE hα
  let d := min (beta M (1 / 20)) (1 / 20) / 2
  have hd : 0 < d := half_pos (lt_min b.1 hα)
  have hw := Filter.eventually_all.mpr fun i ↦ (hind i).eventually_width_le_two (hc i) compact_chartWindow hd
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 :=
    (eventually_le_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr1, hf, hw⟩ := (hpos.and (hle.and (hloc.and hw))).exists
  have hp (x : Triangle) := b.2 (plot x) ⟨x,rfl⟩ r hr hr1
  obtain ⟨U,hU,hcov,hord,hmass⟩ := median_open_cover_twentieth
    (fun x : Triangle ↦ colorMass c (plot x) r) (fun x ↦ diskGraph c w (plot x) r) b.1
    (continuous_pi fun i ↦ (continuous_mass (color c i) r).comp continuous_plot)
    (fun x i ↦ colorMass_nonneg c (plot x) r i) (fun x ↦ total_colorMass hc (plot x) hr)
    (fun x ↦ (hp x).1) (local_spanning_tree_of_local_forest hf) (fun x ↦ (hp x).2)
  apply no_open_small U hU hcov hord
  intro i x y hy z hz
  let K := plot '' connectedComponentIn (U i) x
  have hK : K ⊆ chartWindow ∩ {z | d ≤ mass (color c i) z r} := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,rfl⟩,hmass i z ((connectedComponentIn_subset _ _) hz)⟩
  exact hw i K (isPreconnected_connectedComponentIn.image _ continuous_plot.continuousOn) hK
    _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
end HN
