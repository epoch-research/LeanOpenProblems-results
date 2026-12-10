import Submission.HNWork.GaussianDual

/-! # Finite observation on a predictable compact core

On a large compact subset of the graph of the determining function, finitely many
base evaluations, observed with positive tolerance, determine any fixed finite chart
forecast up to a prescribed error. We use the pairwise form, so no measurability of a
choice of rounded forecasts is needed.
-/

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
namespace HNWork.GD
open HNWork.Dual HNWork.GaussianTower

theorem Determined.compact_core {μ : Measure Y} [IsFiniteMeasure μ] (h : Determined μ)
    {b : ℝ≥0∞} (hb : 0 < b) : ∃ K : Set Y, IsCompact K ∧ InjOn P K ∧ μ Kᶜ < b := by
  obtain ⟨f, hf, hfx⟩ := h
  let A : Set Y := {x | f (P x) = x}
  have hA : MeasurableSet A := measurableSet_eq_fun (hf.comp continuous_P.measurable) measurable_id
  obtain ⟨K, hKA, hK, hbK⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) hb.ne'
  refine ⟨K, hK, fun x hx y hy e ↦ (hKA hx : f (P x) = x).symm.trans ((congrArg f e).trans (hKA hy)), ?_⟩
  convert hbK using 1
  apply measure_congr
  filter_upwards [hfx] with x hx
  exact propext ⟨fun hk ↦ ⟨hx, hk⟩, And.right⟩

/-- A uniform finite-observation forecast for the next `L` coarse chart positions. -/
theorem compact_core_forecast {K : Set Y} (hK : IsCompact K) (hp : InjOn P K)
    (L : ℕ) {τ : ℝ} (hτ : 0 < τ) : ∃ F : Finset B0, ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ K, ∀ y ∈ K, (∀ b ∈ F, dist ((P x).val b) ((P y).val b) ≤ δ) →
      ∀ j : Fin L, dist (chart (j.val+1) x) (chart (j.val+1) y) < τ := by
  classical
  let good : Set (Y × Y) := ⋂ j : Fin L, {p | dist (chart (j.val+1) p.1) (chart (j.val+1) p.2) < τ}
  have go : IsOpen good := isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) continuous_const
  let err (b : B0) (p : Y × Y) := dist ((P p.1).val b) ((P p.2).val b)
  have ec (b : B0) : Continuous (err b) :=
    ((continuous_eval b).comp (continuous_P.comp continuous_fst)).dist
    ((continuous_eval b).comp (continuous_P.comp continuous_snd))
  let U (i : Finset B0 × ℕ) := good ∪ ⋃ b ∈ i.1, {p | 1 / (i.2 + 1 : ℝ) < err b p}
  have mono : Monotone U := by
    rintro ⟨F,n⟩ ⟨G,m⟩ ⟨hF,hn⟩ p (hg | hu)
    · exact Or.inl hg
    · obtain ⟨b, hb, he⟩ := mem_iUnion₂.mp hu
      exact Or.inr (mem_iUnion₂.mpr ⟨b, hF hb, ((Nat.one_div_le_one_div (α := ℝ) hn).trans_lt (show _ < err b p from he))⟩)
  obtain ⟨⟨F,n⟩, hF⟩ := (hK.prod hK).elim_directed_cover U
    (fun i ↦ go.union (isOpen_biUnion fun b _ ↦ isOpen_lt continuous_const (ec b))) (by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      by_cases hxy : P x = P y
      · have e : x = y := hp hx hy hxy
        subst y
        exact mem_iUnion.mpr ⟨(∅,0), Or.inl (mem_iInter.mpr fun _ ↦ by simpa using hτ)⟩
      · obtain ⟨b,hb⟩ : ∃ b : B0, (P x).val b ≠ (P y).val b := by
          contrapose! hxy; exact Subtype.ext (funext hxy)
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hb)
        exact mem_iUnion.mpr ⟨({b},n), Or.inr (mem_iUnion₂.mpr ⟨b, by simp, hn⟩)⟩)
    mono.directed_le
  refine ⟨F, 1 / (n + 1 : ℝ), by positivity, fun x hx y hy hxy ↦ ?_⟩
  rcases hF (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩) with hg | he
  · simpa [good] using hg
  · obtain ⟨b,hb,h⟩ := mem_iUnion₂.mp he
    exact False.elim ((hxy b hb).not_gt h)

namespace PathCover

/-- Bad four-step blocks: the forecast is tested only at the start of the block. -/
def badBlocks (K : Set Y) (k : ℕ) (x : Y) : Finset (Fin k) := by
  classical exact Finset.univ.filter fun i ↦ V^[4*i.val] x ∉ K

@[simp] theorem mem_badBlocks {K : Set Y} {k : ℕ} {x : Y} {i : Fin k} :
    i ∈ badBlocks K k x ↔ V^[4*i.val] x ∉ K := by classical simp [badBlocks]

/-- Stationarity and Markov; no independence or ergodic decomposition is used. -/
theorem measure_many_bad {μ : Measure Y} (hV : MeasurePreserving V μ μ) {K : Set Y}
    (hK : MeasurableSet K) (D k : ℕ) (hk : 0 < k) :
    μ {x | k < D * (badBlocks K k x).card} ≤ D * μ Kᶜ := by
  classical
  let A (i : Fin k) := V^[4*i.val] ⁻¹' Kᶜ
  have Am (i : Fin k) : MeasurableSet (A i) := (hV.iterate _).measurable hK.compl
  have mass (i : Fin k) : μ (A i) = μ Kᶜ := (hV.iterate _).measure_preimage hK.compl.nullMeasurableSet
  let f (i : Fin k) := (A i).indicator (fun _ : Y ↦ (D : ℝ≥0∞))
  have fm (i : Fin k) : Measurable (f i) := measurable_const.indicator (Am i)
  have fs (x : Y) : ∑ i, f i x = (D * (badBlocks K k x).card : ℕ) := by
    simp only [f, Set.indicator_apply, Nat.cast_mul]
    rw [show ((badBlocks K k x).card : ℝ≥0∞) = ∑ i : Fin k, if x ∈ A i then 1 else 0 by
      rw [Finset.sum_boole]; congr 2; ext i; simp [A], Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hi : ∫⁻ x, ∑ i, f i x ∂μ = (k : ℝ≥0∞) * (D * μ Kᶜ) := by
    rw [lintegral_finsetSum _ fun i _ ↦ fm i]
    simp [f, lintegral_indicator (Am _), mass, nsmul_eq_mul]
  apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)).mp
  refine (mul_le_mul_right (measure_mono ?_) _).trans
    ((mul_meas_ge_le_lintegral (Finset.measurable_fun_sum _ fun i _ ↦ fm i) k).trans_eq hi)
  intro x hx
  change (k : ℝ≥0∞) ≤ ∑ i, f i x
  rw [fs]; exact_mod_cast (Nat.le_of_lt hx)

end PathCover
end HNWork.GD
