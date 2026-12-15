import FormalConjecturesUtil

/-!
# From approximations on a mesh to subsequential limits

Each selected mesh point contributes a disjoint half-open interval to a bounded
neighborhood of a tail of the sequence. Continuity from above preserves the
lower bound on volume as the tails recede and the errors tend to zero.
-/

open Filter MeasureTheory
open scoped Topology

namespace Erdos5

private lemma mesh_volume {b : ℝ} (hb : 0 < b) (S : Finset ℕ) :
    volume (⋃ h ∈ S, Set.Ico (h / b) (h.succ / b)) =
      ENNReal.ofReal S.card * ENNReal.ofReal (1 / b) := by
  have hm : Monotone (fun h : ℕ => h / b) := by
    intro i j hij
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hb.le
  have hdisj : (S : Set ℕ).PairwiseDisjoint (fun h => Set.Ico (h / b) (h.succ / b)) :=
    hm.pairwise_disjoint_on_Ico_succ.pairwiseDisjoint _
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
  simp only [Real.volume_Ico, Nat.cast_succ, div_sub_div_same, add_sub_cancel_left,
    Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]

private lemma mesh_cell {h K t : ℕ} {a x y r : ℝ}
    (ha : 0 < a) (ht : 1 ≤ t) (hh : h ≤ K * t) (hy : |y - h / (a*t)| ≤ r)
    (hx : x ∈ Set.Ico (h / (a*t)) (h.succ / (a*t))) :
    x ∈ Set.Icc 0 (((K : ℝ) + 1) / a) ∧ x ∈ Metric.closedBall y (r + 1 / (a*t)) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 := zero_lt_one.trans_le ht'
  obtain ⟨hlo, hhi⟩ := hx
  constructor
  · refine ⟨(by positivity : 0 ≤ (h : ℝ) / (a*t)).trans hlo, hhi.le.trans ?_⟩
    calc
      _ ≤ ((K + 1 : ℝ) * t) / (a * t) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos ha ht0).le
        rw [Nat.cast_succ, add_mul, one_mul]
        exact add_le_add (by exact_mod_cast hh) ht'
      _ = _ := mul_div_mul_right _ _ ht0.ne'
  · rw [Metric.mem_closedBall', Real.dist_eq]
    refine (abs_sub_le _ _ _).trans (add_le_add hy ?_)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo), sub_le_iff_le_add',
      ← add_div, ← Nat.cast_succ]
    exact hhi.le

/-- A positive density of mesh points approximated by the tails of `f` gives a
lower bound on the Lebesgue measure of its set of subsequential limits. -/
theorem mesh_limits {f e : ℕ → ℝ} {d a : ℝ} {K : ℕ}
    (ha : 0 < a) (hd : 0 < d) (he : Tendsto e atTop (𝓝 0))
    (hmesh : ∀ᶠ t : ℕ in atTop, ∃ S : Finset ℕ, d * t ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, h ≤ K*t ∧ ∃ n : ℕ, t ≤ n ∧ |f n - h / (a*t)| ≤ e t) :
    ENNReal.ofReal (d/a) ≤ volume {C : ℝ | ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => f (n i)) atTop (𝓝 C)} := by
  let r (t : ℕ) := e t + 1 / (a*t)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hw : Tendsto (fun t : ℕ => 1 / (a*t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    simpa only [add_zero] using he.add hw
  let T (N : ℕ) := Set.Icc 0 (((K : ℝ) + 1) / a) ∩
    ⋃ t ≥ N, ⋃ n ≥ t, Metric.closedBall (f n) (r t)
  have hanti : Antitone T := by
    intro N M hNM
    exact Set.inter_subset_inter_right _ (Set.iUnion₂_mono' fun t hMt =>
      ⟨t, hNM.trans hMt, Set.Subset.rfl⟩)
  have hmeas (N : ℕ) : MeasurableSet (T N) :=
    measurableSet_Icc.inter (.iUnion fun _ => .iUnion fun _ =>
      .iUnion fun _ => .iUnion fun _ => measurableSet_closedBall)
  have hfin : volume (T 0) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left measure_Icc_lt_top.ne
  refine le_trans ?_ (measure_mono (s := ⋂ N, T N) ?_)
  · rw [hanti.measure_iInter (fun N => (hmeas N).nullMeasurableSet) ⟨0, hfin⟩]
    refine le_iInf fun N => ?_
    obtain ⟨t, ⟨S, hS, hpoints⟩, ht, hNt⟩ :=
      (hmesh.and ((eventually_ge_atTop 1).and (eventually_ge_atTop N))).exists
    have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
    calc
      ENNReal.ofReal (d/a) = ENNReal.ofReal (d*t) * ENNReal.ofReal (1 / (a*t)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hd.le ht'.le), mul_one_div,
          mul_div_mul_right _ _ ht'.ne']
      _ ≤ ENNReal.ofReal S.card * ENNReal.ofReal (1 / (a*t)) := by gcongr
      _ = _ := (mesh_volume (mul_pos ha ht') S).symm
      _ ≤ _ := by
        apply measure_mono
        refine Set.iUnion₂_subset fun h hh x hx => ?_
        obtain ⟨hhK, n, hn, happrox⟩ := hpoints h hh
        obtain ⟨hxI, hxB⟩ := mesh_cell ha ht hhK happrox hx
        exact ⟨hxI, Set.mem_iUnion₂.mpr ⟨t, hNt, Set.mem_iUnion₂.mpr ⟨n, hn, hxB⟩⟩⟩
  · intro C hC
    apply MapClusterPt.tendsto_subseq (x := C) (u := f)
    refine Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr fun ε hε =>
      frequently_atTop.mpr fun N => ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hr.eventually_lt_const hε)
    obtain ⟨t, ht, hCt⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hC (max N M)).2
    obtain ⟨n, hn, hCn⟩ := Set.mem_iUnion₂.mp hCt
    obtain ⟨hNt, hMt⟩ := max_le_iff.mp ht
    exact ⟨n, hNt.trans hn, Metric.mem_ball.mpr <|
      (Metric.mem_closedBall'.mp hCn).trans_lt (hM t hMt)⟩

end Erdos5
