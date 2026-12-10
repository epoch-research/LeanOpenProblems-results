import Mathlib

/-! A common fixed point for commuting continuous linear maps preserving a nonempty
compact convex set. No normability, local compactness or countability of the space
or of the index family is required. -/

namespace HNSix.InvariantLaw
open Set Filter Function
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- The Cesàro orbit averages and the orbit endpoints both converge along the same
ultrafilter refining `atTop`. Their telescoping identity gives a fixed point. -/
private theorem fixed_one {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hne : K.Nonempty) (T : E →L[ℝ] E) (hm : MapsTo T K K) :
    ∃ y ∈ K, T y = y := by
  classical
  obtain ⟨x, hx⟩ := hne
  let v (n : ℕ) := T^[n] x
  have hvK (n : ℕ) : v n ∈ K := hm.iterate n hx
  have hstep (j : ℕ) : T (v j) = v (j+1) := (iterate_succ_apply' _ j x).symm
  let w (n : ℕ) := 1 / ((n : ℝ) + 1)
  let b (n : ℕ) := w n • ∑ j ∈ Finset.range (n+1), v j
  have hbK (n : ℕ) : b n ∈ K := by
    simpa [b, w, Finset.centerMass, one_div] using
      hv.centerMass_mem (t := Finset.range (n+1)) (w := fun _ => (1 : ℝ))
        (z := v) (by simp) (by simp; positivity) (fun j _ => hvK j)
  have htel (n : ℕ) : T (b n) - b n = w n • (v (n+1) - x) := by
    simp only [b, map_smul, map_sum, hstep, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_range_sub v]
    rfl
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hlim (u : ℕ → E) (hu : ∀ n, u n ∈ K) : ∃ y ∈ K, Tendsto u F (𝓝 y) := by
    apply hc.ultrafilter_le_nhds' (F.map u)
    exact Ultrafilter.mem_map.mpr (Eventually.of_forall hu)
  obtain ⟨y, hy, hb⟩ := hlim b hbK
  obtain ⟨z, _, hz⟩ := hlim (fun n => v (n+1)) (fun n => hvK _)
  have hw : Tendsto w F (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hzero : Tendsto (fun n => T (b n) - b n) F (𝓝 0) := by
    simp_rw [htel]
    simpa using hw.smul (hz.sub (tendsto_const_nhds (x := x)))
  exact ⟨y, hy, sub_eq_zero.mp (tendsto_nhds_unique ((T.continuous.tendsto y |>.comp hb).sub hb) hzero)⟩

/-- Markov–Kakutani for linear maps, in the form required for averaging states. -/
theorem common_fixed {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hne : K.Nonempty) {I : Type*} (T : I → E →L[ℝ] E)
    (hm : ∀ i, MapsTo (T i) K K) (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ x ∈ K, ∀ i, T i x = x := by
  classical
  let A (i : I) := {x : E | T i x = x}
  have hcl (i : I) : IsClosed (A i) := isClosed_eq (T i).continuous continuous_id
  have hcv (i : I) : Convex ℝ (A i) := by
    intro x hx y hy a b _ _ _
    change T i (a • x + b • y) = _
    simp only [map_add, map_smul, show T i x = x from hx, show T i y = y from hy]
  suffices h : (K ∩ ⋂ i, A i).Nonempty by
    obtain ⟨x, hx, hfix⟩ := h
    exact ⟨x, hx, fun i => (mem_iInter.mp hfix i : x ∈ A i)⟩
  apply hc.inter_iInter_nonempty A hcl
  intro J
  induction J using Finset.induction_on with
  | empty => simpa using hne
  | insert i J _ ih =>
    let D := K ∩ ⋂ j ∈ J, A j
    have hD : MapsTo (T i) D D := by
      intro x hx
      refine ⟨hm i hx.1, mem_iInter₂.mpr fun j hj => ?_⟩
      change T j (T i x) = T i x
      rw [hcomm j i x, show T j x = x from mem_iInter₂.mp hx.2 j hj]
    obtain ⟨y, hy, hiy⟩ := fixed_one (hc.inter_right (isClosed_biInter fun j _ => hcl j))
      (hv.inter (convex_iInter₂ fun j _ => hcv j)) ih (T i) hD
    refine ⟨y, hy.1, mem_iInter₂.mpr fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hiy
    · exact mem_iInter₂.mp hy.2 j hj

end HNSix.InvariantLaw
