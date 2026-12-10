import Mathlib

/-! # Elementary compact averaging on a cone

A commuting family of continuous `ℝ≥0`-linear endomorphisms preserving a nonempty
compact convex set has a common fixed point. This formulation applies to the cone
of finite measures: no subtraction, embedding in signed measures, or amenability
assumption is needed.
-/

open Set Filter Function
open scoped NNReal Topology BigOperators

namespace HNFormal.O0

section Average
variable {E : Type*} [AddCommMonoid E] [Module ℝ≥0 E]

/-- The average of `z 0, ..., z n` (the denominator is always positive). -/
noncomputable def cesaro (z : ℕ → E) (n : ℕ) : E :=
  (1 / ((n : ℝ≥0) + 1)) • ∑ i ∈ Finset.range (n + 1), z i

lemma cesaro_mem {s : Set E} (hs : Convex ℝ≥0 s) {z : ℕ → E} (hz : ∀ n, z n ∈ s)
    (n : ℕ) : cesaro z n ∈ s := by
  induction n with
  | zero => simpa [cesaro] using hz 0
  | succ n ih =>
    let d : ℝ≥0 := (n : ℝ≥0) + 1
    have hd : d ≠ 0 := by dsimp [d]; positivity
    have hd' : d + 1 ≠ 0 := by positivity
    have hab : d / (d + 1) + 1 / (d + 1) = 1 := by rw [← add_div, div_self hd']
    have hw : d / (d + 1) * (1 / d) = 1 / (d + 1) := by field_simp
    have h := hs ih (hz (n+1)) bot_le bot_le hab
    change (d / (d+1)) • ((1 / d) • _) + (1 / (d+1)) • z (n+1) ∈ s at h
    rw [smul_smul, hw, ← smul_add, ← Finset.sum_range_succ] at h
    simpa only [cesaro, Nat.cast_succ, d] using h

end Average

section Fixed
variable {E : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ≥0 E] [T2Space E]
variable {s : Set E}

/-- Krylov–Bogolyubov/Cesàro fixed point for a single continuous linear endomorphism.
We take a joint cluster point of the averages and the far endpoints. Multiplying
the endpoints by `1/(n+1)` sends their subnet to zero by continuity. -/
theorem exists_fixed_of_compact_convex (hc : IsCompact s) (hv : Convex ℝ≥0 s)
    (hne : s.Nonempty) (f : E →L[ℝ≥0] E) (hf : MapsTo f s s) : ∃ y ∈ s, f y = y := by
  obtain ⟨x, hx⟩ := hne
  let z (n : ℕ) := (f : E → E)^[n] x
  have hz (n : ℕ) : z n ∈ s := hf.iterate n hx
  have hstep (n : ℕ) : f (z n) = z (n+1) := (iterate_succ_apply' _ _ _).symm
  let c (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have telescope (n : ℕ) : f (cesaro z n) + c n • x = cesaro z n + c n • z (n+1) := by
    simp only [cesaro, map_smul, map_sum, hstep, c]
    rw [← smul_add, ← smul_add]
    congr 1
    calc
      (∑ i ∈ Finset.range (n+1), z (i+1)) + x = ∑ i ∈ Finset.range ((n+1)+1), z i :=
        (Finset.sum_range_succ' z _).symm
      _ = _ := Finset.sum_range_succ z _
  let pair (n : ℕ) := (cesaro z n, z (n+1))
  have hm : ∀ n, pair n ∈ s ×ˢ s := fun n ↦ ⟨cesaro_mem hv hz n, hz _⟩
  obtain ⟨p, hp, hcluster⟩ := (hc.prod hc).exists_mapClusterPt_of_frequently
    ((Eventually.of_forall hm : ∀ᶠ n in atTop, pair n ∈ s ×ˢ s).frequently)
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hA : Tendsto (cesaro z) U (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have hZ : Tendsto (fun n ↦ z (n+1)) U (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  have hC : Tendsto c U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hleft := ((f.continuous.tendsto p.1).comp hA).add
    (hC.smul (tendsto_const_nhds (x := x)))
  have hright := hA.add (hC.smul hZ)
  refine ⟨p.1, hp.1, ?_⟩
  simpa only [zero_smul, add_zero] using
    tendsto_nhds_unique_of_eventuallyEq hleft hright (Eventually.of_forall telescope)

omit [ContinuousAdd E] [ContinuousSMul ℝ≥0 E] [T2Space E] in
lemma convex_fixed (f : E →L[ℝ≥0] E) : Convex ℝ≥0 {x | f x = x} := by
  intro x hx y hy a b _ _ _
  change f x = x at hx
  change f y = y at hy
  change f (a • x + b • y) = _
  simp [hx, hy]

/-- Markov–Kakutani on a topological `ℝ≥0`-module. No countability of the
commuting family and no metrizability of the ambient topology are needed. -/
theorem exists_common_fixed_of_compact_convex {ι : Type*}
    (hc : IsCompact s) (hv : Convex ℝ≥0 s) (hne : s.Nonempty)
    (F : ι → E →L[ℝ≥0] E) (hm : ∀ i, MapsTo (F i) s s)
    (hcomm : ∀ i j, Function.Commute (F i) (F j)) : ∃ x ∈ s, ∀ i, F i x = x := by
  classical
  let t (i : ι) := {x | F i x = x}
  have ht (i : ι) : IsClosed (t i) := isClosed_eq (F i).continuous continuous_id
  have hfin (u : Finset ι) : (s ∩ ⋂ i ∈ u, t i).Nonempty := by
    induction u using Finset.induction_on with
    | empty => simpa using hne
    | @insert i u _ ih =>
      obtain ⟨x, hx, hix⟩ := exists_fixed_of_compact_convex
        (hc.inter_right (isClosed_biInter fun j _ ↦ ht j))
        (hv.inter (convex_iInter₂ fun j _ ↦ convex_fixed (F j))) ih (F i) (by
          intro x hx
          refine ⟨hm i hx.1, mem_iInter₂.mpr fun j hj ↦ ?_⟩
          have hjx : F j x = x := mem_iInter₂.mp hx.2 j hj
          exact (hcomm j i x).trans (congrArg (F i) hjx))
      refine ⟨x, hx.1, mem_iInter₂.mpr fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hix
      · exact mem_iInter₂.mp hx.2 j hj
  obtain ⟨x, hx, h⟩ := hc.inter_iInter_nonempty t ht hfin
  exact ⟨x, hx, fun i ↦ (mem_iInter.mp h i : x ∈ t i)⟩

end Fixed
end HNFormal.O0
