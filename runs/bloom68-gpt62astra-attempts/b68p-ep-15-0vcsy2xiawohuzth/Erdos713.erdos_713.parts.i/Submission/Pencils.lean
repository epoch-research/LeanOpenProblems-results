import Submission.Counterbase
import Submission.PencilsFinite

/-! # Extracting a closed, almost full Latin square from a near-critical F-free graph

`graph_to_latin` allows a one-sided edge assumption (`max 0 (1 - edgeRatio) → 0`).
`graph_to_latin_of_limit` uses convergence of the edge ratio to one instead.
The order may always be taken to be the integer square root, even for nonsquare orders.
See `graph_to_latin_finite` for the uniform finite version, with no limits in its proof.
-/

namespace E713
open Filter Topology Asymptotics Finset SimpleGraph
open scoped Classical

/-- Normalization by the real power `n^(3/2)`. -/
noncomputable def Pencils.edgeRatio {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  2*(G.edgeFinset.card : ℝ)/(n:ℝ)^(3/2:ℝ)

lemma Pencils.edgeRatio_sqrt {n : ℕ} (G : SimpleGraph (Fin n)) :
    Pencils.edgeRatio G = 2*(G.edgeFinset.card : ℝ)/((n:ℝ)*Real.sqrt n) := by
  rw [edgeRatio, show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- The three Latin conditions hold at *every* index, and the hole count is little-o
of the number of cells. At a finite initial segment we allow the empty table. -/
def GraphLatinOutput (n : ℕ → ℕ) : Prop :=
  ∃ (M : ℕ → ℕ) (T : ∀ i : ℕ, Fin (M i) → Fin (M i) → Option (Fin (M i))),
    M = (fun i => (n i).sqrt) ∧ Tendsto M atTop atTop ∧
    Tendsto (fun i => (M i : ℝ) / Real.sqrt (n i)) atTop (𝓝 1) ∧
    (∀ i, Pencils.Closed (T i)) ∧
    (fun i => (Pencils.holes (T i) : ℝ)) =o[atTop] (fun i => (M i : ℝ)^2)

open Pencils

theorem graph_to_latin (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (free : ∀ i, F.Free (G i))
    (edges : Tendsto (fun i => max 0 (1-edgeRatio (G i))) atTop (𝓝 0))
    (ex : Tendsto (fun i => (excess (G i) 1 : ℝ)/(n i:ℝ)^2) atTop (𝓝 0)) : GraphLatinOutput n := by
  classical
  let M (i) := (n i).sqrt
  have hm : Tendsto M atTop atTop := tendsto_atTop.mpr fun b =>
    (hn.eventually_ge_atTop (b*b)).mono fun _ h => Nat.le_sqrt.mpr h
  have hmR : Tendsto (fun i => (M i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hnR : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq : Tendsto (fun i => Real.sqrt (n i)) atTop atTop := Real.tendsto_sqrt_atTop.comp hnR
  have ratio : Tendsto (fun i => (M i : ℝ)/Real.sqrt (n i)) atTop (𝓝 1) := by
    have lo : Tendsto (fun i => 1-1/Real.sqrt (n i)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hq.const_div_atTop 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [hq.eventually_gt_atTop 0] with i hi
      change 0 < Real.sqrt (n i) at hi
      rw [one_sub_div hi.ne', div_le_div_iff_of_pos_right hi]
      linarith [(sqrtNat_bounds (n i)).2, (show (M i : ℝ) = (n i).sqrt by rfl)]
    · filter_upwards [hq.eventually_gt_atTop 0] with i hi
      exact (div_le_one hi).mpr (sqrtNat_bounds (n i)).1
  let err (i) := max 0 (1-edgeRatio (G i))
  let exc (i) := (excess (G i) 1 : ℝ)/(n i:ℝ)^2
  let rad (i) := max (2/(M i:ℝ)) (max (err i) (exc i))
  let t (i) := Real.sqrt (rad i)
  have tr : Tendsto t atTop (𝓝 0) := by
    simpa only [t, rad, err, exc, max_self, Real.sqrt_zero] using
      (((hmR.const_div_atTop 2).max (edges.max ex)).sqrt)
  let ok i (A : Fin (M i) → Fin (M i) → Option (Fin (M i))) :=
    Closed A ∧ (holes A : ℝ) ≤ 13000*t i*(M i:ℝ)^2
  have possible : ∀ᶠ i in atTop, ∃ A, ok i A := by
    filter_upwards [hmR.eventually_gt_atTop 0, hnR.eventually_gt_atTop 0,
      tr.eventually_le_const (by norm_num : (0:ℝ) < 1/1000)] with i mi ni ti
    change 0 < (M i : ℝ) at mi
    change 0 < (n i : ℝ) at ni
    have rpos : 0 < rad i := lt_of_lt_of_le (div_pos (by norm_num) mi) (le_max_left ..)
    have ts : (t i)^2 = rad i := Real.sq_sqrt rpos.le
    apply graph_to_latin_finite (G i) (free i) (Real.sqrt_pos.mpr rpos) ti
    · apply (div_le_iff₀ mi).mp
      rw [ts]; exact le_max_left ..
    · have b : 1-edgeRatio (G i) ≤ (t i)^2 := by
        rw [ts]; exact (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
      rw [edgeRatio_sqrt] at b
      have c : 1-(t i)^2 ≤ 2*((G i).edgeFinset.card:ℝ)/((n i:ℝ)*Real.sqrt (n i)) := by linarith
      simpa only [mul_assoc] using (le_div_iff₀ (mul_pos ni (Real.sqrt_pos.mpr ni))).mp c
    · apply (div_le_iff₀ (sq_pos_of_pos ni)).mp
      rw [ts]; exact (le_max_right (err i) (exc i)).trans (le_max_right ..)
  let T (i) : Fin (M i) → Fin (M i) → Option (Fin (M i)) :=
    if h : ∃ A, ok i A then h.choose else fun _ _ => none
  have closed (i) : Closed (T i) := by
    dsimp only [T]; split
    · rename_i h; exact h.choose_spec.1
    · exact ⟨by simp, by simp, by simp⟩
  have hb : ∀ᶠ i in atTop, (holes (T i) : ℝ) ≤ 13000*t i*(M i:ℝ)^2 :=
    possible.mono fun i h => by simpa only [T, dif_pos h] using h.choose_spec.2
  refine ⟨M, T, rfl, hm, ratio, closed, isLittleO_iff.mpr ?_⟩
  intro c hc
  filter_upwards [hb, tr.eventually_le_const (show 0 < c/13000 by positivity)] with i hi hti
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith : 13000*t i ≤ c) (sq_nonneg _))

/-- Equality-limit spelling of the edge hypothesis. -/
theorem graph_to_latin_of_limit (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (free : ∀ i, F.Free (G i))
    (edges : Tendsto (fun i => edgeRatio (G i)) atTop (𝓝 1))
    (ex : Tendsto (fun i => (excess (G i) 1 : ℝ)/(n i:ℝ)^2) atTop (𝓝 0)) : GraphLatinOutput n := by
  apply graph_to_latin n G hn free _ ex
  simpa using (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).sub edges)

end E713
