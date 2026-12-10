import Submission.E101.Process.EncodeDistinct
import Submission.E101.Process.EncodeOpen

/-! # Global finite-list tests for the empirical law

For the sample, *all* live flags form an explicit finite set. Existence of
a list witness of size `n`, with no a priori bound on the flag locations,
is exactly the event that the global strip contains at least `n` wire names.
-/
namespace E101.Process
open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {gap c B : ℝ} (S : Restart.Sample gap c B)

/-- All live local flags after translation, before imposing an intercept test. -/
def sampleFlags (g : Cell) : Finset Flag :=
  univ.image (fun a : S.R × Role => (siteCell S a.1 - g, a.2))

@[simp] theorem mem_sampleFlags (g : Cell) (i : Flag) :
    i ∈ sampleFlags S g ↔ (rootCode S g).live i.1 = true := by
  rw [root_live_iff]; constructor
  · intro h
    obtain ⟨⟨r,_⟩,_,rfl⟩ := mem_image.1 h
    exact ⟨r,by dsimp; abel⟩
  · rintro ⟨r,hr⟩
    exact mem_image.2 ⟨(r,i.2),mem_univ _,Prod.ext (by dsimp; rw [hr]; abel) rfl⟩

theorem seenStripWires_sampleFlags (g : Cell) (M : ℝ) :
    seenStripWires S g M (sampleFlags S g) = stripWires S g M := by
  ext w
  refine ⟨fun h => (mem_filter.1 h).1,fun h => ?_⟩
  obtain ⟨i,hi,_⟩ := (mem_stripWires_iff_used S g M w).1 h
  exact mem_filter.2 ⟨h,i,(mem_sampleFlags S g i).2 ((root_live_iff_wire S g i).2 ⟨w,hi⟩),hi⟩

theorem root_hasListWitness_iff (g : Cell) (M : ℝ) (n : ℕ) :
    HasListWitness (rootCode S g) M n ↔ n ≤ (stripWires S g M).card := by
  constructor
  · rintro ⟨l,rfl,w⟩; exact w.length_le_stripWires S
  · intro h
    rw [← seenStripWires_sampleFlags S g M, ← distinct_eq_card_seen] at h
    obtain ⟨l,_,len,w⟩ := (le_distinct_iff_listWitness ..).1 h
    exact ⟨l,len,w⟩

/-- Exact probability of the open event `HasListWitness`. -/
theorem rootLaw_hasListWitness (M : ℝ) (n : ℕ) :
    (rootLaw S : Measure Code).real {x | HasListWitness x M n} =
      rootMean S.L (fun g => if n ≤ (stripWires S g M).card then 1 else 0) := by
  rw [rootLaw_real_apply]
  congr 1; funext g
  simp only [Set.mem_ofPred_eq, root_hasListWitness_iff]

/-- Exact truncated layer sum for the global observable. Every term on the
left is the probability of an **open** event; the right is a mean over
actual names. This controls expectations, not just individual tails. -/
theorem rootLaw_sum_hasListWitness (M : ℝ) (N : ℕ) :
    ∑ k ∈ range N, (rootLaw S : Measure Code).real {x | HasListWitness x M (k+1)} =
      rootMean S.L (fun g => (min N (stripWires S g M).card : ℕ)) := by
  have count (a : ℕ) : ((range N).filter fun k => k+1 ≤ a).card = min N a := by
    have e : (range N).filter (fun k => k+1 ≤ a) = range (min N a) := by
      ext k; simp only [mem_filter, mem_range, lt_min_iff]; omega
    rw [e, card_range]
  simp_rw [rootLaw_hasListWitness, rootMean]
  rw [← sum_div, sum_comm]
  congr 1; apply sum_congr rfl; intro g _
  rw [sum_boole, count]

theorem rootLaw_sum_hasListWitness_le {M : ℝ} (hM : 0 ≤ M) (N : ℕ) :
    ∑ k ∈ range N, (rootLaw S : Measure Code).real {x | HasListWitness x M (k+1)} ≤ B*(M+1) := by
  rw [rootLaw_sum_hasListWitness]
  exact (rootMean_mono (fun g _ => (Nat.cast_le.mpr (min_le_right N (stripWires S g M).card) :
    ((min N (stripWires S g M).card : ℕ) : ℝ) ≤ (stripWires S g M).card))).trans (rootMean_stripWires_le S hM)

/-- Global open-event tail bound for any positive threshold. -/
theorem rootLaw_hasListWitness_le {M : ℝ} (hM : 0 ≤ M) {n : ℕ} (hn : 0 < n) :
    (rootLaw S : Measure Code).real {x | HasListWitness x M n} ≤ B*(M+1) / n := by
  rw [rootLaw_hasListWitness, le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  calc
    _ = rootMean S.L (fun g => (if n ≤ (stripWires S g M).card then 1 else 0) * (n:ℝ)) := by
      unfold rootMean; rw [← sum_mul]; ring
    _ ≤ rootMean S.L (fun g => ((stripWires S g M).card : ℝ)) := by
      apply rootMean_mono; intro g _
      split_ifs with h
      · rw [one_mul]; exact_mod_cast h
      · simp
    _ ≤ _ := rootMean_stripWires_le S hM

end
end E101.Process
