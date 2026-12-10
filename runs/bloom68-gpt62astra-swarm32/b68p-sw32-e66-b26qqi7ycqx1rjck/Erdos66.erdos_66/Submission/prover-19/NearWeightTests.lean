import Submission.NearRows
import Submission.FiberSpanScratch
import Submission.NearBudget

/-! # Sparse tests for the ordered near weight matrix

The DP queries exactly the pairs of candidate vertices. The key of each such vertex is
realized, so its physical fibre (not just a formal box of digits) is what the DP counts.
One stage signature determines all entries of `W` simultaneously, including loops.
-/

namespace Erdos66.NearRows

open Finset Roll DigitDP

/-- The candidate vertices are exactly the *realized* keys of the two near stages.
At `k = 0` these two stages coincide. -/
theorem mem_V_iff_realized_stage {c : Chart} {k : ℕ} {u : Key} :
    u ∈ V c k ↔ c.realized u ∧ (u.i = k ∨ u.i = k - 1) := by
  constructor
  · intro hu
    obtain ⟨a, _, _, ha⟩ := mem_V.mp hu
    obtain ⟨hlo, hhi⟩ := mem_V_stage hu
    exact ⟨⟨a, ha⟩, by omega⟩
  · rintro ⟨⟨a, ha⟩, hi⟩
    obtain ⟨hlo, hhi⟩ := key_place ha
    exact mem_V.mpr ⟨a, (c.strictMono_place.monotone (show k - 1 ≤ u.i by omega)).trans hlo,
      hhi.trans_le (c.strictMono_place.monotone (show u.i + 1 ≤ k + 1 by omega)), ha⟩

/-- An ordered query index for a whole stage, independent of the target. -/
abbrev VPair (c : Chart) (k : ℕ) := ↥(V c k) × ↥(V c k)

abbrev pairLeft {c : Chart} {k : ℕ} (p : VPair c k) : Key := p.1.val
abbrev pairRight {c : Chart} {k : ℕ} (p : VPair c k) : Key := p.2.val

noncomputable abbrev pairSlot (c : Chart) (k j : ℕ) : DigitDP.Slot (VPair c k) :=
  c.dpSlot pairLeft pairRight j

/-- The stage premise for a single common-active code on all the queries. -/
theorem pair_stages {c : Chart} {k : ℕ} (p : VPair c k) :
    ((pairLeft p).i = k ∨ (pairLeft p).i = k - 1) ∧
      ((pairRight p).i = k ∨ (pairRight p).i = k - 1) :=
  ⟨(mem_V_iff_realized_stage.mp p.1.property).2, (mem_V_iff_realized_stage.mp p.2.property).2⟩

/-- On the candidate support the near row is the `0 → 0` DP kernel of the full stage
slot list. No lower bound on the target is needed for this identification. -/
theorem W_eq_ways {c : Chart} {k n : ℕ} (hn : n < c.place (k + 1)) (p : VPair c k) :
    W c k n (pairLeft p) (pairRight p) = ways (Chart.slotList (pairSlot c k) k) n p 0 0 := by
  calc
    _ = ChartRows.Mask.edge c.key (antidiagonal n) (pairLeft p) (pairRight p) :=
      W_eq_full p.1.property p.2.property n
    _ = c.fullWeight n (pairLeft p) (pairRight p) := by
      apply congrArg Finset.card
      ext ab
      simp only [mem_filter]
    _ = ways (c.dpSpan pairLeft pairRight 0 (k + 1)) n p 0 0 :=
      c.fullWeight_eq_ways pairLeft pairRight p hn
        (Nat.lt_succ_of_le (mem_V_stage p.1.property).2)
        (Nat.lt_succ_of_le (mem_V_stage p.2.property).2)
        (mem_V_iff_realized_stage.mp p.1.property).1 (mem_V_iff_realized_stage.mp p.2.property).1
    _ = _ := by rw [c.dpSpan_zero_eq_map_range]; rfl

/-- Extract actual test targets from any integer stage encoder. This version accepts a
cardinality budget directly, including one obtained by summing local code costs. -/
theorem weight_tests_of_code (c : Chart) (k : ℕ) {B : ℕ} (E : ℕ → Fin B)
    (hE : ∀ {n m}, E n = E m → ∀ p : VPair c k,
      ways (Chart.slotList (pairSlot c k) k) n p 0 0 = ways (Chart.slotList (pairSlot c k) k) m p 0 0) :
    ∃ T ⊆ Ico (c.place k) (c.place (k + 1)), #T ≤ B ∧
      ∀ n ∈ Ico (c.place k) (c.place (k + 1)), ∃ m ∈ T,
        ∀ u ∈ V c k, ∀ v ∈ V c k, W c k m u v = W c k n u v := by
  let N := Ico (c.place k) (c.place (k + 1))
  let M (n : ℕ) (p : VPair c k) := W c k n (pairLeft p) (pairRight p)
  obtain ⟨T, hsub, hcard, hrep⟩ := sparse_test_set N E M (by
    intro n hn m hm he
    funext p
    exact (W_eq_ways (mem_Ico.mp hn).2 p).trans
      ((hE he p).trans (W_eq_ways (mem_Ico.mp hm).2 p).symm))
  refine ⟨T, hsub, hcard, ?_⟩
  intro n hn
  obtain ⟨m, hm, he⟩ := hrep n hn
  exact ⟨m, hm, fun u hu v hv => congrFun he ((⟨u, hu⟩, ⟨v, hv⟩) : VPair c k)⟩

/-- Test every near weight matrix using representatives from the target window. The code
budget is assumed only at common-active slots, with one code there for *all* ordered
candidate pairs. No local compression is assumed at any passive or mismatched slot. -/
theorem sparse_weight_tests (c : Chart) (k : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hcode : ∀ j < k + 1, j ∈ c.shared k → ∃ D : Code (pairSlot c k j),
      Real.log D.size ≤ η * Real.log (c.slot j).r) :
    ∃ T ⊆ Ico (c.place k) (c.place (k + 1)), (#T : ℝ) ≤ Real.exp (c.stageCost k η) ∧
      ∀ n ∈ Ico (c.place k) (c.place (k + 1)), ∃ m ∈ T,
        ∀ u ∈ V c k, ∀ v ∈ V c k, W c k m u v = W c k n u v := by
  obtain ⟨B, hB, hlog, E, hE⟩ := c.stage_codes k (fun _ : VPair c k => True) η hη
    (pairSlot c k) (fun _ _ => rfl) (fun j hj hshared => by
      obtain ⟨D, hD⟩ := hcode j hj hshared
      exact ⟨D.rekey Subtype.val, hD⟩)
  obtain ⟨T, hsub, hcard, hrep⟩ := weight_tests_of_code c k E (fun he p => hE he p trivial 0 0)
  refine ⟨T, hsub, (show (#T : ℝ) ≤ B by exact_mod_cast hcard).trans ?_, hrep⟩
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hB)).mp hlog

end Erdos66.NearRows
