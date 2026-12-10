import Submission.Interfaces
import Submission.EarsThin
import Submission.EarsWeakBins

/-! # Pairing edges into short paths for the ring scheduler

* **Thin attachments.** Given `F`, `W` and `P : Finpartition W`, take
  `S := Thin.family F W` and `B := Thin.bins F P`. Labels are pairs of an
  outside vertex and a pair number. `S.nontriv`, `S.short`, `S.disjoint` and
  `Thin.occurrences_le` are the path inputs to `B.schedule`; `Thin.schedule`
  applies it with constant `D := F.maxDegree`. Coverage for crossing graphs
  is `Thin.initialSingles_le`, with the vertexwise version `Thin.singles_at`.
  `Thin.endpoint_le` bounds end load and `Thin.visits_le` bounds total load.
* **Weak edges.** `Weak.family F P H` pairs the edges from `y ∈ H` to low
  vertices separately in every endpoint cluster, and keeps individual low–low
  edges. Every unpaired high–low edge belongs to its own row's singleton set.
  `Weak.schedule` accepts any low-degree cutoff and `Weak.powerBounds` gives
  the estimates at the requested exponents. Only the number of parts and
  their total order matter here; no expansion or equal-order assumptions.

In both constructions `Bin P = P.parts × P.parts` (as finite types): the
existing orientation determines the ordered cluster pair, including on the
diagonal. `Family.card_add_singles_le_edges` counts even the missed edges
as additional singleton pieces. All paths and edges live in `F` itself.
If a partition was constructed with a caller-supplied `DecidableEq V`, pass
`Ears.forSchedule P` to obtain the partition type fixed by `RingPlan`; its
parts are unchanged (`Ears.forSchedule_parts`).
-/

open SimpleGraph Finset

noncomputable section
namespace EG184.Ears.Weak

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {W : Finset V} (P : SchedulePart W)

abbrev powerHigh (n : ℝ) := high F (n ^ (0.9 : ℝ))

abbrev powerBudget (n : ℝ) := budget P ⌊n ^ (0.9 : ℝ)⌋₊

open Classical in
/-- The complete power ledger for the *same* family and bins, with explicit
constants. `hD` is the last argument of `Schedule.Bins.schedule`. -/
structure PowerBounds [Fintype F.edgeSet] (hW : F.support ⊆ (W : Set V)) (n : ℝ) : Prop where
  high_le : ((powerHigh F n).card : ℝ) ≤ 2 * n ^ (0.36 : ℝ)
  highHigh_le : ((insideEdges F (powerHigh F n)).card : ℝ) ≤ 4 * n ^ (0.72 : ℝ)
  highLow_le : ((missed (family F P (powerHigh F n)).piece \ insideEdges F (powerHigh F n)).card : ℝ)
    ≤ 4 * n ^ (0.3601 : ℝ)
  singles_le : (Schedule.initialSingles (family F P (powerHigh F n)).piece : ℝ) ≤ 8 * n ^ (0.72 : ℝ)
  endpoints_le : ∀ v, (Schedule.endpointCount (family F P (powerHigh F n)).piece v : ℝ) ≤ n ^ (0.9 : ℝ)
  hD : ∀ a v, (bins F P (powerHigh F n) hW).occurrences a v ≤ powerBudget P n a
  sumD_le : ((∑ a, powerBudget P n a : ℕ) : ℝ) ≤ 5 * n
  pieces_le : Fintype.card (Label F P (powerHigh F n)) +
    Schedule.initialSingles (family F P (powerHigh F n)).piece ≤ F.edgeFinset.card

open Classical in
/-- For a partition of `univ` and `n = |V|`, `simp` discharges the support
and order conditions. Use the cardinality conclusion of the strong partition for `ht`.
The more general statement needs only `W` to contain the support of `F`. -/
theorem powerBounds [Fintype F.edgeSet] (hW : F.support ⊆ (W : Set V)) {n : ℝ}
    (hn : 1 ≤ n) (hsize : (W.card : ℝ) ≤ n) (hE : (F.edgeFinset.card : ℝ) ≤ n ^ (1.26 : ℝ))
    (ht : (P.parts.card : ℝ) ≤ 2 * n ^ (0.0001 : ℝ)) : PowerBounds F P hW n := by
  let H := powerHigh F n
  let d := ⌊n ^ (0.9 : ℝ)⌋₊
  have hn' := zero_lt_one.trans_le hn
  have hd (v : V) (hv : v ∉ H) : F.degree v ≤ d := low_degree F hv
  have hh : (H.card : ℝ) ≤ 2 * n ^ (0.36 : ℝ) := card_high_power F hn' (by convert! hE using 4)
  have hh₂ := high_square_bound hn' (Nat.cast_nonneg _) hh
  have hrows := high_rows_bound hn' (Nat.cast_nonneg _) hh ht
  refine ⟨hh, ?_, ?_, ?_, ?_, occurrences_le F P H hW hd, sum_budget_power P hn hsize ht,
    (family F P H).card_add_singles_le_edges⟩
  · calc
      _ ≤ (H.card : ℝ) ^ 2 := by exact_mod_cast insideEdges_le F H
      _ ≤ _ := hh₂
  · calc
      _ ≤ (H.card : ℝ) * P.parts.card := by exact_mod_cast missed_highLow_le F P H hW
      _ ≤ _ := hrows
  · calc
      _ ≤ (H.card : ℝ) ^ 2 + (H.card : ℝ) * P.parts.card := by exact_mod_cast initialSingles_le F P H hW
      _ ≤ 4 * n ^ (0.72 : ℝ) + 4 * n ^ (0.3601 : ℝ) := add_le_add hh₂ hrows
      _ ≤ 4 * n ^ (0.72 : ℝ) + 4 * n ^ (0.72 : ℝ) := by gcongr; norm_num
      _ = _ := by ring
  · intro v
    calc
      _ ≤ (d : ℝ) := by exact_mod_cast endpoint_le F P H hd v
      _ ≤ _ := Nat.floor_le (Real.rpow_nonneg hn'.le _)

end EG184.Ears.Weak
