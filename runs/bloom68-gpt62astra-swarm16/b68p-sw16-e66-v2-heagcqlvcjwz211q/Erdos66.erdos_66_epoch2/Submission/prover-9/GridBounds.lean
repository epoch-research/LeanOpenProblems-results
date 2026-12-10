import Submission.WorldGridMass
import Submission.WorldPeriodBounds

/-! # Scalar period bounds from the actual two-era grid

The low coordinate reads the scalar port below the common lower cut, and the high
coordinate reads the field digit using the high prefix width. Consequently a mark
at a common slot reads precisely the two digits used by the scalar table.
-/
namespace Erdos66.WorldPeriod
open Finset WorldGrid SyncedCarry SyncedCarry.Cell SyncedCarry.Marked
noncomputable section

/-- Sum of unmarked defects on precisely the shared slots. -/
abbrev gridError (G : World) (i k : ℕ) (err : ℕ → ℝ) : ℝ :=
  ∑ j ∈ G.activeSlots i ∩ G.activeSlots k, (err j + 32 * ((G.D j).t : ℝ) / G.p (j / 2))

/-- Sum of single-slot heavy bounds before the period amplification. -/
abbrev gridCharge (G : World) (i k : ℕ) (η : ℕ → ℝ) : ℝ :=
  ∑ j ∈ G.activeSlots i ∩ G.activeSlots k, 2 * η j * (1 + (G.D j).t / (G.p (j / 2) : ℝ))

section Grid
variable {G : World} (B : Span G) (n : ℕ) {err η : ℕ → ℝ}
    (good : ∀ j ∈ Ico B.l B.h, (G.D j).Good (err j) (η j))

private lemma prepared_word (a d : ℕ) :
    cells (List.range' a d) (B.prep n good) = WorldDigits.word (B.slot n) a d := by
  simp only [cells, WorldDigits.word, B.prep_d]

/-- The prepared grid is aligned whenever its upper cut gives the scalar table period.
For the enclosing span this period equality is `Span.enclosing_period`. -/
theorem aligned_of_span (hq : G.P B.h = q G B.i B.k) :
    Aligned G B.i B.k n (List.range' 0 (2 * B.l)) (B.prep n good) := by
  have hc : cells (List.range' 0 (2 * B.l)) (B.prep n good) = B.cells n :=
    prepared_word B n good 0 _
  obtain ⟨hl, hh⟩ := B.sizes n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hc, Marked.period, hl, hh, hq]
  · rw [hc, Marked.target, hl, B.target, hq]
  · intro u hu
    rw [hc, hl]
    exact B.left_iff n u (hu.trans_eq hq.symm)
  · intro u hu
    rw [hc, hl]
    exact B.right_iff n u (hu.trans_eq hq.symm)
  · rw [B.prod_prep_norm, ← hq]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (G.radix.width_pos 0 B.h).ne')

/-- Extracting this cell after splitting *any* integer gives its literal world port
and its literal field digit, even if the integer is outside the first period. -/
private lemma extract_slot {j : ℕ} (hj : j ∈ Ico B.l B.h) (u : ℕ) :
    extract (WorldDigits.word (B.slot n) 0 j) (B.slot n j)
      (splitAxis (lowSize (B.cells n)) u) = (G.port u j, G.digit u j) := by
  obtain ⟨hl, hh⟩ := mem_Ico.mp hj
  obtain ⟨hlo, hhi⟩ := B.prefix_sizes n hl hh.le
  have hp : j / 2 < B.l := by have := B.close; omega
  have hr : (B.slot n j).r = G.p (j / 2) := (B.slot_radices n j).1
  have hs : (B.slot n j).s = G.p j ^ 2 := (B.slot_radices n j).2.trans (if_pos hj)
  rw [extract, (B.sizes n).1, hlo, hr, hs]
  change (G.port (u % G.P B.l) j,
    u / G.P B.l / highSize (WorldDigits.word (B.slot n) 0 j) % (G.p j ^ 2)) = _
  rw [WorldDigits.port_mod G hp, Nat.div_div_eq_div_mul, hhi]
  rfl

/-- A common slot is the actual doubly active layer at the indicated prefix/suffix. -/
theorem anchor_of_span {j : ℕ} (hj : j ∈ G.activeSlots B.i ∩ G.activeSlots B.k) :
    Anchor G n j (B.prep n good) (List.range' 0 j)
      (List.range' (j + 1) (2 * B.l - (j + 1))) (err j) (η j) := by
  obtain ⟨hi, hk⟩ := mem_inter.mp hj
  have h := B.incL hi
  have hlt := (mem_Ico.mp h).2.trans_le B.close
  refine ⟨good j h, ?_, ?_⟩
  · simp only [Span.prep, dif_pos h, Span.active, hi, hk, decide_true]
  · intro u
    rw [B.indices_split hlt, prepared_word B n good 0 j, B.prep_d,
      prepared_word B n good 0 (2 * B.l)]
    exact extract_slot B n h u

include good

/-- Joint bounds on a grid whose upper cut gives the era-pair period. -/
theorem bounds_of_span (hq : G.P B.h = q G B.i B.k) (hΔ : gridError G B.i B.k err ≤ 1) :
    |(∑ u ∈ range (q G B.i B.k), full G B.i B.k n u) - q G B.i B.k| ≤
        (2 * gridError G B.i B.k err) * q G B.i B.k ∧
    (∑ u ∈ range (q G B.i B.k), rare G B.i B.k n u) ≤
        gridCharge G B.i B.k η * Real.exp (gridError G B.i B.k err) * q G B.i B.k := by
  have A := aligned_of_span B n good hq
  have hsum : ((List.range' 0 (2 * B.l)).map (B.slotError err)).sum = gridError G B.i B.k err :=
    B.sum_slotError err
  have cert (j : ℕ) (_ : j ∈ List.range' 0 (2 * B.l)) := B.prep_certified n good j
  rw [← hsum] at hΔ ⊢
  refine ⟨full_sum_close A (B.slotError err) cert hΔ, rare_sum_le A (B.slotError err) err η cert ?_⟩
  intro j hj
  have hlt := (mem_Ico.mp (B.incL (mem_inter.mp hj).1)).2.trans_le B.close
  exact ⟨_, _, (B.indices_split hlt).symm, anchor_of_span B n good hj⟩

end Grid

/-- A single enclosure inequality puts the ports below both operands' own cuts. -/
lemma portsBelow_of_span (G : World) (i k : ℕ)
    (hc : max (G.hi i) (G.hi k) ≤ 2 * min (G.lo i) (G.lo k)) :
    PortsBelow G i ∧ PortsBelow G k := by
  constructor <;> intro j hj <;> have := (mem_Ico.mp hj).2 <;> omega

/-- Full and rare scalar period bounds for the enclosing span of eras `i` and `k`.
No positional, normalization, or marked-slot compatibility inputs are required. -/
theorem grid_bounds (G : World) (i k n : ℕ) {err η : ℕ → ℝ}
    (hc : max (G.hi i) (G.hi k) ≤ 2 * min (G.lo i) (G.lo k))
    (good : ∀ j ∈ Ico (min (G.lo i) (G.lo k)) (max (G.hi i) (G.hi k)),
      (G.D j).Good (err j) (η j)) (hΔ : gridError G i k err ≤ 1) :
    |(∑ u ∈ range (q G i k), full G i k n u) - q G i k| ≤ (2 * gridError G i k err) * q G i k ∧
    (∑ u ∈ range (q G i k), rare G i k n u) ≤ gridCharge G i k η * Real.exp (gridError G i k err) * q G i k :=
  bounds_of_span (Span.enclosing G i k hc) n good (Span.enclosing_period i k hc) hΔ

end
end Erdos66.WorldPeriod
