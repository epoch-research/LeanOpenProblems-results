import Submission.EG.LongIteration
import Submission.EG.LongPowers

/-! # Long-path phase of the dense reduction (§3)

In one fringe graph, disjoint batches of even paths spend a positive fraction
of the current edges divided by the degree bound. Pinning is based first on
cumulative endpoint uses and finally on degrees in the small live graph.
The witnesses below use the original `Batch`, `Batches`, and `LongOut`.
-/
namespace EG
open Filter Long

/-- For large ambient order, extract the long-path batches from the boundary
between `X` and `Z`. Colour `i` is the connector colour absent from `X`.
Only `X ∪ Z` needs the order and degree hypotheses. -/
theorem long_phase : ∀ᶠ N : ℕ in atTop, ∀ (X Z U : Finset ℕ) (E : Edges ℕ)
    (col : ℕ → Fin 3) (i : Fin 3), (∀ x ∈ X, col x ≠ i) → X ⊆ U → Disjoint U Z →
    (X ∪ Z).card ≤ N → Between E X Z → MaxDeg E (X ∪ Z) (2 * pw N 995) →
    ∃ B Q F A, LongOut N E X Z U col B Q F A := by
  filter_upwards [Long.eventually_margins] with N hm
  intro X Z U E col i hcol hX hUZ hN hb hd
  have hxz := hUZ.mono_left hX
  obtain ⟨B,hs,hsmall⟩ := exists_state (pinCap N) hm.k_pos hm.K_pos hcol hX hUZ hN hb hd
  obtain ⟨Q,F,A,hc⟩ := cleanup hb hxz hs.sub (pinCap N)
  let V := live E X Z (pinCap N) B
  have hL : 0 < (len N : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) hm.k_pos)
  have he : E.card ≤ N^2 := (graph_card_le (on_between hb hxz)).trans (by
    rw [pow_two]; exact Nat.mul_le_mul hN hN)
  have he' : (E.card : ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast he
  have hcalls : (batchCalls B : ℝ) ≤ pw N 1555 := by
    apply (mul_le_mul_iff_left₀ hL).mp
    have hspent : batchCalls B * len N ≤ E.card := hs.count ▸ Finset.card_le_card hs.sub
    exact (show (batchCalls B : ℝ) * (len N : ℝ) ≤ E.card by exact_mod_cast hspent).trans
      (he'.trans hm.calls)
  have hsize : (V.card : ℝ) ≤ pw N 1460 := (Nat.cast_le.mpr hsmall).trans hm.size
  refine ⟨B,Q,F,A,hs.good,hc.union_eq,hc.dj1,hc.dj2,hc.pins,hc.frozen,hc.active,
    ?_,?_,hcalls.trans hm.relax,?_,fun x => (Nat.cast_le.mpr (hs.load x)).trans hm.cap,
    (Nat.cast_le.mpr hc.size).trans hsize,fun x hx => (Nat.cast_le.mpr (hc.cap x hx)).trans hm.cap⟩
  · apply (mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ).mpr hm.P_pos)).mp
    have hpin : (Q.card : ℝ) * (pinCap N : ℝ) ≤ 2*(batchCalls B : ℝ) + (V.card : ℝ) := by
      exact_mod_cast hc.pin_cost
    exact hpin.trans ((add_le_add (mul_le_mul_of_nonneg_left hcalls (by norm_num)) hsize).trans hm.pins)
  · have hn : 0 ≤ 16 * pw N 995 := by linarith only [hm.K_pos]
    have hlog := Real.log_nonneg (show 1 ≤ (V.card : ℝ)+1 by simp)
    have ha : (B.card : ℝ) + 16*pw N 995*Real.log ((V.card : ℝ)+1) ≤ _ := hs.account
    calc
      (B.card : ℝ) ≤ 16*pw N 995*Real.log ((E.card : ℝ)+1) := by linarith only [ha,mul_nonneg hn hlog]
      _ ≤ 16*pw N 995*Real.log ((N:ℝ)^2+1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith only [he'])) hn
      _ ≤ _ := hm.batches
  · intro b hB
    have hw : b.paths.length*len N ≤ N := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (hs.width b hB)
    apply (mul_le_mul_iff_left₀ hL).mp
    exact (show (b.paths.length : ℝ) * (len N : ℝ) ≤ (N : ℝ) by exact_mod_cast hw).trans hm.width

end EG
