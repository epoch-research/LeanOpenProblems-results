import Submission.EG.SimFamilyCompose

/-! # Compression of a sparse shell with intercore edges

Use the two raw `HasCompression` budgets at the same fixed edge cap `m` in
every core.  The middle-degree cap is the *order of the current core*, not
a degree computed in the original shell. -/

namespace EG.SimFamily
open Cores

/-- Raw-budget specialization; `F` need not be the whole remainder and
`C` need not cover `S`. The bounds are uniform in the elimination order. -/
theorem compress_sparse (compress : HasCompression) {S : VSet} {E F : Edges} {C : Finset VSet}
    {h : ℝ} {s m D len : ℕ} (hg : On S E) (hc : Family S E h C) (g : Shell C S F)
    (hs : ∀ B ∈ C, B.card ≤ s) (hm : F.card ≤ m) (hD : 0 < D)
    (pairBudget : Route.Budget h s m D D 0 len) (proxyBudget : Route.Budget (3*h/4) s m D 1 (m / D) len) :
    ∃ T J, Compression C S F (inside E) (fun _ => (m:ℝ)/D+1)
      (fun B => 10*((D:ℝ)+B.card+(m:ℝ)/D+1)) (fun _ => h/2) T J := by
  apply compose g hc.disj (fun _ hb => (hc.interior_supplies hg hb).1)
  intro B hb L hL G ac card
  obtain ⟨onB, expB⟩ := hc.interior_supplies hg hb
  exact compress B L (inside E B) G h s m D B.card len (Finset.sdiff_disjoint.mono_left hL)
    (hs B hb) onB expB ac (card.trans hm) hD
    (fun _ _ => Finset.card_le_card (Finset.filter_subset ..)) pairBudget proxyBudget

/-- All-core specialization for dense-union cleanup. One may use *any* sparse
subset of the remainder, for instance just the interblock edges. No external
vertices are charged. The sum of the middle-degree charges is `S.card`, not
`C.card * S.card`. No supply outside individual interiors is spent. -/
theorem sparseIntercore (compress : HasCompression) {S : VSet} {E F : Edges} {C : Finset VSet}
    {h : ℝ} {s m D len : ℕ} (hg : On S E) (hc : Family S E h C) (allCores : support C = S)
    (hf : F ⊆ remainder E C) (hs : S.card ≤ s) (hm : F.card ≤ m) (hD : 0 < D)
    (pairBudget : Route.Budget h s m D D 0 len) (proxyBudget : Route.Budget (3*h/4) s m D 1 (m / D) len) :
    ∃ (T : VSet) (J : Edges), T ⊆ S ∧ On T J ∧ J.card ≤ F.card ∧
      (T.card : ℝ) ≤ C.card*((m:ℝ)/D+1) ∧ ∀ b : ℝ, Cover J b → ∃ U ⊆ interiors E C,
        (∀ B ∈ C, Expands (inside E B \ U) B (h/2)) ∧
        Cover (F ∪ U) (b + 10 * (S.card + C.card * ((D:ℝ)+(m:ℝ)/D+1))) := by
  obtain ⟨T, J, out⟩ := compress_sparse compress hg hc (Shell.of_subset_remainder hg hc hf)
    (fun B hb => (Finset.card_le_card (hc.sub B hb)).trans hs) hm hD pairBudget proxyBudget
  refine ⟨T, J, out.sub, out.graph, out.edges, ?_, ?_⟩
  · simpa only [allCores, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul] using out.order
  · intro b cov
    obtain ⟨U, hU, rem, cv⟩ := out.lift b cov
    refine ⟨U, hU, rem, ?_⟩
    have orderSum : (∑ B ∈ C, (B.card : ℝ)) = S.card := by
      exact_mod_cast hc.card_support.symm.trans (congrArg Finset.card allCores)
    have sumFee : (∑ B ∈ C, 10*((D:ℝ)+B.card+(m:ℝ)/D+1)) = 10 * (S.card + C.card * ((D:ℝ)+(m:ℝ)/D+1)) := by
      calc _ = 10 * (∑ B ∈ C, ((B.card:ℝ) + ((D:ℝ)+(m:ℝ)/D+1))) := by
                 rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
           _ = _ := by rw [Finset.sum_add_distrib, orderSum, Finset.sum_const, nsmul_eq_mul]
    simpa only [sumFee] using cv

end EG.SimFamily
