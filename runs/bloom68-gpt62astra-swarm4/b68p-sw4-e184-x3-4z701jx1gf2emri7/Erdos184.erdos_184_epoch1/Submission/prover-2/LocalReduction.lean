import Submission.Blueprint
import Submission.Enrich
import Submission.Outer
import Submission.CoreExtraction
import Submission.LocalHeavy

/-!
# The conditional local rank reduction

Small tiles can be deferred in full. On larger tiles the CFS cut remainder
already meets the next rank's edge budget. For small initial core mass we
pay for the individual cores; otherwise the terminal rich-set and porter
certificates allow a charge to vertices removed from the recursive problem.
-/

namespace E184

set_option exponentiation.threshold 10000 in
/-- A sparse porter and a dense core-family solver suffice for the local input
of the outer rank induction. The constants depend only on the two solvers. -/
theorem rankLocalReduction_of_porter_dense : PorterSolver → DenseSolver → RankLocalReduction := by
  intro porter dense
  let K := Local.fee porter dense
  let A := 4*K
  have hA : dense.choose ≤ A := calc
    dense.choose ≤ dense.choose * (1 + 34^100) := Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ K := Nat.le_add_left ..
    _ ≤ A := Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨A, Enrich.rankCutoff, ?_⟩
  intro j hj v e hg hcap
  by_cases low : v.card ≤ rankScale j
  · exact ⟨v, e, 0, hg, le_rfl, (Local.card_graph hg).trans (Nat.mul_le_mul_right _ low), by simp, by simp⟩
  have hN : rankScale j ≤ v.card := (lt_of_not_ge low).le
  have hjpos := (by decide : 0 < Enrich.rankCutoff).trans_le hj
  have hNpos := (show 0 < rankScale j from Nat.two_pow_pos _).trans_le hN
  let q₀ := Enrich.rankStart j
  have hq₀ : 0 < q₀ := (by decide : 0 < 1000).trans_le (Enrich.rank_start_large hjpos)
  obtain ⟨hh, hbudget⟩ := Local.start_budget hj hN
  obtain ⟨cs₀, F₀, hsize, hk₀, hd, hcut⟩ := Local.extract hg hq₀ hh
  let S₀ := carriers cs₀
  have hcharge : 4*(e \ inner e cs₀).card ≤ rankScale j*v.card :=
    (Nat.mul_le_mul_left 4 hcut).trans (Local.cut_budget hjpos hNpos hcap)
  by_cases tiny : S₀.card * j^4 < v.card
  · -- Pay for the initial internal graphs, leaving precisely the original cut remainder.
    have hqN : q₀ ≤ v.card := le_of_not_gt (fun h => by
      change 0 < v.card/q₀ at hh
      simp [Nat.div_eq_of_lt h] at hh)
    have solved := Local.solve_inner dense hg F₀ hd hsize (Local.floor_cover hq₀ hqN) hbudget
    refine ⟨v, e \ inner e cs₀, dense.choose*S₀.card, fun {_ _} he => hg (Finset.mem_sdiff.mp he).1,
      le_rfl, by omega, ?_, ?_⟩
    · have hmass := (Nat.mul_le_mul_left S₀.card (Nat.pow_le_pow_right hjpos (by decide : 3 ≤ 4))).trans tiny.le
      simpa only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.mul_assoc] using
        Nat.mul_le_mul hA hmass
    · intro p hp
      rw [Nat.add_comm p]
      exact hasParts_of_sdiff (Local.inner_sub e cs₀) solved hp
  · -- Grow the cores before committing any edge to the quotient.
    have hstart : v.card ≤ S₀.card*j^4 := Nat.le_of_not_gt tiny
    obtain ⟨u, cs, T, hq, _⟩ := enrich_large_rank (N := v.card) le_rfl hj hN hstart F₀
    let q := Enrich.param q₀ u
    have hbig : (4*q^34)^10000 ≤ (carriers cs).card :=
      (Enrich.rank_param_le_mass hj hN hstart (T.clock le_rfl)).trans
        (Finset.card_le_card T.embeds.carriers_subset)
    have hk : cs.length ≤ q := by rw [← T.embeds.length_eq]; exact hk₀.trans (Enrich.le_param q₀ u)
    obtain ⟨w, f, hw, hpad, hsave, hf, lift⟩ :=
      Local.reduce_terminal porter dense hg T.family T.inner_subset hk hq hbig T.small
    have hs : (carriers cs).card ≤ 4*(v.card-w.card) := by omega
    refine ⟨w, f, K*(carriers cs).card, hw, by omega, ?_, ?_, lift⟩
    · apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
      calc 4*f.card ≤ 4*(e \ inner e cs₀).card := Nat.mul_le_mul_left 4 hf
           _ ≤ rankScale j*v.card := hcharge
           _ ≤ rankScale j*(4*w.card) := Nat.mul_le_mul_left _ hpad
           _ = _ := by ring
    · calc K*(carriers cs).card*j^3 ≤ (K*(4*(v.card-w.card)))*j^3 :=
             Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hs)
           _ = A*(v.card-w.card)*j^3 := by dsimp only [A]; ring
           _ ≤ _ := Nat.le_add_left ..

end E184
