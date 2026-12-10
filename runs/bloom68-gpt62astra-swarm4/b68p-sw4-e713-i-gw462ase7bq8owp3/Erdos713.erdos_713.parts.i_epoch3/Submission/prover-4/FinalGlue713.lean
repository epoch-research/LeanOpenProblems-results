import Submission.PeakTransfer713
import Submission.OneSidePeak713
import Submission.Peel713
import Submission.Book713Glue

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! At the missing orders `q = 3 * 2^j`, a dense five-fold core contradicts
freeness of the actual one-sided detector. Peak transfer compares this strict
gap with the dyadic lower bounds for the very same forbidden graph. -/
namespace Erdos713.FinalGlue713
open Filter SimpleGraph
open scoped Classical

/-- The only core input needed: one fixed host tolerance, only the missing
orders, and a non-induced copy of the full blowup. No lower degree bound,
C4-freeness assumption or equality `b = q^2` is needed. -/
def D9Core : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, ∀ j : ℕ, let q := 3 * 2^j;
    Q ≤ q → ∀ L : SimpleGraph (Fin (5*q^2)), Peel.D9.Free L →
      (1-δ)*25*(q : ℝ)^3 ≤ 2*(L.edgeFinset.card : ℝ) →
      ∃ b : ℕ, ∃ B : SimpleGraph (Fin b), Nonempty ((OneSide.blow B 5).Copy L) ∧
        b ≤ q^2 ∧ CodegUnique B ∧ (1-1/10^150)*(q : ℝ)^3 ≤ 2*(B.edgeFinset.card : ℝ)

/-- The disproof using just the near-peak peeling statement and `D9Core`. -/
theorem disproof (hNear : Peel.NearPeak OneSide.F) (hCore : D9Core) :
    ¬ PeakTransfer.Universal := by
  refine PeakTransfer.disproof_of_peak_gap OneSide.F OneSide.bipartite ?_ OneSide.peaked_orders ?_
  · -- The concrete detector and the transfer lemma use different adjacency deciders.
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using OneSide.two_edges
  obtain ⟨δ, hδ, Q, hbase⟩ := hCore
  obtain ⟨ε, hε, N, hpeel⟩ := hNear δ hδ
  refine ⟨ε, hε, ?_⟩
  have ht : Tendsto (fun j : ℕ => 3 * 2^j) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => show 2^j ≤ 3 * 2^j by omega)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  filter_upwards [ht.eventually_ge_atTop Q, ht.eventually_ge_atTop N,
    ht.eventually_ge_atTop (10^160)] with j hQ hN hlarge
  let q : ℕ := 3 * 2^j
  change ∀ G : SimpleGraph (Fin (5*q^2)), OneSide.F.Free G →
    2*(G.edgeFinset.card : ℝ) < (1-ε)*25*(q : ℝ)^3
  intro G hfree
  apply lt_of_not_ge
  intro hdense
  have horder : N ≤ Peel.order q := calc
    N ≤ q := hN
    _ ≤ q^2 := Nat.le_self_pow (by decide) q
    _ ≤ 5*q^2 := Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨L, hLG, hD9, hL⟩ := hpeel q horder G hfree (by linarith only [hdense])
  obtain ⟨b, B, ⟨f⟩, hb, hunique, hB⟩ := hbase j hQ L hD9 hL
  obtain ⟨g⟩ := BaseFinish713.near_core j hlarge B (by simpa only [Fintype.card_fin] using hb)
    hunique (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hB)
  exact hfree ⟨(Copy.ofLE L G hLG).comp (f.comp g)⟩

/-- The book theorem gives the stated minimum interface by forgetting C4-freeness
and restricting its all-orders quantifier to the missing orders. -/
theorem actual_core : D9Core := by
  obtain ⟨δ, hδ, Q, h⟩ := Peel.actual_dense_base
  refine ⟨δ, hδ, Q, ?_⟩
  intro j
  dsimp only
  intro hj L hfree he
  obtain ⟨b, B, f, hb, hu, _, hB⟩ := h _ hj L hfree he
  exact ⟨b, B, f, hb, hu, hB⟩

/-- With the checked book theorem, only near-peak peeling is needed. -/
theorem disproof_of_nearPeak (hNear : Peel.NearPeak OneSide.F) : ¬ PeakTransfer.Universal :=
  disproof hNear actual_core

end Erdos713.FinalGlue713
