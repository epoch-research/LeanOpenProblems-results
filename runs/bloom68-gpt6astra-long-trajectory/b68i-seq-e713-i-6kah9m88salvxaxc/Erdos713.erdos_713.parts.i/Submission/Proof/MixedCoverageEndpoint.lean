import Submission.Proof.MixedCoverageCriterion
import Submission.Proof.MixedCoverageLedgerAPI

/-! Public finite mixed-coverage endpoint. The order is the ORIGINAL carrier,
including isolates. T has neither a degree-floor nor a packing premise. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable
universe u

/-- The explicit cap may be any u≤u₀. All constants are fixed before the host.
Only sampled private-centre-to-OUTER spokes require membership in T. -/
theorem finite_mixed_coverage (D a η : ℝ) (hD : 0 < D) (ha : 0 < a) (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] (T G H B : SimpleGraph V), T ≤ G → G ≤ H →
        N₀ ≤ Fintype.card V →
        (∀ p, (G.degree p:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
        (∀ p, 0 < G.degree p → a*Real.sqrt (Fintype.card V) ≤ G.degree p) →
        SquareCore.LocalNine G B →
        ∀ u : ℝ, u ≤ u₀ →
          SingleWeak.OffBMesocap G (B.edgeFinset:Set (Sym2 V)) (u*Real.sqrt (Fintype.card V)) →
          Grids T H → η*(Fintype.card V:ℝ)*Real.sqrt (Fintype.card V) ≤ Qstar T G B →
          Nonempty (F160.graph.Copy H) := by
  obtain ⟨u₀,hu,N,hN,hforce⟩ := physical_coverage_forcing D a η hD ha hη
  refine ⟨u₀,hu,N,hN,?_⟩
  intro V _ T G H B hTG hGH hn hdeg hmin h9 u huu hcap hg hQ
  apply hforce V H T G B hTG hGH hn hdeg hmin h9 _ hg hQ
  intro p c hpc hB
  exact (hcap p c hpc hB).trans (mul_le_mul_of_nonneg_right huu (Real.sqrt_nonneg _))

/-- Source-freeness gives both actual count budgets, at one host-uniform cutoff.
This is not a claim about a current square pack or its positive-root count. -/
theorem source_free_statistics_cutoff (D a η : ℝ) (hD : 0 < D) (ha : 0 < a) (hη : 0 < η) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] (T G H B : SimpleGraph V), T ≤ G → G ≤ H →
        N₀ ≤ Fintype.card V →
        (∀ p, (G.degree p:ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
        (∀ p, 0 < G.degree p → a*Real.sqrt (Fintype.card V) ≤ G.degree p) →
        SquareCore.LocalNine G B →
        SingleWeak.OffBMesocap G (B.edgeFinset:Set (Sym2 V)) (u₀*Real.sqrt (Fintype.card V)) →
        Grids T H → F160.graph.Free H →
        Qstar T G B < η*(Fintype.card V:ℝ)*Real.sqrt (Fintype.card V) ∧
          (Wstar T G B:ℝ) < η*(Fintype.card V:ℝ)^2 := by
  let θ := min η (η/D)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨u₀,hu,N,hN,hforce⟩ := physical_coverage_forcing D a θ hD ha hθ
  refine ⟨u₀,hu,N,hN,?_⟩
  intro V _ T G H B hTG hGH hn hdeg hmin h9 hcap hg hfree
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  have hn0 : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
  have hs : 0 < s := Real.sqrt_pos.mpr hn0
  have hss : s^2=n := Real.sq_sqrt hn0.le
  have hQ : Qstar T G B < θ*n*s := by
    by_contra! h
    exact hfree (hforce V H T G B hTG hGH hn hdeg hmin h9 hcap hg h)
  constructor
  · have hh := mul_le_mul_of_nonneg_right (min_le_left η (η/D)) (show 0 ≤ n*s by positivity)
    exact hQ.trans_le (by dsimp [θ] at *; nlinarith)
  · have hh := (Wstar_le T G B (D*s) (by positivity) hdeg).trans_lt
      (mul_lt_mul_of_pos_left hQ (mul_pos hD hs))
    have hθD : D*θ ≤ η := by
      have ht := (le_div_iff₀ hD).mp (min_le_right η (η/D))
      dsimp [θ]; nlinarith
    have he : (D*s)*(θ*n*s) = (D*θ)*n^2 := by
      calc
        _ = D*θ*n*s^2 := by ring
        _ = _ := by rw [hss]; ring
    rw [he] at hh
    exact hh.trans_le (mul_le_mul_of_nonneg_right hθD (sq_nonneg n))

end MixedCoverage
