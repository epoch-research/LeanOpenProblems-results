import Submission.RLReservoir
import Submission.RLTail
import Submission.ShortPolePortable

/-! # A dense family of rich paths forces the short-pole subdivision

`rich_route` separates the two thresholds: a cap `Cprev` on old, clean
suffixes determines the large-tip rectangle constant, *before* the current
richness budget `B` is chosen. It applies to any suitable suffix predicate,
allowing the successive levels of cleanliness to be chosen by induction.
-/

namespace Erdos571.PathCount

open Finset SimpleGraph
open scoped Classical
open Erdos571.ShortPolePortable (shortMass shortBudget shortTailBlock)

/-- The witnesses `B,D₀` depend only on the finite pattern and numerical inputs,
not on the host, family, or old suffix predicate. At any `B' ≥ B` we may
restrict to even richer paths. -/
theorem rich_route {U : Type*} [Fintype U] (H : SimpleGraph U) (side : U → Bool)
    (hs : ∀ u v, H.Adj u v → side u ≠ side v) (k j K T Cprev Bprev : ℕ)
    (hj : 2 ≤ j) (hjk : j ≤ k) (hK : 0 < K) :
    ∃ B ≥ Bprev, ∃ D₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {d B' : ℕ}, D₀ ≤ d → B ≤ B' →
      (∀ v, G.degree v ≤ K*d) → ∀ (F : Finset (Trace G j)) (good : Trace G (j-1) → Prop),
      (∀ x y : V, #{p : Trace G (j-1) | good p ∧ first p = x ∧ last p = y} ≤ Cprev) →
      Fintype.card V * d^j ≤ T * F.card →
      (∀ p ∈ F, ShortPolePortable.Rich G B' j (first p) (last p)) →
      (∀ p ∈ F, good (seg p 1 (j-1) (by omega))) → Nonempty (RLRoute H side k G) := by
  let M := shortMass H k
  let W := shortTailBlock H k
  let c := RLReservoir.denom j T (M+2) K Cprev
  let b₀ := shortBudget H k + 3*k + 4
  let b₁ := RLTail.budget c j W M (2*M+2)
  refine ⟨max Bprev (max b₀ b₁),le_max_left ..,max 1 (RLReservoir.threshold j T (M+2) K),?_⟩
  intro V _ _ G _ d B' hd hB hD F good hcap hmass hrich hgood
  obtain ⟨p, A, R, hA, hN, hR, hAR⟩ := RLReservoir.dense_endpoints hj Fintype.card_pos hD
    ((le_max_right ..).trans hd) F (ShortPolePortable.Rich G B' j) good hmass hrich hgood hcap
  have hd' : 0 < K*d := Nat.mul_pos hK ((le_max_left ..).trans hd)
  have supply {l : ℕ} (hl : l < j) : ShortPolePortable.PoleTailSupply G A R l W M := by
    intro a ha P hP hnot
    exact RLTail.one_tail hj hl hD hd' ((le_max_right _ _).trans ((le_max_right _ _).trans hB) : b₁ ≤ B')
      hR (hAR _ ha) hnot hP
  exact ShortPolePortable.rlRoute_of_supply H side hs (by omega) hjk p A R hA.ge hN hAR
    (supply (by omega)) (supply (Nat.mod_lt _ (by omega)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hB) : b₀ ≤ B')

end Erdos571.PathCount
