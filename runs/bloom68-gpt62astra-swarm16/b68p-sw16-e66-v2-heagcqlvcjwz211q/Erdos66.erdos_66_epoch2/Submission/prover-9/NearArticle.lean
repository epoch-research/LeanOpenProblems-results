import Submission.WorldNear
import Submission.RawNearBox
import Submission.NearScale

/-! # The deterministic near sum on whole tiles

The two palette copies in `WorldNear.fake` are independent indices even at the same
vertex. After reindexing by the first summand, each passing ordered representation
contributes once, provided its *observed* frame weight passes the selector.
-/

namespace Erdos66.NearArticle
open Finset Filter Window

open scoped Classical in
/-- Reindex the fake mass on inclusive near tiles, without assuming cap inactivity
or removing the diagonal. The selector tests the multiplicity but does not multiply
this point's contribution by the multiplicity a second time. -/
theorem fake_eq_sum (G : World) {N n : ℕ} (t : ℕ) (R : ℕ → Bool) (hn : n ≤ 2*N) :
    WorldNear.fake G (G.layout.nearContexts N t) n R =
      ∑ x ∈ NearBands.set G.layout n t,
        let y := n-x
        let v := G.ctx x
        let w := G.ctx y
        if G.passes v x ∧ G.passes w y ∧
            R (G.frameWeight n v w (G.observed v x) (G.observed w y)) then
          G.marginal v * G.marginal w else 0 := by
  let V := G.layout.nearContexts N t
  have hV (v) (hv : v ∈ V) : G.layout.valid v := (G.layout.mem_nearContexts.mp hv).1
  have hctx (x) (h : x ≤ 2*N) : G.ctx x ∈ V ↔ NearBands.near G.layout t x :=
    G.layout.ctx_mem_nearContexts_iff h
  refine (G.fake_mass_eq_sum_range n V hV G.marginal
    (fun m v w k l ↦ R (G.frameWeight m v w k l))).trans ?_
  rw [NearBands.set, sum_filter]
  refine sum_congr rfl fun x hx ↦ ?_
  dsimp only
  simp only [hctx x ((mem_range_succ_iff.mp hx).trans hn), hctx (n-x) ((Nat.sub_le n x).trans hn),
    ← ite_and]
  congr 1
  apply propext
  unfold NearBands.near
  tauto

variable {C : ℝ} (S : Schedule.Geometry C) (G : World)

/-- The outcome-independent context pool at scale `N` with the scheduled cutoff. -/
noncomputable abbrev V (N : ℕ) : Finset Raw :=
  G.layout.nearContexts N (NearScale.A S N + NearScale.Q G.layout N)

/-- `Q` is positive, so the lower floor bound is actually strict at every scale. -/
theorem bounds {N : ℕ} {v : Raw} (hv : v ∈ V S G N) :
    G.layout.valid v ∧ NearScale.A S N < G.tileBase v ∧ G.tileBase v ≤ 2*N := by
  obtain ⟨hvalid, hlo, hhi⟩ := G.layout.mem_nearContexts.mp hv
  exact ⟨hvalid, (Nat.lt_add_of_pos_right (NearScale.Q_pos G.layout N)).trans_le hlo, hhi⟩

/-- The dyadic profile pool hypothesis, with no charge, alignment or growth assumptions. -/
theorem pool : ∀ᶠ b : ℕ in atTop, ∀ v ∈ V S G (2^b), G.layout.valid v ∧
    NearScale.A S (2^b) ≤ G.tileBase v ∧ G.tileBase v ≤ 2*(2^b) := by
  refine .of_forall fun b v hv ↦ ?_
  obtain ⟨hh, hl, hu⟩ := bounds S G hv
  exact ⟨hh, hl.le, hu⟩

end Erdos66.NearArticle
