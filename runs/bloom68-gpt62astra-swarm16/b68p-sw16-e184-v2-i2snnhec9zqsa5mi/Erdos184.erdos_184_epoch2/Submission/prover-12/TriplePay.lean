import Submission.PackGlue
import Submission.Jobs
import Submission.Shell

/-! # Paying the three parts of a dense shell from a single schedule

`Part.pay` is indexed by the actual walks in the reserve graph, even if a
realizer embeds those walks in the ambient graph to pay for them. The driver
schedules `(inner.sum within).sum proxy` once; `triplePay` restricts that
schedule and uses its cross-family edge disjointness to perform cleanup.
-/

namespace EG8
open EGJobs EGPackGlue EGShell EGCyclePacking Finset

variable {V : Type*} [Fintype V]

/-- A routing family and a payment certificate for its physical region plus
exactly the edges of the supplied schedule. The job and batch names are kept
so that the scheduler can use the producer's own traffic and batch bounds. -/
structure Part (G : SimpleGraph V) (d : Index V) (base : V → V → Prop)
    (I β : Type*) (k : ℕ) where
  jobs : Family V I β
  pay (p : Schedule (reserveGraph G d.C d.U) jobs (d.U : Set V)) :
    Nonempty (Pack G base (routed p.path) k)

omit [Fintype V] in
/-- The band invariant comes from the *edge* type of the schedule, not merely
from the restriction on the internal vertices of each walk. -/
private theorem routed_band {I β : Type*} {G : SimpleGraph V} (d : Index V)
    {f : Family V I β} (p : Schedule (reserveGraph G d.C d.U) f (d.U : Set V))
    {a b : V} : routed p.path a b → d.band a b := by
  classical
  rintro ⟨j, hj⟩
  exact (reserve_adj.mp ((p.path j).adj_of_mem_edges hj)).2

section Payment
variable {G : SimpleGraph V} {B Z X U : Finset V} {T : Finset (V × V)}
  {ht : open scoped Classical in T ⊆ EGLocalEdges.links G (B \ Z) ((univ \ B) \ X)}
variable {I W Q β γ δ : Type*} {kInner kWithin kProxy : ℕ}
  (pi : let d := shell G B Z X U T ht; Part G d d.inner I β kInner)
  (pw : let d := shell G B Z X U T ht; Part G d d.matched W γ kWithin)
  (pq : let d := shell G B Z X U T ht; Part G d d.outer Q δ kProxy)
  (p : Schedule (reserveGraph G (shell G B Z X U T ht).C U) ((pi.jobs.sum pw.jobs).sum pq.jobs) (U : Set V))
include pi pw pq p

open scoped Classical in
/-- Pay the three regions, then clean the remaining crossing and reserve edges.
The only geometric premises besides the plans and their schedule are the two
subset facts needed for cleanup. -/
theorem triplePay (hX : X ⊆ univ \ B) (hU : U ⊆ B \ Z) :
    let C := B \ Z
    Bounded G (kProxy + kInner + kWithin + 2 * (C.card + X.card + Z.card) +
      2 * C.card + 2 * U.card * (U.card.log2 + 1)) := by
  let d := shell G B Z X U T ht
  obtain ⟨ci⟩ := pi.pay p.left.left
  obtain ⟨cw⟩ := pw.pay p.left.right
  obtain ⟨cq⟩ := pq.pay p.right
  dsimp only
  rw [Nat.add_assoc kProxy kInner kWithin]
  refine EGPackGlue.finish (ht := ht) ci cw cq ?_ ?_ hX hU
  · intro a b h
    rcases h with hi | hw | hq
    · exact routed_band d p.left.left hi
    · exact routed_band d p.left.right hw
    · exact routed_band d p.right hq
  · intro a b
    exact ⟨fun hi ↦ ⟨routed_separate p.left.left_right_edges hi,
      routed_separate (fun i q ↦ p.left_right_edges (.inl i) q) hi⟩,
      routed_separate (fun w q ↦ p.left_right_edges (.inr w) q)⟩

open scoped Classical in
/-- Consume the raw payment using the relaxed P14 contraction allowance. The
proxy size `r` need not use a particular representation of the survivors. -/
theorem triplePay_allowance {D A coef r : ℕ} (hX : X ⊆ univ \ B) (hU : U ⊆ B \ Z)
    (hZ : Z ⊆ B) (hsize : 128 * D ≤ B.card) (hD : 0 < D) (hz : Z.card ≤ D)
    (hx : X.card ≤ A * B.card) (hulog : 2 * U.card * ((Fintype.card V).log2 + 1) ≤ B.card)
    (hr : r + (B \ Z).card ≤ Fintype.card V + 1) (hpi : kInner ≤ 4 * B.card)
    (hpw : kWithin ≤ 2 * B.card + 2 * D + 1) (hpq : kProxy ≤ EGOverlap.allowance coef r)
    (hc : 2 * EGDenseAllowance.K A ≤ coef) :
    Bounded G (EGOverlap.allowance coef (Fintype.card V)) := by
  have budget := EGDenseAllowance.step_relaxed (Finset.card_sdiff_add_card_eq_card hZ)
    hsize hD hz hx (Finset.card_le_card hU) hulog B.card_le_univ hr hpi hpw hc
  exact (triplePay pi pw pq p hX hU).mono (by omega)

end Payment
end EG8
