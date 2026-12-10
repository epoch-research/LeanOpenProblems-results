import Submission.Erdos713.TraceBlocks
import Submission.Erdos713.ControllerLoss
import Submission.Erdos713.MateAssembly

/-! # Rerouting the role books after fixing the traced core

One numerical footprint is needed for the fresh core labels, another for earlier tester and
role-book marks. These have different orders of growth in the book lengths. -/

namespace E713.PPath

open Pattern Finset RoleMate
open scoped Classical

/-- Uniform size of the mark ledger when each tester starts with a `q`-matching. -/
def markCap (F : Pattern) (k q len : ℕ) : ℕ :=
  F.edgeCount * (k*(4*q)) + Fintype.card F.Role*(2*len)

/-- Use the normalized pair-controller budget of the selected roles and the all-roles
lightness of the selected tester lists. All the candidate, safety, and rerouting hypotheses
are local to a *single* role port. -/
theorem picks_after_traces {F : Pattern} {k : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (ι : V ↪ W) (G : SimpleGraph W) [DecidableRel G.Adj] {roles : F.Role → V}
    {marks : V → V → Finset W} {near : W → Finset V} {r : F.IEdge → Trace k V}
    {μ : F.IEdge → Trace k V → ℝ} (sel : Selected roles marks near μ r)
    (N : V → Finset W) (Q : V → W → ℕ → Type*) (support : ∀ {x z l}, Q x z l → Finset W)
    (raw : V → W → Finset W) (safe : V → Finset W → W → Prop)
    (Δ δ : ℝ) (len q qT K s H J : ℕ)
    (hΔ : 0 < Δ) (hN : ∀ x, N x ⊆ G.neighborFinset (ι x))
    (hraw : ∀ x z, z ∈ N x → ∃ e : Q x z q, support e ⊆ raw x z)
    (hbad : ∀ i j, i ≠ j → loss Δ N raw near (roles i) (roles j) ≤ δ)
    (hwidthT : ∀ p b, (wingSet marks r p b).card ≤ 2*qT)
    (hD : ∀ x, (danger near x).card ≤ J)
    (hlight : ∀ x w, x ∉ near w → ((G.neighborFinset (ι x)) ∩ (G.neighborFinset w)).card ≤ H)
    (hunsafe : ∀ x (S : Finset W), S.card ≤ markCap F k qT len → (∀ w ∈ S, x ∉ near w) →
      ((G.neighborFinset (ι x)).filter (fun z ↦ ¬safe x S z)).card ≤ S.card * (1 + 2*s*(K+1)))
    (hK : markCap F k qT len + Fintype.card F.Role*J + Fintype.card (Core F k) + 2*q ≤ K)
    (hcap : len + Fintype.card (Core F k) ≤ q)
    (hsize : ∀ x, Fintype.card F.Role*⌊δ*Δ⌋₊ + markCap F k qT len*(1+2*s*(K+1)) +
      markCap F k qT len*H + Fintype.card (Core F k) + markCap F k qT len < (N x).card)
    (route : ∀ x z (S T U : Finset W) (e : Q x z q), Disjoint (support e) T → safe x S z →
      (∀ w ∈ S, ¬G.Adj z w) → S.card + T.card + U.card + 2*q ≤ K →
      ∃ e' : Q x z (q-U.card), Disjoint (support e') (S∪T∪U))
    (trim : ∀ x z l (e : Q x z l), len ≤ l → ∃ e' : Q x z len, support e' ⊆ support e)
    (hself : ∀ x z (e : Q x z len), z ∉ support e) (hwidth : ∀ x z (e : Q x z len), (support e).card ≤ 2*len) :
    Nonempty (Picks (fun i ↦ N (roles i)) (fun i ↦ Q (roles i))
      (fun {_ _ _} e ↦ support e) len (preMateSet ι roles r) (testerUnion marks r)) := by
  classical
  refine assemble G (fun i ↦ ι (roles i)) (fun i ↦ N (roles i)) (fun i ↦ danger near (roles i))
    (fun i ↦ Q (roles i)) (fun {_ _ _} e ↦ support e) (fun i ↦ raw (roles i)) (fun i ↦ safe (roles i))
    _ _ len q K s H ⌊δ*Δ⌋₊ J (Fintype.card (Core F k)) (markCap F k qT len)
    (fun i ↦ hN _) (fun i ↦ hraw _) (fun i j h ↦ bad_count hΔ N raw near (hbad i j h))
    (fun i w hw ↦ by simpa only [mem_danger] using sel.tester_light i hw) (fun i ↦ hD _)
    (fun i w hw ↦ hlight _ _ (by simpa only [mem_danger] using hw))
    (fun i S hs hl ↦ hunsafe _ S hs (fun w hw ↦ by simpa only [mem_danger] using hl w hw))
    (preMateSet_card_add_role ι roles r) (Nat.add_le_add_right (testerUnion_card qT hwidthT) _) hK hcap
    (fun i ↦ hsize _) (fun i ↦ route _) (fun i ↦ trim _) (fun i ↦ hself _) (fun i ↦ hwidth _)

end E713.PPath
