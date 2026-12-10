import Submission.Erdos713.NativeSelect
import Submission.Erdos713.TraceFinish

/-! # Compiling a rich host from its analytic data and local book theorems -/

namespace E713.NativeData
open Pattern Finset PPath RoleMate NativeSpec
open scoped Classical
variable {F : Pattern} {k t : ℕ} {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {ι : V ↪ W} {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The interface of the grouped ear compiler on the pool interiors. -/
abbrev Grouped (F : Pattern) (k t q : ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ (g : SimpleGraph.Copy (F.bareGraph k) G)
    (Q : ∀ i : F.Role, LinkConfig G (len t) (g (.role i)) (g (.mate i)))
    (T : ∀ p : F.IEdge × Fin k, ∀ s : Bool, LinkConfig G q
      (g (.atCell p.1 p.2 .center)) (g (.atCell p.1 p.2 (.wing s)))),
    (∀ i, Disjoint (Q i).supportList (univ.image fun c ↦ g c)) →
    (Pairwise fun i j ↦ Disjoint (Q i).supportList (Q j).supportList) →
    (∀ i p s, Disjoint (Q i).supportList (T p s).supportList) →
    (∀ p₁ p₂, p₁ ≠ p₂ → ∀ s₁ s₂, Disjoint (T p₁ s₁).supportList (T p₂ s₂).supportList) →
    2*(t+1)+1+Fintype.card (Core F k) ≤ q → (F.graph k t).IsContained G

/-- The local results suffice; no density or compatibility assumptions on the already-selected
records are hypotheses of this theorem. -/
theorem contained_of_book_rules (B : NativeData F k t ι G) (grouped : Grouped F k t B.q G)
    (safe : V → Finset W → W → Prop)
    (hunsafe : ∀ x (S : Finset W), ((G.neighborFinset (ι x)).filter fun z ↦ ¬safe x S z).card ≤
      S.card * (1 + 2*B.s*(B.K+1)))
    (route : ∀ x z (S T U : Finset W) (e : LinkConfig G B.q (ι x) z),
      Disjoint e.supportList T → safe x S z → (∀ w ∈ S, ¬G.Adj z w) → S.card + T.card + U.card + 2*B.q ≤ B.K →
      ∃ e' : LinkConfig G (B.q-U.card) (ι x) z, Disjoint e'.supportList (S∪T∪U)) : (F.graph k t).IsContained G := by
  classical
  obtain ⟨a,r,sel,hgood,hbad⟩ := B.routes
  obtain ⟨picks⟩ := B.role_picks a r sel hbad safe hunsafe route
  exact compile_picks_of_grouped ι a B.pin B.near _ r sel hgood (fun e ↦ B.wired _ _ _ (sel.pos e))
    (fun i ↦ B.N (a i)) (fun i z hz ↦ (G.mem_neighborFinset ..).mp (B.ambN (a i) hz)) picks
    B.q B.qgate (fun j s ↦ B.testerCert _ _ _ (sel.pos j.1) j.2 s) grouped

end E713.NativeData
