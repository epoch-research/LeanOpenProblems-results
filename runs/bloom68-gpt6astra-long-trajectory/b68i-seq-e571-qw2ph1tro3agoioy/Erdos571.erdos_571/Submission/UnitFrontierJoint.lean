import Submission.UnitFrontierSlides

/-!
# Joint physical restoration, with the exact JR threshold

This is the combinatorial joint rule, not a product of port capacities. One
whole input packing is supplied per selected support. The actual parent graph,
root/port attachment map, all frame edges, and an edge-cover certificate are
explicit. The physical assembly is the existing `ForestRestoration` theorem.
The ledger relates old roots, consumed ports, and fresh final roots; it is not
a desired probability or packing conclusion supplied as an assumption.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset RootedPacking ForestRestoration

/-- `(a+L)u-a+g-k+1`, with natural subtraction and no implicit zero convention. -/
def jointThreshold (a L u g k : ℕ) : ℕ := (a+L)*u-a+g-k+1

/-- Exact agreement with the physical whole-frame avoidance budget. -/
theorem jointThreshold_eq_budget (a L u g k R r : ℕ)
    (hu : 1 ≤ u) (hk : k ≤ L) (hroots : R+k = r+g) :
    jointThreshold a L u g k = inputBudget (L+a) u a R r := by
  have hm : a+L ≤ (a+L)*u := by simpa using Nat.mul_le_mul_left (a+L) hu
  have he : (a+L)*u = (L+a)*u := by ring
  unfold jointThreshold inputBudget
  omega

variable {R R' D N V : Type*} [Fintype R] [Fintype R'] [Fintype D] [Fintype N]

/-- **JR**, as an actual rooted parent power. All old nonroot roles and all
selected source roles are physically separated, including across petals.
`k≤L` and `|R'|+k=|R|+g` state only the root/core size ledger. The core map and
`EdgesCovered` identify the exact parent; a budget by itself is not a graph.
-/
theorem joint_restore_power
    (F : SimpleGraph (R ⊕ N))
    (T : SimpleGraph (R' ⊕ (D ⊕ (Σ _i : Unit, N)))) (G : SimpleGraph V)
    (attach : R → R' ⊕ D) (ha : Function.Injective attach)
    (hedges : EdgesCovered T (fun _i : Unit => F) (fun _i => attach))
    {u q g k : ℕ} (hu : 1 ≤ u) (hk : k ≤ Fintype.card D)
    (hroots : Fintype.card R' + k = Fintype.card R + g)
    (hq : jointThreshold (Fintype.card N) (Fintype.card D) u g k ≤ q)
    (s : R' ⊕ (Fin u × D) → V) (hs : Function.Injective s)
    (hcore : ∀ j a b, T.Adj (coreVertex a) (coreVertex b) →
      G.Adj (frameMap s j a) (frameMap s j b))
    (hamp : ∀ j : Fin u, Ample F G (frameMap s j ∘ attach) q) :
    HasRootedPower T G (fun r => s (.inl r)) u := by
  apply restore_power (Ri := fun _i : Unit => R) (Ni := fun _i : Unit => N)
    (fun _i => attach) (fun _i => ha) hedges s hs hcore
  intro j
  apply (hamp j.1).mono
  simpa only [Fintype.card_unique, sum_const, card_univ, one_smul,
    ← jointThreshold_eq_budget _ _ _ _ _ _ _ hu hk hroots] using hq

/-- For the usual independent-root parent convention this is exactly physical
parent capacity at least u, not just an unlabeled embedding. -/
theorem joint_restore_ample
    (F : SimpleGraph (R ⊕ N))
    (T : SimpleGraph (R' ⊕ (D ⊕ (Σ _i : Unit, N)))) (G : SimpleGraph V)
    (hT : RootedGraph.RootsIndependent T)
    (attach : R → R' ⊕ D) (ha : Function.Injective attach)
    (hedges : EdgesCovered T (fun _i : Unit => F) (fun _i => attach))
    {u q g k : ℕ} (hu : 1 ≤ u) (hk : k ≤ Fintype.card D)
    (hroots : Fintype.card R' + k = Fintype.card R + g)
    (hq : jointThreshold (Fintype.card N) (Fintype.card D) u g k ≤ q)
    (s : R' ⊕ (Fin u × D) → V) (hs : Function.Injective s)
    (hcore : ∀ j a b, T.Adj (coreVertex a) (coreVertex b) →
      G.Adj (frameMap s j a) (frameMap s j b))
    (hamp : ∀ j : Fin u, Ample F G (frameMap s j ∘ attach) q) :
    Ample T G (fun r => s (.inl r)) u :=
  (joint_restore_power F T G attach ha hedges hu hk hroots hq s hs hcore hamp).ample hT

end Erdos571.UnitFrontier
