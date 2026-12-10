import Submission.DenseResidual
import Submission.RouteAssembly
import Submission.Stitch

/-! # Full deterministic dense-case bound from the partition, routing, and cost certificates -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Every monochrome main path can be covered by its own cycle with no edge conflicts. -/
theorem routeToCycles {G : SimpleGraph V} {bad : Finset V} {col : V → Fin 5} {k n R : ℕ}
    {cl : V → Fin k} {U : Fin k → Finset V} {wCap eCap lCap : Fin k → ℕ}
    (P : PathPack (mainGraph G bad col) n) (np : n ≤ 12 * Fintype.card V)
    (space : PortalSpace G bad col cl R) (supplies : LocalSupply G bad cl U wCap eCap lCap)
    (hbad : ∀ r, U r ⊆ bad) (hcl : ∀ r v, v ∈ U r → cl v = r)
    (hw : ∀ i, 2*(12+R) ≤ wCap i) (he : ∀ i, (12*Fintype.card V)*lCap i ≤ eCap i) :
    Nonempty (MainCycles G bad col n) :=
  routed_from_pathPack (fun {x y} p hp hxy _ a b ↦ stitchCycle p hp hxy a b)
    P np space supplies hbad hcl hw he

/-- Form of the terminal bound independent of the implementation of the decomposition-cost API. -/
theorem dense_terminal_cost {G : SimpleGraph V} {bad : Finset V} {col : V → Fin 5} {k R b : ℕ}
    {cl : V → Fin k} {U : Fin k → Finset V} {wCap eCap lCap : Fin k → ℕ}
    (paths : ∃ n ≤ 12 * Fintype.card V, Nonempty (PathPack (mainGraph G bad col) n))
    (space : PortalSpace G bad col cl R) (supplies : LocalSupply G bad cl U wCap eCap lCap)
    (hbad : ∀ r, U r ⊆ bad) (hcl : ∀ r v, v ∈ U r → cl v = r)
    (hw : ∀ i, 2*(12+R) ≤ wCap i) (he : ∀ i, (12*Fintype.card V)*lCap i ≤ eCap i)
    (P : SimpleGraph V → ℕ → Prop) (h0 : P ⊥ 0)
    (hadd : ∀ {F T : SimpleGraph V} {i j}, Disjoint F T → P F i → P T j → P (F ⊔ T) (i+j))
    (hmono : ∀ {H d e}, P H d → d ≤ e → P H e)
    (hedge : ∀ (F : SimpleGraph V), P F F.edgeFinset.card)
    (hsmall : ∀ F : SimpleGraph V, P (F.between (↑bad : Set V) bad) (Fintype.card V))
    (hbip : ∀ (F : SimpleGraph V) (s : Set V),
      (∀ {x y}, F.Adj x y → (x ∈ s ↔ y ∉ s)) → P F (b * Fintype.card V))
    (hcycles : ∀ {d n}, ∀ C : MainCycles G bad col n,
      P (G.deleteEdges (⋃ j, (C.cyc j).edgeSet)) d → P G (n+d)) :
    P G ((15 + 6*b) * Fintype.card V) := by
  obtain ⟨n,hn,⟨paths⟩⟩ := paths
  obtain ⟨C⟩ := routeToCycles paths hn space supplies hbad hcl hw he
  have hr := residual_additive G bad col C P h0 @hadd (fun F _ h ↦ hmono (hedge F) h) hsmall hbip
  apply hmono (hcycles C hr)
  calc n + (2 * Fintype.card V + (Fintype.card V + 6 * (b * Fintype.card V)))
       ≤ 12 * Fintype.card V + (2 * Fintype.card V + (Fintype.card V + 6 * (b * Fintype.card V))) := by omega
     _ = _ := by ring
end EG184
