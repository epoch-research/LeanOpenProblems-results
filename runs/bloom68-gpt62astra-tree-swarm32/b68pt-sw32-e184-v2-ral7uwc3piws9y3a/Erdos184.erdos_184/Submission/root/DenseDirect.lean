import Submission.DenseTerminal
import Submission.PackGlue

/-! # Deterministic cycle decomposition with a dense routing certificate -/
namespace EG184
open SimpleGraph
open scoped Classical

/-- Deterministic terminal bound. The exceptional-set hypothesis concerns only the induced graph
on the small subtype `bad`. No routing or path packing remains to be done in the cost assembly. -/
theorem dense_resources_cover {V : Type*} [Fintype V] {G : SimpleGraph V} {bad : Finset V}
    {col : V → Fin 5} {k R b : ℕ} {cl : V → Fin k} {U : Fin k → Finset V}
    {wCap eCap lCap : Fin k → ℕ}
    (paths : ∃ n ≤ 12 * Fintype.card V, Nonempty (PathPack (mainGraph G bad col) n))
    (space : PortalSpace G bad col cl R) (supplies : LocalSupply G bad cl U wCap eCap lCap)
    (hbad : ∀ r, U r ⊆ bad) (hcl : ∀ r v, v ∈ U r → cl v = r)
    (hw : ∀ i, 2*(12+R) ≤ wCap i) (he : ∀ i, (12*Fintype.card V)*lCap i ≤ eCap i)
    (hsmall : ∀ F : SimpleGraph (↑bad : Set V), Covered F (Fintype.card V))
    (hbip : ∀ (F : SimpleGraph V) (s : Set V),
      (∀ {x y}, F.Adj x y → (x ∈ s ↔ y ∉ s)) → Covered F (b * Fintype.card V)) :
    Covered G ((15 + 6*b) * Fintype.card V) := by
  classical
  refine dense_terminal_cost paths space supplies hbad hcl hw he Covered covered_bot
    (fun hd hF hT ↦ hF.sup hT hd) (fun h hl ↦ h.weaken hl) covered_card_edges ?_ hbip ?_
  · intro F
    rw [between_self_eq_mapped_induce]
    exact (hsmall _).map _
  · intro d n C hr
    simpa only [Fintype.card_fin] using covered_of_routed_cycles C.root C.cyc C.simple C.disj hr
end EG184
