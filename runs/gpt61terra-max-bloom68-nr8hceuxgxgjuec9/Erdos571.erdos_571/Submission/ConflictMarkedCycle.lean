import Submission.ConflictCycleLabels

/-!
# A local-conflict moment bound for marked cycle homomorphisms

Cut a homomorphism from `C_{2k}` at the marked edge `0--1`.  The long
`k`-walk on one side and the short `(k-1)`-walk on the other side determine
the whole homomorphism, including when vertices or edges repeat.  Therefore
marked cycle homomorphisms whose marked edge conflicts with a long-side
edge inject into the concrete configurations counted by the local moment
estimate.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

open E571EdgeConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The forward half of a (possibly non-injective) homomorphic cycle. -/
def cycleLongWalk (k : ℕ) (hk : 2 ≤ k) (h : (cycleGraph (2*k)) →g G) : KWalk G k :=
  ⟨fun u => h (longCycleLabel k hk u), fun u v huv => h.map_adj (longCycleLabel_adj k hk huv)⟩

/-- The backward half, from the first endpoint of the marked edge. -/
def cycleShortWalk (k : ℕ) (hk : 2 ≤ k) (h : (cycleGraph (2*k)) →g G) : KWalk G (k-1) :=
  ⟨fun u => h (shortCycleLabel k hk u), fun u v huv => h.map_adj (shortCycleLabel_adj k hk huv)⟩

/-- A cycle homomorphism is marked-bad when an edge of its forward
`k`-walk conflicts with its marked edge `0--1`.  The conflict relation need
not be symmetric or irreflexive. -/
abbrev MarkedCycleHom (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) (hk : 2 ≤ k) :=
  {h : (cycleGraph (2*k)) →g G //
    conflictsWalk G RE k (h ⟨0, by omega⟩) (h ⟨1, by omega⟩) (cycleLongWalk G k hk h)}

/-- The marked edge is a genuine edge of the host, even for a cycle
homomorphism that repeats other vertices or edges. -/
theorem cycle_marked_adj (k : ℕ) (hk : 2 ≤ k) (h : (cycleGraph (2*k)) →g G) :
    G.Adj (h ⟨0, by omega⟩) (h ⟨1, by omega⟩) := by
  apply h.map_adj
  apply pathGraph_le_cycleGraph
  rw [pathGraph_adj]
  left
  rfl

/-- The marked homomorphism determines a concrete marked edge and two
walks. -/
def markedCycleToConfiguration (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) (hk : 2 ≤ k)
    (h : MarkedCycleHom G RE k hk) : MarkedConfigurations G RE (k-1) k := by
  let x := h.val ⟨0, by omega⟩
  let y := h.val ⟨1, by omega⟩
  let z := h.val ⟨k+1, by omega⟩
  have hadj : G.Adj x y := cycle_marked_adj G k hk h.val
  have hshort : endpoints G (k-1) (cycleShortWalk G k hk h.val) = (x,z) := by
    apply Prod.ext
    · change h.val (shortCycleLabel k hk ⟨0, by omega⟩) = h.val ⟨0, by omega⟩
      exact congrArg h.val (shortCycleLabel_first k hk)
    · change h.val (shortCycleLabel k hk ⟨k-1, by omega⟩) = h.val ⟨k+1, by omega⟩
      exact congrArg h.val (shortCycleLabel_last k hk)
  have hlong : endpoints G k (cycleLongWalk G k hk h.val) = (y,z) := by
    apply Prod.ext
    · change h.val (longCycleLabel k hk ⟨0, by omega⟩) = h.val ⟨1, by omega⟩
      exact congrArg h.val (longCycleLabel_first k hk)
    · change h.val (longCycleLabel k hk ⟨k, by omega⟩) = h.val ⟨k+1, by omega⟩
      exact congrArg h.val (longCycleLabel_last k hk)
  refine ⟨(x,y,z), ⟨⟨cycleShortWalk G k hk h.val, hadj, hshort⟩,
    ⟨cycleLongWalk G k hk h.val, hlong, hadj, ?_⟩⟩⟩
  exact h.property

/-- The two recorded walks cover all labelled cycle vertices, so the
marked-cycle encoding loses no information. -/
theorem markedCycleToConfiguration_injective (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (markedCycleToConfiguration G RE k hk) := by
  intro a b hab
  have hlong (u : Fin (k+1)) : a.val (longCycleLabel k hk u) = b.val (longCycleLabel k hk u) := by
    have h := congrArg (fun c : MarkedConfigurations G RE (k-1) k => c.2.2.val.val u) hab
    exact h
  have hshort (u : Fin ((k-1)+1)) : a.val (shortCycleLabel k hk u) = b.val (shortCycleLabel k hk u) := by
    have h := congrArg (fun c : MarkedConfigurations G RE (k-1) k => c.2.1.val.val u) hab
    exact h
  apply Subtype.ext
  apply RelHom.ext
  intro v
  by_cases hzero : v.val = 0
  · have hv : v = (⟨0, by omega⟩ : Fin (2*k)) := Fin.ext hzero
    rw [hv]
    have hs := hshort ⟨0, by omega⟩
    rw [shortCycleLabel_first] at hs
    exact hs
  · have hpos : 0 < v.val := by omega
    by_cases hsmall : v.val ≤ k+1
    · obtain ⟨u, rfl⟩ := exists_longCycleLabel k hk v hpos hsmall
      exact hlong u
    · obtain ⟨u, rfl⟩ := exists_shortCycleLabel k hk v (by omega)
      exact hshort u

/-- The cardinality of the actual marked-cycle event is at most the
marked-walk configuration count. -/
theorem card_markedCycleHom_le (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (MarkedCycleHom G RE k hk) ≤ markedBadWalks G RE (k-1) k := by
  classical
  rw [markedBadWalks_eq_config_card]
  exact Fintype.card_le_of_injective (markedCycleToConfiguration G RE k hk)
    (markedCycleToConfiguration_injective G RE k hk)

/-- A rigorous marked-cycle second-moment estimate under genuinely local
edge-conflict boundedness.  `D` bounds host vertex degrees, not the global
number of conflicts of an edge. -/
theorem card_markedCycleHom_sq_le (RE : Sym2 V → Sym2 V → Prop) (q D k : ℕ)
    (hk : 2 ≤ k) (hlocal : LocallyBounded G RE q) (hmax : ∀ v, G.degree v ≤ D) :
    (Fintype.card (MarkedCycleHom G RE k hk))^2 ≤
      D*(k*q) * totalPairedWalks G (k-1) * totalPairedWalks G k := by
  exact (Nat.pow_le_pow_left (card_markedCycleHom_le G RE k hk) 2).trans
    (markedBadWalks_sq_le G RE q D (k-1) k hlocal hmax)

end E571ConflictWalkAverage
