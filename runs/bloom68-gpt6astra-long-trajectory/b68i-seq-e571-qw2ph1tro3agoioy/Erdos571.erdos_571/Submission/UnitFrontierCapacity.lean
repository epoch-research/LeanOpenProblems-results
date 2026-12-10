import Submission.UnitFrontierCut

/-!
# Numerical physical capacities and their exact tail predicates

`Ample` is equivalent to a genuine finite maximum capacity when the input has
at least one nonroot. The positive-interior condition is explicit: an empty
interior can repeat arbitrarily, so it must not be assigned a fictitious finite
maximum. All main inequalities are already stated using the exact `Ample`
predicate, and therefore remain meaningful even in that degenerate case.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {R N W V : Type*}

/-- A fixed nonroot role witnesses the finite upper bound; internal disjointness
is nevertheless the full physical condition on ALL roles. -/
theorem ample_le_card [Fintype V] [Nonempty N]
    {F : SimpleGraph (R ⊕ N)} {G : SimpleGraph V} {w : R → V} {q : ℕ}
    (h : Ample F G w q) : q ≤ Fintype.card V := by
  obtain ⟨c,hc,hd⟩ := h
  let n : N := Classical.choice inferInstance
  have hi : Function.Injective (fun i : Fin q => c i (.inr n)) := by
    intro i j he
    by_contra hij
    exact (internallyDisjoint_iff c).mp hd i j hij n n he
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

/-- Actual finite physical packing capacity. It is deliberately not defined
by this API for empty interiors, which may have unbounded repeat capacity. -/
def capacity [Fintype V] [Nonempty N] (F : SimpleGraph (R ⊕ N)) (G : SimpleGraph V)
    (w : R → V) : ℕ := Nat.findGreatest (fun q => Ample F G w q) (Fintype.card V)

theorem ample_capacity [Fintype V] [Nonempty N] (F : SimpleGraph (R ⊕ N))
    (G : SimpleGraph V) (w : R → V) : Ample F G w (capacity F G w) :=
  Nat.findGreatest_spec (Nat.zero_le _) (ample_zero F G w)

theorem le_capacity_iff [Fintype V] [Nonempty N] (F : SimpleGraph (R ⊕ N))
    (G : SimpleGraph V) (w : R → V) (q : ℕ) : q ≤ capacity F G w ↔ Ample F G w q :=
  ⟨fun h => (ample_capacity F G w).mono h, fun h => Nat.le_findGreatest (ample_le_card h) h⟩

/-- Noninjective roots have zero finite capacity; ampleness at zero is still
vacuous. No injectivity hypothesis is smuggled into the zero-petal convention. -/
theorem capacity_zero_of_not_injective [Fintype V] [Nonempty N]
    (F : SimpleGraph (R ⊕ N)) (G : SimpleGraph V) (w : R → V)
    (hw : ¬Function.Injective w) : capacity F G w = 0 := by
  by_contra hz
  exact hw ((ample_capacity F G w).root_injective (Nat.pos_of_ne_zero hz))

/-- The canonical tail is literally the finite-capacity tail for `a≥1`. -/
theorem tail_eq_capacity [Fintype W] [Fintype V] [Nonempty N]
    (F : SimpleGraph (R ⊕ N)) (S : SimpleGraph W) (out : R → W)
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (σ : W → Bool) (q : ℕ) :
    tail F S out G side σ q =
      orientedProb G S side σ (fun φ => Function.Injective φ ∧ q ≤ capacity F G (φ ∘ out)) := by
  apply orientedProb_congr
  intro φ
  exact and_congr Iff.rfl (le_capacity_iff F G (φ ∘ out) q).symm

/-- At cutoff zero, source injectivity is retained, but no capacity condition
is added. This statement also covers empty root/nonroot types. -/
theorem tail_zero [Fintype W] [Fintype V]
    (F : SimpleGraph (R ⊕ N)) (S : SimpleGraph W) (out : R → W)
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (σ : W → Bool) :
    tail F S out G side σ 0 = orientedProb G S side σ Function.Injective := by
  apply orientedProb_congr
  intro φ
  simp only [ample_zero, and_true]

end Erdos571.UnitFrontier
