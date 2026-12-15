import Submission.ThetaGlobalConflictUpper
import Submission.ThetaTwoConflictExtremal

/-!
# Local edge-color bounds do not imply global bounds

A matching with all edges the same color is properly edge-colored and
locally 1-bounded, but one edge conflicts with arbitrarily many other
edges.  This formally separates the global thinning hypothesis from the
local relation needed in the robust theta problem.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaConflictCounterexample

open E571EdgeConflict E571ThetaGlobalConflict E571ThetaTwoConflict

abbrev Vertex (m : ℕ) := Fin m × Bool

def mate {m : ℕ} (v : Vertex m) : Vertex m := (v.1, !v.2)

@[simp] theorem mate_mate {m : ℕ} (v : Vertex m) : mate (mate v) = v := by
  cases v with
  | mk i b => cases b <;> rfl

theorem mate_ne_self {m : ℕ} (v : Vertex m) : mate v ≠ v := by
  cases v with
  | mk i b =>
    intro h
    cases b <;> simp [mate] at h

/-- A graph consisting of `m` independent edges. -/
def matching (m : ℕ) : SimpleGraph (Vertex m) where
  Adj x y := y = mate x
  symm := ⟨by
    intro x y h
    have hh : mate y = x := by rw [h, mate_mate]
    exact hh.symm⟩
  loopless := ⟨by intro x h; exact mate_ne_self x h.symm⟩

/-- Every neighbor of a matching vertex is its unique mate. -/
theorem unique_neighbor {m : ℕ} (v x y : Vertex m)
    (hx : (matching m).Adj v x) (hy : (matching m).Adj v y) : x = y := by
  change x = mate v at hx
  change y = mate v at hy
  exact hx.trans hy.symm

/-- Coloring every edge with the same color is still a proper edge
coloring on a matching. -/
theorem constant_coloring_proper (m : ℕ) :
    ProperEdgeColoring (matching m) (fun _ => ()) := by
  intro v x y hx hy hxy
  exact (hxy (unique_neighbor v x y hx hy)).elim

/-- Distinct edges are declared conflicting, corresponding to the constant
coloring. -/
def Conflict {m : ℕ} (e f : Sym2 (Vertex m)) : Prop := e ≠ f

theorem conflict_symm (m : ℕ) : Std.Symm (Conflict (m := m)) :=
  ⟨fun _ _ h => h.symm⟩

/-- Despite all distinct edges conflicting, at most one of them is
incident with any fixed physical vertex. -/
theorem conflict_locally_one (m : ℕ) :
    LocallyBounded (matching m) (Conflict (m := m)) 1 := by
  classical
  intro e he v
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx' : (matching m).Adj v x :=
    ((matching m).mem_neighborFinset v x).mp (Finset.mem_filter.mp hx).1
  have hy' : (matching m).Adj v y :=
    ((matching m).mem_neighborFinset v y).mp (Finset.mem_filter.mp hy).1
  exact unique_neighbor v x y hx' hy'

/-- The `i`th physical edge of the matching. -/
def edge {m : ℕ} (i : Fin m) : Sym2 (Vertex m) := s((i,false), (i,true))

theorem edge_injective (m : ℕ) : Function.Injective (edge (m := m)) := by
  intro i j hij
  have h := (Sym2.eq_iff.mp hij)
  rcases h with h | h
  · exact congrArg Prod.fst h.1
  · have hbool := congrArg Prod.snd h.1
    cases hbool

theorem edge_mem (m : ℕ) (i : Fin m) : edge i ∈ (matching m).edgeSet := by
  apply ((matching m).mem_edgeSet).mpr
  rfl

/-- One edge conflicts with at least all the other `m-1` matching edges. -/
theorem global_conflict_degree_ge (m : ℕ) (i : Fin m) :
    m-1 ≤ (((matching m).edgeFinset).filter fun f => Conflict (edge i) f).card := by
  classical
  let S : Finset (Sym2 (Vertex m)) :=
    ((univ : Finset (Fin m)).erase i).image edge
  have hScard : S.card = m-1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (edge_injective m),
      Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hsub : S ⊆ ((matching m).edgeFinset).filter (fun f => Conflict (edge i) f) := by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    apply Finset.mem_filter.mpr
    refine ⟨((matching m).mem_edgeFinset).mpr (edge_mem m j), ?_⟩
    intro heq
    exact hji ((edge_injective m heq).symm)
  have h := Finset.card_le_card hsub
  omega

/-- With the constant coloring, two distinct edges conflict exactly when
they have the same color. -/
theorem conflict_iff_same_constant_color {m : ℕ} (e f : Sym2 (Vertex m)) :
    Conflict e f ↔ e ≠ f ∧ (fun _ : Sym2 (Vertex m) => ()) e = (fun _ => ()) f := by
  simp [Conflict]

/-- For every proposed global bound `q`, the locally 1-bounded matching
relation violates that global bound. -/
theorem local_one_not_global (q : ℕ) :
    LocallyBounded (matching (q+2)) (Conflict (m := q+2)) 1 ∧
      ¬ GloballyBounded (matching (q+2)) (Conflict (m := q+2)) q := by
  refine ⟨conflict_locally_one (q+2), ?_⟩
  intro hglobal
  let i : Fin (q+2) := ⟨0, by omega⟩
  have hmem : edge i ∈ (matching (q+2)).edgeFinset :=
    ((matching (q+2)).mem_edgeFinset).mpr (edge_mem (q+2) i)
  have hupper := hglobal (edge i) hmem
  have hlower := global_conflict_degree_ge (q+2) i
  omega

/-- The same counterexample explicitly includes properness of the
monochromatic edge coloring. -/
theorem proper_local_not_global (q : ℕ) :
    ProperEdgeColoring (matching (q+2)) (fun _ => ()) ∧
    LocallyBounded (matching (q+2)) (Conflict (m := q+2)) 1 ∧
      ¬ GloballyBounded (matching (q+2)) (Conflict (m := q+2)) q :=
  ⟨constant_coloring_proper (q+2), local_one_not_global q⟩

end E571ThetaConflictCounterexample
