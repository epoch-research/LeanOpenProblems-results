import Submission.ConflictMarkedVertexMoment
import Submission.ConflictCycleEdgeCount

/-!
# Counting vertex-defective even-cycle homomorphisms

A vertex-defective homomorphism either identifies two labelled cycle
vertices or maps them to conflicting vertices.  Rotations reduce all
such events to one marked-vertex event.  A local vertex-conflict moment
bound counts that event, without assuming bounded global conflict classes.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

open E571VertexEdgeConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertex at label zero repeats or conflicts with a vertex of the
forward walk. -/
abbrev VertexMarkedCycleHom (RV : V → V → Prop) (k : ℕ) (hk : 2 ≤ k) :=
  {h : (cycleGraph (2*k)) →g G //
    vertexHitsWalk G RV k (h ⟨0, by omega⟩) (cycleLongWalk G k hk h)}

/-- Encode the marked cycle by its marked edge and its short and long walks. -/
def vertexMarkedCycleToConfiguration (RV : V → V → Prop) (k : ℕ) (hk : 2 ≤ k)
    (h : VertexMarkedCycleHom G RV k hk) : VertexMarkedConfigurations G RV (k-1) k := by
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
  exact ⟨(x,y,z), ⟨⟨cycleShortWalk G k hk h.val, hadj, hshort⟩,
    ⟨cycleLongWalk G k hk h.val, hlong, hadj, h.property⟩⟩⟩

/-- Both walks together cover the cycle labels, so this encoding is
injective even for homomorphisms with repeated vertices. -/
theorem vertexMarkedCycleToConfiguration_injective (RV : V → V → Prop)
    (k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (vertexMarkedCycleToConfiguration G RV k hk) := by
  intro a b hab
  have hlong (u : Fin (k+1)) : a.val (longCycleLabel k hk u) = b.val (longCycleLabel k hk u) := by
    have h := congrArg (fun c : VertexMarkedConfigurations G RV (k-1) k => c.2.2.val.val u) hab
    exact h
  have hshort (u : Fin ((k-1)+1)) : a.val (shortCycleLabel k hk u) = b.val (shortCycleLabel k hk u) := by
    have h := congrArg (fun c : VertexMarkedConfigurations G RV (k-1) k => c.2.1.val.val u) hab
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

/-- The marked vertex-event count is bounded by its concrete walk count. -/
theorem card_vertexMarkedCycleHom_le (RV : V → V → Prop) (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (VertexMarkedCycleHom G RV k hk) ≤ markedVertexWalks G RV (k-1) k := by
  classical
  rw [markedVertexWalks_eq_config_card]
  exact Fintype.card_le_of_injective (vertexMarkedCycleToConfiguration G RV k hk)
    (vertexMarkedCycleToConfiguration_injective G RV k hk)

/-- A second-moment bound for actual marked vertex-defective cycles. -/
theorem card_vertexMarkedCycleHom_sq_le (RV : V → V → Prop) (q D k : ℕ)
    (hk : 2 ≤ k) (hlocal : LocallyVertexBounded G RV q) (hmax : ∀ v, G.degree v ≤ D) :
    (Fintype.card (VertexMarkedCycleHom G RV k hk))^2 ≤
      D*((k+1)*(q+1)) * totalPairedWalks G (k-1) * totalPairedWalks G k := by
  exact (Nat.pow_le_pow_left (card_vertexMarkedCycleHom_le G RV k hk) 2).trans
    (markedVertexWalks_sq_le G RV q D (k-1) k hlocal hmax)

/-- A cycle homomorphism with two distinct labelled vertices that either
have the same image or whose images vertex-conflict. -/
abbrev VertexDefectiveCycleHom (RV : V → V → Prop) (k : ℕ) :=
  {h : (cycleGraph (2*k)) →g G //
    ∃ i j, i ≠ j ∧ (h i = h j ∨ RV (h i) (h j))}

/-- Every vertex-defective cycle has a marked rotation. -/
theorem exists_vertex_marked_rotation (RV : V → V → Prop) (hsym : Std.Symm RV)
    (k : ℕ) (hk : 2 ≤ k) (h : VertexDefectiveCycleHom G RV k) :
    ∃ a : Fin (2*k), vertexHitsWalk G RV k
      (rotatedCycleHom G k a h.val ⟨0, by omega⟩)
      (cycleLongWalk G k hk (rotatedCycleHom G k a h.val)) := by
  letI : NeZero (2*k) := ⟨by omega⟩
  obtain ⟨i,j,hne,hconf⟩ := h.property
  have hmark (a : Fin (2*k)) : a + (⟨0, by omega⟩ : Fin (2*k)) = a := by
    change a+0 = a
    exact add_zero a
  rcases cyclic_short_order k hk i j hne with hshort | hshort
  · obtain ⟨t, ht⟩ := exists_long_edge_offset k hk i j hshort.1 hshort.2
    refine ⟨j, ⟨⟨t.val, by have := t.isLt; omega⟩, ?_⟩⟩
    change h.val (j + longCycleLabel k hk ⟨t.val, by have := t.isLt; omega⟩) =
        h.val (j+⟨0, by omega⟩) ∨
      RV (h.val (j + longCycleLabel k hk ⟨t.val, by have := t.isLt; omega⟩))
        (h.val (j+⟨0, by omega⟩))
    rw [ht, hmark]
    exact hconf
  · obtain ⟨t, ht⟩ := exists_long_edge_offset k hk j i hshort.1 hshort.2
    refine ⟨i, ⟨⟨t.val, by have := t.isLt; omega⟩, ?_⟩⟩
    change h.val (i + longCycleLabel k hk ⟨t.val, by have := t.isLt; omega⟩) =
        h.val (i+⟨0, by omega⟩) ∨
      RV (h.val (i + longCycleLabel k hk ⟨t.val, by have := t.isLt; omega⟩))
        (h.val (i+⟨0, by omega⟩))
    rw [ht, hmark]
    rcases hconf with heq | hrel
    · exact Or.inl heq.symm
    · exact Or.inr (hsym.symm _ _ hrel)

/-- A chosen rotation for a vertex-defective cycle. -/
noncomputable def vertexDefectRotation (RV : V → V → Prop) (hsym : Std.Symm RV)
    (k : ℕ) (hk : 2 ≤ k) (h : VertexDefectiveCycleHom G RV k) : Fin (2*k) :=
  Classical.choose (exists_vertex_marked_rotation G RV hsym k hk h)

/-- Encode the chosen rotation and the marked rotated homomorphism. -/
noncomputable def vertexDefectCycleEncoding (RV : V → V → Prop) (hsym : Std.Symm RV)
    (k : ℕ) (hk : 2 ≤ k) (h : VertexDefectiveCycleHom G RV k) :
    Fin (2*k) × VertexMarkedCycleHom G RV k hk :=
  ⟨vertexDefectRotation G RV hsym k hk h,
    ⟨rotatedCycleHom G k (vertexDefectRotation G RV hsym k hk h) h.val,
      Classical.choose_spec (exists_vertex_marked_rotation G RV hsym k hk h)⟩⟩

/-- The rotation encoding is injective. -/
theorem vertexDefectCycleEncoding_injective (RV : V → V → Prop) (hsym : Std.Symm RV)
    (k : ℕ) (hk : 2 ≤ k) :
    Function.Injective (vertexDefectCycleEncoding G RV hsym k hk) := by
  intro f g hfg
  have hidx := congrArg Prod.fst hfg
  have hrot := congrArg (fun x : Fin (2*k) × VertexMarkedCycleHom G RV k hk => x.2.val) hfg
  change vertexDefectRotation G RV hsym k hk f = vertexDefectRotation G RV hsym k hk g at hidx
  change rotatedCycleHom G k (vertexDefectRotation G RV hsym k hk f) f.val =
    rotatedCycleHom G k (vertexDefectRotation G RV hsym k hk g) g.val at hrot
  rw [hidx] at hrot
  apply Subtype.ext
  exact rotatedCycleHom_injective G k _ hrot

/-- All vertex-defective cycles cost at most `2k` marked events. -/
theorem card_vertexDefectiveCycleHom_le (RV : V → V → Prop) (hsym : Std.Symm RV)
    (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card (VertexDefectiveCycleHom G RV k) ≤
      (2*k) * Fintype.card (VertexMarkedCycleHom G RV k hk) := by
  classical
  have hc := Fintype.card_le_of_injective (vertexDefectCycleEncoding G RV hsym k hk)
    (vertexDefectCycleEncoding_injective G RV hsym k hk)
  simpa only [Fintype.card_prod, Fintype.card_fin] using hc

/-- All vertex conflicts and all vertex identifications in homomorphic
cycles satisfy a second-moment bound using only local vertex-conflict
boundedness. -/
theorem card_vertexDefectiveCycleHom_sq_le (RV : V → V → Prop) (hsym : Std.Symm RV)
    (q D k : ℕ) (hk : 2 ≤ k) (hlocal : LocallyVertexBounded G RV q)
    (hmax : ∀ v, G.degree v ≤ D) :
    (Fintype.card (VertexDefectiveCycleHom G RV k))^2 ≤
      (2*k)^2 * D*((k+1)*(q+1)) * totalPairedWalks G (k-1) * totalPairedWalks G k := by
  have hcount := Nat.pow_le_pow_left (card_vertexDefectiveCycleHom_le G RV hsym k hk) 2
  have hm := card_vertexMarkedCycleHom_sq_le G RV q D k hk hlocal hmax
  calc
    _ ≤ ((2*k) * Fintype.card (VertexMarkedCycleHom G RV k hk))^2 := hcount
    _ = (2*k)^2 * (Fintype.card (VertexMarkedCycleHom G RV k hk))^2 := by rw [mul_pow]
    _ ≤ (2*k)^2 * (D*((k+1)*(q+1)) * totalPairedWalks G (k-1) * totalPairedWalks G k) :=
      Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end E571ConflictWalkAverage
