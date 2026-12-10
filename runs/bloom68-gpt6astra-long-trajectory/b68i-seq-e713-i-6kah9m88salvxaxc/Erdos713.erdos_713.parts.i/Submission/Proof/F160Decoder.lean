import Submission.Proof.F160H2Collision
import Submission.Proof.Finite713Extensions

/-! F160's own universal decoder. Its two PRIVATE lock middles are saturated;
the named anchor is outside both locks. There is no bank or F80 decoder here. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
namespace F160
open Finite713
universe u
variable {V : Type u} {G : SimpleGraph V}

section
variable (hG : OppositeDiagonal G) (f : graph →g G) (hc : Capacity3 f)
include hG hc

/-- The square A-b-B-p-A (or C-b-B-p-C), using the entire private lock. -/
theorem outer_equals_middle (l : Fin 8) (side : Fin 2) :
    f (outer l side) = f (port l 1) := by
  obtain ⟨_, hout, hab, hbB, hBp, hpA⟩ := primitive_certificates l side
  exact primitive_diagonal hG f hc (lockVerts l side) (lock_certificates l side)
    (outer l side) (port l 1) (anchor l) hout hab hbB hBp hpA

/-- Each block's THREE distinct actual ports occupy one whole fiber. -/
theorem ports_equal (l : Fin 8) (i : Fin 3) : f (port l i) = f (port l 0) := by
  have hL : f (port l 0) = f (port l 1) := by
    simpa [outer] using outer_equals_middle hG f hc l 0
  have hR : f (port l 2) = f (port l 1) := by
    simpa [outer] using
      outer_equals_middle hG f hc l 1
  fin_cases i
  · rfl
  · exact hL.symm
  · exact hR.trans hL.symm

theorem lines_injective : Function.Injective (fun l => f (port l 0)) := by
  intro l m heq
  by_contra hne
  exact hc _ _ _ _ (different_lines l m hne)
    (ports_equal hG f hc l 1).symm (ports_equal hG f hc l 2).symm heq

/-- All named points are disjoint from all line images, even nonincident roles. -/
theorem named_point_ne_line (p : Fin 8) (l : Fin 8) :
    f (namedPoint p) ≠ f (port l 0) := by
  intro heq
  exact hc _ _ _ _ (named_point_outside_line l p)
    (ports_equal hG f hc l 1).symm (ports_equal hG f hc l 2).symm heq.symm

theorem point_ne_line (p : Fin 7) (l : Fin 8) : f (point p) ≠ f (port l 0) := by
  intro heq
  exact hc _ _ _ _ (point_outside_line l p)
    (ports_equal hG f hc l 1).symm (ports_equal hG f hc l 2).symm heq.symm

theorem decoded_incidence (p : Fin 7) (l : Fin 8) (h : Inc p l) :
    G.Adj (f (point p)) (f (port l 0)) := by
  have he := f.map_adj (original_incidence_edges p l h)
  rwa [ports_equal hG f hc l (incidentPort p l)] at he

/-- Each original point collision closes to FOUR distinct source preimages. -/
theorem points_injective : Function.Injective (fun p => f (point p)) := by
  apply original_points_injective hG _ _ (lines_injective hG f hc)
    (decoded_incidence hG f hc)
  intro a b c d hd hab hac had
  exact hc _ _ _ _ (hd.map point_injective) hab hac had

def decodedVertex : Fin 15 → V :=
  fun v => Sum.elim (fun p => f (point p)) (fun l => f (port l 0)) (h2Tag v)

/-- Global, not just separate-shore, injectivity. -/
theorem decodedVertex_injective : Function.Injective (decodedVertex f) :=
  ((points_injective hG f hc).sumElim (lines_injective hG f hc)
    (point_ne_line hG f hc)).comp h2Tag_injective

/-- An ordinary copy of the actual 15-vertex 22-edge BinaryPolarity.H2. -/
def decodedCopy : BinaryPolarity.H2.Copy G where
  toHom := {
    toFun := decodedVertex f
    map_rel' := by
      intro a b hab
      have he := h2Tag_edges a b hab
      change G.Adj (Sum.elim _ _ (h2Tag a)) (Sum.elim _ _ (h2Tag b))
      cases ha : h2Tag a with
      | inl p => cases hb : h2Tag b with
        | inl q => simp only [ha,hb,taggedInc] at he
        | inr l =>
          exact decoded_incidence hG f hc p l (by simpa only [ha,hb,taggedInc] using he)
      | inr l => cases hb : h2Tag b with
        | inl p =>
          exact (decoded_incidence hG f hc p l (by simpa only [ha,hb,taggedInc] using he)).symm
        | inr m => simp only [ha,hb,taggedInc] at he }
  injective' := decodedVertex_injective hG f hc
end

/-- No finiteness, coloring, bipartiteness, incidence orientation, or
role-preserving assumption on the target. Whole fibers have capacity three. -/
theorem H2_copy_of_capacity3 (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (f : graph →g G) (hc : Capacity3 f) : Nonempty (BinaryPolarity.H2.Copy G) :=
  ⟨decodedCopy (oppositeDiagonal_of_c4_free h4) f hc⟩

theorem H2_copy_of_fiber_card (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (f : graph →g G) (hc : ∀ z, Nat.card {v // f v = z} ≤ 3) :
    Nonempty (BinaryPolarity.H2.Copy G) :=
  H2_copy_of_capacity3 h4 f (capacity3_of_fiber_card f hc)

theorem H2_copy_of_blowup_copy (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (f : graph.Copy (blowup G 3)) : Nonempty (BinaryPolarity.H2.Copy G) :=
  H2_copy_of_fiber_card h4 (copyProjection f) (copyProjection_fiber_bound f)

theorem free_blowup (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (h2 : BinaryPolarity.H2.Free G) : graph.Free (blowup G 3) := by
  rintro ⟨f⟩; exact h2 (H2_copy_of_blowup_copy h4 f)

theorem no_capacity2 (h4 : (SimpleGraph.cycleGraph 4).Free G)
    (f : graph →g G) (hc : ∀ z, Nat.card {v // f v = z} ≤ 2) : False :=
  lock_forbids_capacity2 (oppositeDiagonal_of_c4_free h4) f hc
    (lockVerts 0 0) (lock_certificates 0 0)
end F160
