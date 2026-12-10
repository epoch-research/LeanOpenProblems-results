import Submission.Upper.LocalDefs
import Submission.Upper.BatchExposure
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Counting ordered segments by exposing a connected slice

The costs are in the maximum degree itself.  In particular there is no
minimum-degree assumption, even in the count with a specified slice.
-/

namespace Erdos571.Local.Bounce
open Finset SimpleGraph Batch

variable {V : Type*} {G : SimpleGraph V} {j i a D : ℕ}

theorem segment_ext {p q : Segment G j} (eq : ∀ b ≤ j, p.get b = q.get b) : p = q := by
  have h : p.vertex = q.vertex := by
    ext b
    simpa only [Segment.get, min_eq_left (show b.val ≤ j by omega)] using eq b (by omega)
  cases p; cases q; cases h; rfl

def initial (p : Segment G (j+1)) : Segment G j := p.slice 0 j (by omega)

@[simp] theorem initial_get (p : Segment G (j+1)) {b : ℕ} (hb : b ≤ j) :
    (initial p).get b = p.get b := by simp [initial,hb]

def ends (p : Segment G j) := (p.get 0, p.get j)

theorem eq_of_initial_last {p q : Segment G (j+1)} (he : initial p = initial q)
    (hl : p.get (j+1) = q.get (j+1)) : p = q := by
  apply segment_ext
  intro b hb
  by_cases h : b ≤ j
  · simpa only [initial_get _ h] using congrArg (fun z ↦ z.get b) he
  · rwa [show b = j+1 by omega]

private def ruler (j : ℕ) : Segment (pathGraph (j+1)) j where
  vertex := Function.Embedding.refl _
  edge _ := pathGraph_adj.mpr (Or.inl rfl)

private lemma vertex_adj (p : Segment G j) {u v : Fin (j+1)} (h : (pathGraph (j+1)).Adj u v) :
    G.Adj (p.vertex u) (p.vertex v) := by
  have forward {b c : Fin (j+1)} (e : b.val+1 = c.val) : G.Adj (p.vertex b) (p.vertex c) := by
    have := p.adj (a := b.val) (by omega)
    simpa only [Segment.get, min_eq_left (show b.val ≤ j by omega), e,
      min_eq_left (show c.val ≤ j by omega)] using this
  exact (pathGraph_adj.mp h).elim forward (fun he ↦ (forward he).symm)

/-- Extensions of one given contiguous trace, with any prescribed amount
of the path on either side. -/
theorem slice_fiber_le [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ D)
    (U : Finset (Segment G j)) (q : Segment G i) (h : a+i ≤ j)
    (fix : ∀ p ∈ U, p.slice a i h = q) : U.card ≤ D^(j-i) := by
  classical
  let sub := (ruler j).slice a i h
  let val (p : Segment G j) : Fin (j+1) → V := p.vertex
  have he (p : Segment G j) (hp : p ∈ U) : trace sub val p = q.vertex := by
    funext b
    have hb : b.val ≤ i := by omega
    have eq := congrArg (fun z ↦ z.get b) (fix p hp)
    rw [Segment.get_slice p hb] at eq
    simpa only [trace,Function.comp_apply,val,sub,Segment.slice,Segment.ofSeq,ruler,
      Segment.get,Function.Embedding.coeFn_mk, Function.Embedding.refl_apply,min_eq_left hb,
      min_eq_left (show a+b.val ≤ j by omega)] using eq
  have hinj : Set.InjOn val U := fun p _ q _ e ↦ segment_ext fun b _ ↦ congrFun e _
  have bound := Read.trace_extensions (pathGraph_preconnected (j+1)) U val hinj D deg
    (fun p _ _ _ hadj ↦ vertex_adj p hadj) sub q.vertex
  rw [filter_eq_self.mpr he] at bound
  simpa using bound

/-- All ordered simple paths, or any subfamily, satisfy the walk bound. -/
theorem paths_card_le [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ D)
    (U : Finset (Segment G j)) : U.card ≤ Fintype.card V * D^j := by
  classical
  have fiber (v : V) : (U.filter fun p ↦ p.get 0 = v).card ≤ D^j := by
    let q : Segment G 0 := Segment.ofSeq (fun _ ↦ v) (by intros; omega) (by intros; omega)
    have b := slice_fiber_le (a := 0) deg (U.filter fun p ↦ p.get 0 = v) q (by omega) (by
      intro p hp
      apply segment_ext
      rintro b hb
      obtain rfl : b = 0 := by omega
      simpa [q] using (mem_filter.mp hp).2)
    simpa using b
  simpa [mul_comm] using card_le_mul_card_image_of_maps_to (s := U) (t := univ)
    (f := fun p ↦ p.get 0) (fun _ _ ↦ mem_univ _) (D^j) (fun v _ ↦ fiber v)

open Classical in
/-- The one-step upper bound for used prefixes does not lose a factor for
orientations or for the choice of a witness. -/
theorem card_le_prefixes [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ D)
    (U : Finset (Segment G (j+1))) : U.card ≤ D * (U.image initial).card := by
  classical
  apply card_le_mul_card_image
  intro q _
  simpa using slice_fiber_le (a := 0) deg (U.filter fun p ↦ initial p = q) q (by omega)
    (fun _ hp ↦ (mem_filter.mp hp).2)

end Erdos571.Local.Bounce
