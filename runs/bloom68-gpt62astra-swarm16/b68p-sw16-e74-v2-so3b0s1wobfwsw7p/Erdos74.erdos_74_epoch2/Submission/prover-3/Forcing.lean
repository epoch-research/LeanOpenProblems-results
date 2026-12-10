import Submission.GlobalHit
import Submission.P15Fault
import Submission.Cover
import Submission.P3Nesting
import Submission.Slow

/-! # A diverging profile forcing finite chromatic number -/

namespace E74
open SimpleGraph Filter
universe u

/-- There is a single divergent function with the property that all graphs
satisfying its local edge defect bounds are four-colorable. -/
theorem exists_enforcing_profile : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ {V : Type u} (G : SimpleGraph V),
    (∀ W : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f W.card ∧ ∃ c : V → Bool,
      ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → s(x,y) ∉ E → c x ≠ c y) → G.Colorable 4 := by
  classical
  let L (t : ℕ) := coverBound (radius (t+1)) (4*t+2)
  obtain ⟨f, hf, hslow⟩ := exists_slow (fun t => hitBound (L t) t)
  refine ⟨f, hf, ?_⟩
  intro V G hG
  have repair (t : ℕ) (X : Finset V) (hX : X.card ≤ 2*(t+1)) :
      ∃ (Y : Finset V) (c : V → Bool), Y.card ≤ 2*t ∧
        properOn G (ball G X (radius (t+1)) \ (Y : Set V)) c := by
    -- Bounded branching selects defects simultaneously for all tests of order ≤ L t.
    obtain ⟨E, hE, hsmall⟩ := localBipartize G (L t) t (fun W hW => by
      obtain ⟨E, hE, hc⟩ := hG W
      exact ⟨E, hE.trans (hslow t W.card hW), hc⟩)
    let T := X ∪ endpoints E
    have hY := card_endpoints_le E
    have hT : T.card ≤ 4*t+2 := (Finset.card_union_le ..).trans (by omega)
    have hbound : coverBound (radius (t+1)) T.card ≤ L t := by
      dsimp [L, coverBound]
      gcongr <;> omega
    -- After deleting E, the original ball is still covered from T: a walk
    -- that meets a deleted edge can stop instead at its first such endpoint.
    obtain ⟨c, hc⟩ := coverColor (G.deleteEdges (E : Set _)) (ball G X (radius (t+1))) T _
      (fun v hv => by
        obtain ⟨x, hx, p, hp⟩ := hv
        obtain ⟨z, hz, q, hq⟩ := lastFault E X hx p.reverse (by simpa using hp)
        exact ⟨z, Finset.mem_union.mpr hz, q, hq⟩)
      (fun W hW => by
        obtain ⟨c', hc'⟩ := hsmall W (hW.trans hbound)
        exact ⟨c', fun x hx y hy => hc' hx hy⟩)
    refine ⟨endpoints E, c, by omega, ?_⟩
    intro x y hx hy hxy
    exact hc x hx.1 y hy.1 (deleteEdges_adj.mpr ⟨hxy, fun he => hx.2 (endpoints_left he)⟩)
  -- The recursive shell coloring is uniform in the finite region; apply
  -- compactness for proper colorings of the whole graph by the four colors.
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro A hfin
  have hc₄ : A.coe.Colorable 4 := by
    obtain ⟨z, hz⟩ := colorable_finset_of_ball G repair hfin.toFinset
    let C : A.coe.Coloring (Bool × Bool) := Coloring.mk (fun v => z v.val) fun {x y} h =>
      hz (hfin.mem_toFinset.mpr x.2) (hfin.mem_toFinset.mpr y.2) (A.adj_sub h)
    simpa using C.colorable
  exact hc₄.some

end E74
