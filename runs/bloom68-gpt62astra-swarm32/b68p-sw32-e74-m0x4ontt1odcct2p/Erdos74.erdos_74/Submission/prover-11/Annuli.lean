import Submission.Ends
import Submission.Palette
import Submission.BallCover

/-! # Four colors from sparse transversals of short odd walks -/

namespace E74Work

open SimpleGraph

variable {V : Type*}

/-- Truncate a walk as soon as it reaches the endpoints of a deleted edge. -/
private theorem near_center_after_delete {G : SimpleGraph V} {F : Finset V}
    (E : Finset (Sym2 V)) (hend : ∀ {a b : V}, s(a,b) ∈ E → a ∈ F)
    {x c : V} (p : G.Walk x c) (hc : c ∈ F) :
    ∃ y ∈ F, ∃ q : (G.deleteEdges (↑E : Set (Sym2 V))).Walk x y, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hc, .nil, le_rfl⟩
  | @cons a b c hab q ih =>
    by_cases he : s(a,b) ∈ E
    · exact ⟨a, hend he, .nil, Nat.zero_le _⟩
    · obtain ⟨y, hy, r, hr⟩ := ih hc
      exact ⟨y, hy, r.cons (deleteEdges_adj.mpr ⟨hab, he⟩), Nat.succ_le_succ hr⟩

/-- A polynomial scale large enough for the subgraph covered by the next layer's balls. -/
def scale (i : ℕ) : ℕ := 100*(i+2)^4

/-- If at each scale one can meet all short odd walks by deleting very few edges, then
all vertices admit a common proper coloring with four colors. -/
theorem four_of_cuts (G : SimpleGraph V) (hcut : ∀ i : ℕ, ∃ E : Finset (Sym2 V),
    E.card ≤ i ∧ ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
      p.length ≤ scale i → Even p.length) : G.Colorable 4 := by
  classical
  choose E hcardE heven using hcut
  let T := centers E
  have hcard := card_centers_le hcardE
  have hzero : T 0 = ∅ := Finset.card_eq_zero.mp (by have := hcard 0; simpa [T] using this)
  have hsub : Monotone T := centers_mono E
  have hend (i : ℕ) {a b : V} (he : s(a,b) ∈ E i) : a ∈ T i :=
    end_mem_centers le_rfl he (Sym2.mem_mk_left ..)
  let C (i : ℕ) : Set V := {x | ∃ c ∈ T i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ T i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  apply layeredColorable G C
  · rintro i x y ⟨c, hc, p, hp⟩ hxy
    exact ⟨c, hsub (Nat.le_succ i) hc, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hC0 : C 0 = ∅ := by ext x; simp [C, hzero]
    rw [hC0]
    exact SimpleGraph.Colorable.of_isEmpty 2
  · intro i
    let D := C (i+1) \ C i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    have hle : G.induce D ≤ H.induce D := by
      intro a b hab
      exact deleteEdges_adj.mpr ⟨hab, fun he ↦ a.2.2 (center_mem (hend i he))⟩
    apply SimpleGraph.Colorable.mono_left hle
    apply covered_bipartite H D (T (i+1)) (i+1) (scale i) _ _ (heven i)
    · intro x hx
      rcases hx.1 with ⟨c, hc, p, hp⟩
      have hends : ∀ {a b : V}, s(a,b) ∈ E i → a ∈ T (i+1) :=
        fun he ↦ hsub (Nat.le_succ i) (hend i he)
      obtain ⟨y, hy, q, hq⟩ := near_center_after_delete (E i) hends p hc
      exact ⟨y, hy, q.reverse, by simpa using hq.trans hp⟩
    · calc
        (4*(i+1)+4)*((T (i+1)).card+1) ≤ (4*(i+1)+4)*((i+1)*((i+1)+1)+1) := by
          gcongr
          exact hcard (i+1)
        _ ≤ scale i := by unfold scale; ring_nf; omega
  · apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
    intro u w
    let i := w.length
    let H := G.deleteEdges (E i : Set (Sym2 V))
    let O := (⋃ j, C j)ᶜ
    let φ : G.induce O →g H := {
      toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr
        ⟨hab, fun he ↦ a.2 (Set.mem_iUnion.mpr ⟨i, center_mem (hend i he)⟩)⟩ }
    have hl : (w.map φ).length ≤ scale i := by
      rw [Walk.length_map]; change i ≤ _; unfold scale; ring_nf; omega
    simpa using heven i u.val (w.map φ) hl

end E74Work
