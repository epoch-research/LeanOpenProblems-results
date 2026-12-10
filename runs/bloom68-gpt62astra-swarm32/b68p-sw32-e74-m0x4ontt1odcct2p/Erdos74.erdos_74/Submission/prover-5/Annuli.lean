import Submission.BallCover
import Submission.Palette

/-! # Four-coloring from a sequence of sparse transversals -/

namespace Erdos74.Disproof
open SimpleGraph
variable {V : Type*}

private noncomputable def endpoints (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

private theorem card_endpoints (F : Finset (Sym2 V)) : (endpoints F).card ≤ F.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

private theorem left_mem_endpoints {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) :
    x ∈ endpoints F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

/-- A path towards a center, after deleting edges with endpoints in the center set, can
be truncated so that it still ends at a (possibly different) center. -/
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

def stage (i : ℕ) := 100*(i+2)^4

/-- Cover the graph by increasingly thick neighborhoods of all previous transversal
endpoints. Each annulus is bipartite, as is the exterior. -/
theorem colorable_of_short_deletions (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hc : ∀ i, (E i).card ≤ i)
    (heven : ∀ i x (p : (G.deleteEdges (↑(E i) : Set (Sym2 V))).Walk x x),
      p.length ≤ stage i → Even p.length) : G.Colorable 4 := by
  classical
  let T : ℕ → Finset V := Nat.rec (endpoints (E 0)) (fun i s => s ∪ endpoints (E (i+1)))
  have hsub (i : ℕ) : T i ⊆ T (i+1) := Finset.subset_union_left
  have hend (i : ℕ) {x y : V} (h : s(x,y) ∈ E i) : x ∈ T i := by
    cases i with
    | zero => exact left_mem_endpoints h
    | succ i => exact Finset.mem_union_right _ (left_mem_endpoints h)
  have hcard (i : ℕ) : (T i).card ≤ i*(i+1) := by
    induction i with
    | zero => exact (card_endpoints _).trans (by have := hc 0; omega)
    | succ i ih =>
      calc
        _ ≤ (T i).card + (endpoints (E (i+1))).card := Finset.card_union_le _ _
        _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih ((card_endpoints _).trans (Nat.mul_le_mul_right _ (hc _)))
        _ = _ := by ring
  let C (i : ℕ) : Set V := {x | ∃ c ∈ T i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ T i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  apply layeredColorable G C
  · rintro i x y ⟨c, ht, p, hp⟩ hxy
    exact ⟨c, hsub i ht, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hzero : T 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard 0))
    have hC0 : C 0 = ∅ := by ext x; simp [C, hzero]
    rw [hC0]
    exact SimpleGraph.Colorable.of_isEmpty 2
  · intro i
    let D := C (i+1) \ C i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    have hle : G.induce D ≤ H.induce D := by
      intro a b hab
      apply deleteEdges_adj.mpr
      exact ⟨hab, fun hmem ↦ a.2.2 (center_mem (hend i hmem))⟩
    apply SimpleGraph.Colorable.mono_left hle
    apply cover_bipartite (r := i + 1) (F := T (i+1))
    · intro x
      rcases x.2.1 with ⟨c, hc', p, hp⟩
      have hends : ∀ {a b : V}, s(a,b) ∈ E i → a ∈ T (i+1) :=
        fun he ↦ hsub i (hend i he)
      obtain ⟨y, hy, q, hq⟩ := near_center_after_delete (E i) hends p hc'
      exact ⟨⟨y, hy⟩, q.reverse, by simpa using hq.trans hp⟩
    · intro x w hw
      apply heven i x w (hw.trans ?_)
      calc (2*(i+1)+1)*(2*(T (i+1)).card+1)
          ≤ (2*(i+1)+1)*(2*((i+1)*(i+1+1))+1) := by gcongr; exact hcard (i+1)
        _ ≤ stage i := by unfold stage; ring_nf; omega
  · apply two_colorable_iff_forall_loop_even.mpr
    intro u w
    let i := w.length
    let H := G.deleteEdges (↑(E i) : Set (Sym2 V))
    let O := (⋃ j, C j)ᶜ
    let φ : G.induce O →g H := {
      toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr
        ⟨hab, fun he ↦ a.2 (Set.mem_iUnion.mpr ⟨i, center_mem (hend i he)⟩)⟩ }
    have hl : (w.map φ).length ≤ stage i := by
      rw [Walk.length_map]; change i ≤ _; unfold stage; ring_nf; omega
    simpa using heven i u.val (w.map φ) hl
end Erdos74.Disproof
