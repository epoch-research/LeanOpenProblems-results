import Submission.BallCover30
import Submission.Palette30
import Submission.Defs30

/-! Partition into annuli about the sparse short odd walk transversals. -/

namespace Erdos74.Disproof
open SimpleGraph
variable {V : Type*}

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

theorem fourColor {G : SimpleGraph V} (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V),
      E.card ≤ i ∧ ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
      p.length ≤ 100*(i+2)^4 → Even p.length) : G.Colorable 4 := by
  classical
  choose E hcount heven using h
  let C (i : ℕ) : Set V := {x | ∃ c ∈ centers E i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ centers E i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  have nxt (i) : centers E i ⊆ centers E (i+1) := centers_mono E (Nat.le_succ i)
  apply layeredColorable G C
  · rintro i x y ⟨c, hc, p, hp⟩ hxy
    exact ⟨c, nxt i hc, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hzero : centers E 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (card_centers hcount 0))
    have hC0 : C 0 = ∅ := by ext x; simp [C, hzero]
    rw [hC0]
    exact SimpleGraph.Colorable.of_isEmpty 2
  · intro i
    let D := C (i+1) \ C i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    have hle : G.induce D ≤ H.induce D := by
      intro a b hab
      apply deleteEdges_adj.mpr
      exact ⟨hab, fun hmem ↦ a.2.2 (center_mem (left_mem_centers hmem))⟩
    apply SimpleGraph.Colorable.mono_left hle
    apply cover_bipartite (r := i + 1) (F := centers E (i+1))
    · rintro ⟨x, hx⟩
      rcases hx.1 with ⟨c, hc, p, hp⟩
      have hends : ∀ {a b : V}, s(a,b) ∈ E i → a ∈ centers E (i+1) :=
        fun he ↦ nxt i (left_mem_centers he)
      obtain ⟨y, hy, q, hq⟩ := near_center_after_delete (E i) hends p hc
      exact ⟨⟨y, hy⟩, q.reverse, by simpa using hq.trans hp⟩
    · intro x w hw
      apply heven i x w (hw.trans ?_)
      calc (2*(i+1)+1)*(2*(centers E (i+1)).card+1)
          ≤ (2*(i+1)+1)*(2*((i+1)*((i+1)+1))+1) := by gcongr; exact card_centers hcount _
        _ ≤ 100*(i+2)^4 := by ring_nf; omega
  · apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
    intro u w
    let i := w.length
    let H := G.deleteEdges (↑(E i) : Set (Sym2 V))
    let O := (⋃ j, C j)ᶜ
    let φ : G.induce O →g H := {
      toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr
        ⟨hab, fun he ↦ a.2 (Set.mem_iUnion.mpr ⟨i, center_mem (left_mem_centers he)⟩)⟩ }
    have hl : (w.map φ).length ≤ 100*(i+2)^4 := by
      rw [Walk.length_map]; change i ≤ _; ring_nf; omega
    simpa using heven i u.val (w.map φ) hl

end Erdos74.Disproof
