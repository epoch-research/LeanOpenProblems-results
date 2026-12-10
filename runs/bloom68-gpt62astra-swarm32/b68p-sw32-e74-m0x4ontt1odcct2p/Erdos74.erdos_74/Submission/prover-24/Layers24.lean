import Submission.Ball24
import Submission.Palette24
/-! Coloring using neighborhoods of the exceptional edge endpoints. -/

open SimpleGraph
namespace Erdos74.Disproof
variable {V : Type*}

private noncomputable def centers (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical
  exact (Finset.range (i+1)).biUnion fun j ↦ (E j).biUnion Sym2.toFinset

private theorem mem_centers {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (he : s(x,y) ∈ E i) : x ∈ centers E i := by
  classical
  simp only [centers, Finset.mem_biUnion, Finset.mem_range, Sym2.mem_toFinset]
  exact ⟨i, by omega, s(x,y), he, by simp⟩

private theorem centers_mono (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  classical
  intro i j hij v hv
  simp only [centers, Finset.mem_biUnion, Finset.mem_range] at hv ⊢
  obtain ⟨k, hk, he⟩ := hv
  exact ⟨k, by omega, he⟩

private theorem card_centers (E : ℕ → Finset (Sym2 V)) (hc : ∀ i, (E i).card ≤ i)
    (i : ℕ) : (centers E i).card ≤ (i+1) * (i*2) := by
  classical
  unfold centers
  refine le_trans ?_ (b := (Finset.range (i+1)).card * (i*2)) (by simp)
  apply Finset.card_biUnion_le_card_mul
  intro j hj
  calc
    _ ≤ (E j).card * 2 := Finset.card_biUnion_le_card_mul (E j) Sym2.toFinset 2 fun e _ ↦ by
      rw [Sym2.card_toFinset]; split <;> omega
    _ ≤ i*2 := by
      have hj' : j < i+1 := Finset.mem_range.mp hj
      have := hc j
      omega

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

/-- Globally sparse transversals for all short odd walks imply four-colorability. -/
theorem color_of_trans {G : SimpleGraph V} (E : ℕ → Finset (Sym2 V)) (hc : ∀ i, (E i).card ≤ i)
    (heven : ∀ i x (p : (G.deleteEdges (↑(E i) : Set (Sym2 V))).Walk x x),
      p.length ≤ 100*(i+2)^4 → Even p.length) : G.Colorable 4 := by
  classical
  let T := centers E
  have hcard (i : ℕ) : (T i).card ≤ (i+1)*(i*2) := card_centers E hc i
  have hzero : T 0 = ∅ := by simpa using hcard 0
  let C (i : ℕ) : Set V := {x | ∃ c ∈ T i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ T i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  apply layeredColorable G C
  · rintro i x y ⟨c, hc', p, hp⟩ hxy
    exact ⟨c, centers_mono E (Nat.le_succ i) hc', p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hC0 : C 0 = ∅ := by ext x; simp [C, hzero]
    rw [hC0]
    exact SimpleGraph.Colorable.of_isEmpty 2
  · intro i
    let D := C (i+1) \ C i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    have hle : G.induce D ≤ H.induce D := by
      intro a b hab
      apply deleteEdges_adj.mpr
      exact ⟨hab, fun hmem ↦ a.2.2 (center_mem (mem_centers hmem))⟩
    apply SimpleGraph.Colorable.mono_left hle
    apply cover_bipartite (r := i+1) (F := T (i+1))
    · intro x
      rcases x.2.1 with ⟨c, hc', p, hp⟩
      have hends : ∀ {a b : V}, s(a,b) ∈ E i → a ∈ T (i+1) :=
        fun he ↦ centers_mono E (Nat.le_succ i) (mem_centers he)
      obtain ⟨y, hy, q, hq⟩ := near_center_after_delete (E i) hends p hc'
      exact ⟨⟨y, hy⟩, q.reverse, by simpa using hq.trans hp⟩
    · intro x w hw
      apply heven i x w (hw.trans ?_)
      calc (2*(i+1)+1)*(2*(T (i+1)).card+1)
          ≤ (2*(i+1)+1)*(2*((i+1+1)*((i+1)*2))+1) := by gcongr; exact hcard _
        _ ≤ 100*(i+2)^4 := by ring_nf; omega
  · apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
    intro u w
    let i := w.length
    let H := G.deleteEdges (↑(E i) : Set (Sym2 V))
    let O := (⋃ j, C j)ᶜ
    let φ : G.induce O →g H := {
      toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr
        ⟨hab, fun he ↦ a.2 (Set.mem_iUnion.mpr ⟨i, center_mem (mem_centers he)⟩)⟩ }
    have hl : (w.map φ).length ≤ 100*(i+2)^4 := by
      rw [Walk.length_map]; change i ≤ _; ring_nf; omega
    simpa using heven i u.val (w.map φ) hl

end Erdos74.Disproof
