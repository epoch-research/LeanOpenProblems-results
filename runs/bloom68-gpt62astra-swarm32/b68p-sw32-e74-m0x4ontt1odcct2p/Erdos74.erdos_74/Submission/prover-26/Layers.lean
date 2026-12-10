import Submission.BallCover

/-! # Four-coloring by concentric bipartite layers -/

open SimpleGraph

namespace Erdos74.Disproof

variable {V : Type*}

/-- Vertices incident with an exceptional edge. -/
private noncomputable def edgeEndpoints (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

private theorem card_edgeEndpoints (F : Finset (Sym2 V)) : (edgeEndpoints F).card ≤ F.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

private theorem left_mem_edgeEndpoints {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) :
    x ∈ edgeEndpoints F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

/-- The cumulative set of endpoints through scale `i`. -/
private noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact Nat.rec (edgeEndpoints (E 0)) fun i s => s ∪ edgeEndpoints (E (i+1))

private theorem centers_mono (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

private theorem left_mem_centers {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V}
    (h : s(x,y) ∈ E i) : x ∈ centers E i := by
  classical
  have he := left_mem_edgeEndpoints h
  cases i with
  | zero => exact he
  | succ i => exact Finset.subset_union_right he

private theorem card_centers {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (centers E i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_edgeEndpoints (E 0)).trans (by have := hc 0; omega)
  | succ i ih =>
    calc
      _ ≤ (centers E i).card + (edgeEndpoints (E (i+1))).card := Finset.card_union_le _ _
      _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih ((card_edgeEndpoints _).trans (Nat.mul_le_mul_right _ (hc _)))
      _ = _ := by ring

/-- A graph with bipartite layers, with no edge skipping a layer, can be colored with
alternating pairs of colors. The subgraph outside all layers is disconnected from them. -/
private theorem layeredColorable (G : SimpleGraph V) (B : ℕ → Set V)
    (nbr : ∀ {i x y}, x ∈ B i → G.Adj x y → y ∈ B (i+1))
    (base : (G.induce (B 0)).Colorable 2)
    (step : ∀ i, (G.induce (B (i+1) \ B i)).Colorable 2)
    (outc : (G.induce (⋃ i, B i)ᶜ).Colorable 2) : G.Colorable 4 := by
  classical
  let U : Set V := ⋃ i, B i
  let existsLevel (x : U) : ∃ n, x.val ∈ B n := Set.mem_iUnion.mp x.property
  let lev (x : U) : ℕ := Nat.find (existsLevel x)
  have atLev (x : U) : (x : V) ∈ B (lev x) := Nat.find_spec (existsLevel x)
  let band : ℕ → Set V
    | 0 => B 0
    | i+1 => B (i+1) \ B i
  have hb (i : ℕ) : (G.induce (band i)).Colorable 2 := by
    cases i with
    | zero => exact base
    | succ i => exact step i
  have inBand (x : U) : (x : V) ∈ band (lev x) := by
    cases e : lev x with
    | zero => simpa [band, e] using atLev x
    | succ i =>
      refine ⟨by simpa [e] using atLev x, ?_⟩
      exact Nat.find_min (existsLevel x) (show i < lev x by omega)
  let c (i : ℕ) (x : V) : Fin 2 :=
    if h : x ∈ band i then (hb i).some ⟨x,h⟩ else 0
  have hc (i : ℕ) {x y : V} (hx : x ∈ band i) (hy : y ∈ band i) (hxy : G.Adj x y) :
      c i x ≠ c i y := by
    simpa [c, hx, hy] using (hb i).some.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) hxy
  let color (x : U) : Fin 4 :=
    ⟨2 * (lev x % 2) + (c (lev x) x).val, by have := (c (lev x) x).isLt; omega⟩
  have jump {x y : U} (hxy : G.Adj x.val y.val) : lev y ≤ lev x + 1 :=
    Nat.find_min' _ (nbr (atLev x) hxy)
  have valid {x y : U} (hxy : G.Adj x.val y.val) : color x ≠ color y := by
    intro heq
    have eqval := congrArg Fin.val heq
    change 2 * (lev x % 2) + (c (lev x) x).val = 2 * (lev y % 2) + (c (lev y) y).val at eqval
    have h1 := jump hxy
    have h2 := jump hxy.symm
    have hx2 := (c (lev x) x).isLt
    have hy2 := (c (lev y) y).isLt
    have hl : lev x = lev y := by omega
    have hine : (y : V) ∈ band (lev x) := hl ▸ inBand y
    apply hc (lev x) (inBand x) hine hxy
    exact Fin.ext (by rw [← hl] at eqval; omega)
  let co := outc.some
  let global (x : V) : Fin 4 := if hx : x ∈ U then color ⟨x,hx⟩ else (co ⟨x,hx⟩).castLE (by decide)
  refine ⟨Coloring.mk global fun {x y} hxy ↦ ?_⟩
  have stable {a b : V} (ha : a ∈ U) (hab : G.Adj a b) : b ∈ U := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨_, nbr hi hab⟩
  by_cases hx : x ∈ U
  · have hy := stable hx hxy
    simpa only [global, dif_pos hx, dif_pos hy] using (valid (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) hxy)
  · have hy : y ∉ U := fun hy ↦ hx (stable hy hxy.symm)
    simp only [global, dif_neg hx, dif_neg hy]
    intro heq
    exact co.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) hxy (Fin.ext (congrArg (@Fin.val 4) heq))

/-- When a path to a center meets a deleted edge, its first endpoint is already a center. -/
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

/-- If at each scale `i` all the short odd closed walks can be hit with `i` edges,
the graph is four-colorable. -/
theorem colorable_of_short_deletions (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hsize : ∀ i, (E i).card ≤ i)
    (heven : ∀ i x (p : (G.deleteEdges (↑(E i) : Set (Sym2 V))).Walk x x),
      p.length ≤ 100*(i+2)^4 → Even p.length) : G.Colorable 4 := by
  classical
  let T := centers E
  let C (i : ℕ) : Set V := {x | ∃ c ∈ T i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ T i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  apply layeredColorable G C
  · rintro i x y ⟨c, hc, p, hp⟩ hxy
    exact ⟨c, centers_mono E (Nat.le_succ i) hc, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hzero : T 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (card_centers hsize 0))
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
    apply cover_bipartite (r := i + 1) (F := T (i+1))
    · intro x
      rcases x.2.1 with ⟨c, hc, p, hp⟩
      have hends : ∀ {a b : V}, s(a,b) ∈ E i → a ∈ T (i+1) :=
        fun he ↦ centers_mono E (Nat.le_succ i) (left_mem_centers he)
      obtain ⟨y, hy, q, hq⟩ := near_center_after_delete (E i) hends p hc
      exact ⟨⟨y,hy⟩, q.reverse, by simpa using hq.trans hp⟩
    · intro x w hw
      apply heven i x w (hw.trans ?_)
      calc (2*(i+1)+1)*(2*(T (i+1)).card+1)
          ≤ (2*(i+1)+1)*(2*((i+1)*((i+1)+1))+1) := by gcongr; exact card_centers hsize _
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
