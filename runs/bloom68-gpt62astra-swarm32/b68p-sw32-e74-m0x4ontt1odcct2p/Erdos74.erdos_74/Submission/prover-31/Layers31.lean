import Submission.OddRoot31
import Submission.Scales31

/-! # Coloring the annuli around the short odd-walk transversals -/
namespace Erdos74.Disproof
open SimpleGraph
variable {V : Type*}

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

theorem sparse_short_implies_colorable (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (E i).card ≤ i)
    (heven : ∀ i x (p : (G.deleteEdges (↑(E i) : Set (Sym2 V))).Walk x x),
      p.length ≤ 100*(i+2)^4 → Even p.length) : G.Colorable 4 := by
  classical
  let T := centers E
  let C (i : ℕ) : Set V := {x | ∃ c ∈ T i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ T i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  have hsub : Monotone T := centers_mono E
  apply layeredColorable G C
  · rintro i x y ⟨c, hc, p, hp⟩ hxy
    exact ⟨c, hsub (Nat.le_succ i) hc, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hC0 : C 0 = ∅ := by ext x; simp [C, T, centers_zero hcard]
    rw [hC0]
    exact SimpleGraph.Colorable.of_isEmpty 2
  · intro i
    let D := C (i+1) \ C i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    let φ : G.induce D →g H := ⟨Subtype.val, fun {a b} hab ↦ deleteEdges_adj.mpr
      ⟨hab, fun hmem ↦ a.2.2 (center_mem (left_mem_centers hmem))⟩⟩
    apply bip_of_ball_cover31 φ (T (i+1)) (r := i+1) (L := 100*(i+2)^4) _ _ (heven i)
    · rintro ⟨x, hx, _⟩
      rcases hx with ⟨c, hc, p, hp⟩
      have hends : ∀ {a b : V}, s(a,b) ∈ E i → a ∈ T (i+1) :=
        fun he ↦ hsub (Nat.le_succ i) (left_mem_centers he)
      obtain ⟨y, hy, q, hq⟩ := near_center_after_delete (E i) hends p hc
      exact ⟨⟨y, hy⟩, q.reverse, by simpa using hq.trans hp⟩
    · calc
        _ ≤ (2*(i+1)+1)*(2*((i+1)*((i+1)+1))+1) := by gcongr; exact card_centers hcard _
        _ ≤ _ := by ring_nf; omega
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
