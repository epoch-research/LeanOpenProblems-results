import Submission.Cover
import Submission.Residual

/-! # Coloring by successive bipartite neighborhoods -/

namespace Erdos74.Disproof
open SimpleGraph
variable {V : Type*}

/-- Color consecutive layers from alternating palettes of size two. -/
theorem color_layers (G : SimpleGraph V) (B : ℕ → Set V)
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
      exact ⟨by simpa [e] using atLev x, Nat.find_min (existsLevel x) (show i < lev x by omega)⟩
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

private noncomputable def endCenters (E : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical
  exact (Finset.range (i+1)).biUnion fun j ↦ (E j).biUnion Sym2.toFinset

private theorem mem_endCenters {E : ℕ → Finset (Sym2 V)} {i j : ℕ} (h : j ≤ i)
    {x y : V} (he : s(x,y) ∈ E j) : x ∈ endCenters E i := by
  classical
  simp only [endCenters, Finset.mem_biUnion, Finset.mem_range, Sym2.mem_toFinset]
  exact ⟨j, by omega, s(x,y), he, by simp⟩

private theorem endCenters_mono (E : ℕ → Finset (Sym2 V)) : Monotone (endCenters E) := by
  classical
  intro i j hij v hv
  simp only [endCenters, Finset.mem_biUnion, Finset.mem_range] at hv ⊢
  obtain ⟨k, hk, he⟩ := hv
  exact ⟨k, by omega, he⟩

private theorem card_endCenters_le (E : ℕ → Finset (Sym2 V)) (hc : ∀ i, (E i).card ≤ i)
    (i : ℕ) : (endCenters E i).card ≤ (i+1) * (i*2) := by
  classical
  unfold endCenters
  refine le_trans ?_ (b := (Finset.range (i+1)).card * (i*2)) (by simp)
  apply Finset.card_biUnion_le_card_mul
  intro j hj
  calc
    _ ≤ (E j).card * 2 := Finset.card_biUnion_le_card_mul (E j) Sym2.toFinset 2 fun e _ ↦ by
      rw [Sym2.card_toFinset]; split <;> omega
    _ ≤ i * 2 := by have hj' := Finset.mem_range.mp hj; have := hc j; omega

private theorem truncate_to_center {G : SimpleGraph V} {E : Set (Sym2 V)} {C : Set V}
    (he : ∀ ⦃x y : V⦄, s(x,y) ∈ E → x ∈ C)
    {x y : V} (p : G.Walk x y) (hy : y ∈ C) :
    ∃ z ∈ C, ∃ q : (G.deleteEdges E).Walk x z, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hy, .nil, le_rfl⟩
  | @cons a b c h p ih =>
    by_cases hab : s(a,b) ∈ E
    · exact ⟨a, he hab, .nil, Nat.zero_le _⟩
    · obtain ⟨z, hz, q, hq⟩ := ih hy
      exact ⟨z, hz, .cons (deleteEdges_adj.mpr ⟨h, hab⟩) q, Nat.succ_le_succ hq⟩

def radius18 (i : ℕ) := 100 * (i+2)^4

/-- Sparse transversals for short odd walks at every scale imply a bounded coloring. -/
theorem color_of_sparse_transversals (G : SimpleGraph V) (h : ∀ i, ∃ E : Finset (Sym2 V),
    E.card ≤ i ∧ ∀ x (w : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
      w.length ≤ radius18 i → Even w.length) : G.Colorable 4 := by
  classical
  choose E hcard heven using h
  let T := endCenters E
  let C (i : ℕ) : Set V := {x | ∃ c ∈ T i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ T i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  apply color_layers G C
  · rintro i x y ⟨c, hc, p, hp⟩ hxy
    exact ⟨c, endCenters_mono E (Nat.le_succ i) hc, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hz : T 0 = ∅ := by simpa [T] using card_endCenters_le E hcard 0
    have hz' : C 0 = ∅ := by ext x; simp [C, hz]
    rw [hz']; exact Colorable.of_isEmpty 2
  · intro i
    let D := C (i+1) \ C i
    let H := G.deleteEdges (E i : Set (Sym2 V))
    have away : ∀ x ∈ D, ∀ y ∈ D, s(x,y) ∉ (E i : Set (Sym2 V)) := by
      intro x hx y _ he
      exact hx.2 (center_mem (mem_endCenters (E := E) (i := i) (le_refl _) he))
    change (G.induce D).Colorable 2
    rw [← induce_after_deleting_elsewhere G D _ away]
    apply bip_covered H D (T (i+1)) (i+1)
    · intro x
      obtain ⟨c, hc, p, hp⟩ := x.prop.1
      have hends : ∀ {a b : V}, s(a,b) ∈ (E i : Set (Sym2 V)) → a ∈ (T (i+1) : Set V) :=
        fun hmem => mem_endCenters (Nat.le_succ i) hmem
      obtain ⟨y, hy, q, hq⟩ := truncate_to_center @hends p hc
      exact ⟨⟨y,hy⟩, q.reverse, by simpa using hq.trans hp⟩
    · intro x w hw
      apply heven i x w (hw.trans ?_)
      calc (4*(i+1)+4)*((T (i+1)).card+1) ≤
          (4*(i+1)+4)*(((i+1)+1)*((i+1)*2)+1) := by gcongr; exact card_endCenters_le E hcard _
        _ ≤ radius18 i := by unfold radius18; ring_nf; omega
  · apply residual_bipartite G _ E radius18
    · intro n; exact ⟨n, by unfold radius18; ring_nf; omega⟩
    · intro i x hx y _ he
      exact hx (Set.mem_iUnion.mpr ⟨i, center_mem (mem_endCenters (E := E) (le_refl i) he)⟩)
    · exact heven

end Erdos74.Disproof
