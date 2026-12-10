import FormalConjecturesUtil

/-!
# A four-coloring from short odd-walk transversals

For each scale `i`, suppose deleting `≤ i` edges kills all the odd closed
walks up to length `100*(i+2)^4`. Around the endpoints accumulated so far,
take the union of all balls of radius `i`. Consecutive differences of these
regions are bipartite: deleting the previous exceptional edges doesn't affect
the difference, but in the resulting graph the difference is covered by
`O(i^2)` balls, each of radius `i`. The connected components of such a cover
have small ambient radius. The parity of distance from a center for the
component therefore gives a proper two-coloring. We alternate pairs of colors
on the consecutive differences.
-/

open SimpleGraph

namespace Erdos74.Disproof

variable {V : Type*}

private lemma expand_walk {W : Type*} (K : SimpleGraph W) (H : SimpleGraph V)
    (f : W → V) (D : ℕ)
    (hedge : ∀ ⦃x y⦄, K.Adj x y → ∃ p : H.Walk (f x) (f y), p.length ≤ D)
    {x y : W} (p : K.Walk x y) : ∃ q : H.Walk (f x) (f y), q.length ≤ p.length * D := by
  induction p with
  | nil => exact ⟨Walk.nil, by simp⟩
  | cons hxy p ih =>
    obtain ⟨a, ha⟩ := hedge hxy
    obtain ⟨b, hb⟩ := ih
    exact ⟨a.append b, by
      simp only [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩

/-- A graph with no short odd closed walks is bipartite on any set
covered by a sufficiently small number of balls of sufficiently small radius. -/
private lemma bipartite_of_cover (H : SimpleGraph V) (S : Set V) (T : Finset V) (r L : ℕ)
    (cover : ∀ x ∈ S, ∃ c ∈ T, ∃ p : H.Walk c x, p.length ≤ r)
    (hlen : (4*r+4)*(T.card+1) ≤ L)
    (evenWalk : ∀ (v : V) (p : H.Walk v v), p.length ≤ L → Even p.length) :
    (H.induce S).IsBipartite := by
  classical
  have hcov (x : S) : ∃ c : T, ∃ p : H.Walk c.1 x.1, p.length ≤ r := by
    obtain ⟨c, hc, p, hp⟩ := cover x x.2
    exact ⟨⟨c,hc⟩, p, hp⟩
  choose cent to_v h_to_v using hcov
  let D := 2*r+1
  let K : SimpleGraph T := {
    Adj := fun c d => c ≠ d ∧ ∃ p : H.Walk c.1 d.1, p.length ≤ D
    symm := ⟨by
      rintro c d ⟨hn, p, hp⟩
      exact ⟨hn.symm, p.reverse, by simpa using hp⟩⟩
    loopless := ⟨by rintro c ⟨hn, _⟩; exact hn rfl⟩
  }
  have near {x y : S} (hxy : (H.induce S).Adj x y) : K.Reachable (cent x) (cent y) := by
    by_cases h : cent x = cent y
    · rw [h]
    · have hxy' : H.Adj x.1 y.1 := hxy
      apply Adj.reachable
      refine ⟨h, (to_v x).append (Walk.cons hxy' (to_v y).reverse), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse, D]
      have := h_to_v x
      have := h_to_v y
      omega
  let root (x : S) : T := Quot.out (K.connectedComponentMk (cent x) : K.ConnectedComponent)
  have root_walk (x : S) : ∃ p : H.Walk (root x).1 x.1, p.length ≤ T.card * D + r := by
    have h : K.Reachable (root x) (cent x) := ConnectedComponent.exact (Quot.out_eq _)
    obtain ⟨q, hq⟩ := h.exists_isPath
    have hq' : q.length ≤ T.card := le_of_lt (by simpa using hq.length_lt)
    obtain ⟨p, hp⟩ := expand_walk K H Subtype.val D (fun _ _ h => h.2) q
    exact ⟨p.append (to_v x), by
      simpa only [Walk.length_append] using
        Nat.add_le_add (hp.trans (Nat.mul_le_mul_right _ hq')) (h_to_v x)⟩
  choose w hw using root_walk
  refine ⟨Coloring.mk (fun x => ⟨(w x).length % 2, by omega⟩) ?_⟩
  intro x y hxy heq
  have hxy' : H.Adj x.1 y.1 := hxy
  have heq' := congrArg Fin.val heq
  have hr : root y = root x := congrArg Quot.out (ConnectedComponent.sound (near hxy).symm)
  let cycle : H.Walk (root x).1 (root x).1 := (w x).append
    (Walk.cons hxy' ((w y).reverse.copy rfl (congrArg Subtype.val hr)))
  have hcycle : cycle.length = (w x).length + (w y).length + 1 := by
    simp only [cycle, Walk.length_append, Walk.length_cons, Walk.length_reverse, Walk.length_copy]; omega
  have hshort : cycle.length ≤ L := by
    apply le_trans _ hlen
    have hx := hw x
    have hy := hw y
    rw [hcycle]
    dsimp [D] at hx hy
    nlinarith
  have he := evenWalk _ cycle hshort
  change (w x).length % 2 = (w y).length % 2 at heq'
  obtain ⟨k, hk⟩ := he
  omega

/-- Bipartite layers joined only to consecutive layers can be four-colored. -/
private lemma color_layers (G : SimpleGraph V) (C : ℕ → Set V)
    (hadj : ∀ i {x y}, x ∈ C i → G.Adj x y → y ∈ C (i + 1))
    (hbase : (G.induce (C 0)).Colorable 2)
    (hdiff : ∀ i, (G.induce (C (i+1) \ C i)).Colorable 2)
    (hout : (G.induce (⋃ i, C i)ᶜ).Colorable 2) : G.Colorable 4 := by
  classical
  let L : ℕ → Set V
    | 0 => C 0
    | i+1 => C (i+1) \ C i
  have hcol : ∀ i, (G.induce (L i)).Colorable 2 := by
    rintro (_|i)
    · exact hbase
    · exact hdiff i
  let U : Set V := ⋃ i, C i
  have hex {x : V} (hx : x ∈ U) : ∃ i, x ∈ C i := Set.mem_iUnion.mp hx
  let idx (x : U) := Nat.find (hex x.2)
  have hmem (x : U) : (x : V) ∈ C (idx x) := Nat.find_spec (hex x.2)
  have hleast (x : U) {i : ℕ} (hi : (x : V) ∈ C i) : idx x ≤ i := Nat.find_min' _ hi
  have hLayer (x : U) : (x : V) ∈ L (idx x) := by
    cases h : idx x with
    | zero => change (x : V) ∈ C 0; simpa only [h] using hmem x
    | succ i =>
      constructor
      · exact h ▸ hmem x
      · intro hxi
        have := hleast x hxi
        omega
  let part (x : U) : Fin 2 := (hcol (idx x)).some ⟨x, hLayer x⟩
  let inner (x : U) : Fin 2 × Fin 2 := (⟨idx x % 2, Nat.mod_lt _ (by decide)⟩, part x)
  have inner_ok {x y : U} (ha : G.Adj x y) : inner x ≠ inner y := by
    intro e
    have hn : idx x % 2 = idx y % 2 := congrArg (fun t : Fin 2 × Fin 2 => (t.1 : ℕ)) e
    have hxy := hleast y (hadj (idx x) (hmem x) ha)
    have hyx := hleast x (hadj (idx y) (hmem y) ha.symm)
    have he : idx x = idx y := by omega
    have e2 : part x = part y := congrArg Prod.snd e
    have diff {i j : ℕ} (hx : (x : V) ∈ L i) (hy : (y : V) ∈ L j) (h : i = j) :
        (hcol i).some ⟨x,hx⟩ ≠ (hcol j).some ⟨y,hy⟩ := by
      subst j
      exact (hcol i).some.valid ha
    exact diff (hLayer x) (hLayer y) he e2
  let outer (x : (Uᶜ : Set V)) : Fin 2 × Fin 2 := (0, hout.some x)
  let color (x : V) : Fin 2 × Fin 2 := if h : x ∈ U then inner ⟨x,h⟩ else outer ⟨x,h⟩
  have connected {x y : V} (hx : x ∈ U) (ha : G.Adj x y) : y ∈ U := by
    rcases hex hx with ⟨i,hi⟩
    exact Set.mem_iUnion.mpr ⟨i+1, hadj i hi ha⟩
  have ok {x y : V} (ha : G.Adj x y) : color x ≠ color y := by
    by_cases hx : x ∈ U
    · have hy := connected hx ha
      simpa only [color, dif_pos hx, dif_pos hy] using (inner_ok (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) ha)
    · have hy : y ∉ U := fun hy => hx (connected hy ha.symm)
      simp only [color, dif_neg hx, dif_neg hy]
      exact fun e => hout.some.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) ha (congrArg Prod.snd e)
  simpa using ((Coloring.mk color (fun {x y} ha => ok ha) : G.Coloring _).colorable)

/-- If deleted edges have endpoints in `F`, truncating at the first one
preserves proximity to `F`. -/
private lemma near_center_after_delete {G : SimpleGraph V} {F : Finset V}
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

/-- Exceptional edges hitting short odd walks at every scale imply a bounded
chromatic number. -/
theorem colorable_of_short_deletions (G : SimpleGraph V)
    (hit : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ x (p : (G.deleteEdges (E : Set (Sym2 V))).Walk x x),
        p.length ≤ 100*(i+2)^4 → Even p.length) : G.Colorable 4 := by
  classical
  choose E hc heven using hit
  let T (i : ℕ) : Finset V := (Finset.range (i+1)).biUnion fun j ↦ (E j).biUnion Sym2.toFinset
  have hsub : Monotone T := by
    intro i j hij v hv
    simp only [T, Finset.mem_biUnion, Finset.mem_range] at hv ⊢
    obtain ⟨k, hk, he⟩ := hv
    exact ⟨k, by omega, he⟩
  have hend (i : ℕ) {x y : V} (hxy : s(x,y) ∈ E i) : x ∈ T i := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i, by simp, Finset.mem_biUnion.mpr ⟨s(x,y), hxy, ?_⟩⟩
    simp
  have hcard (i : ℕ) : (T i).card ≤ (i+1)*(i*2) := by
    refine le_trans ?_ (b := (Finset.range (i+1)).card * (i*2)) (by simp)
    refine Finset.card_biUnion_le_card_mul _ _ _ fun j hj ↦ ?_
    calc
      _ ≤ (E j).card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ by
        rw [Sym2.card_toFinset]; split <;> omega
      _ ≤ i*2 := by
        have := hc j
        have := Finset.mem_range.mp hj
        omega
  let C (i : ℕ) : Set V := {x | ∃ c ∈ T i, ∃ p : G.Walk x c, p.length ≤ i}
  have center_mem {i x} (hx : x ∈ T i) : x ∈ C i := ⟨x, hx, .nil, Nat.zero_le _⟩
  apply color_layers G C
  · rintro i x y ⟨c, hc', p, hp⟩ hxy
    exact ⟨c, hsub (Nat.le_succ i) hc', p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · have hT0 : T 0 = ∅ := by simpa using hcard 0
    have hC0 : C 0 = ∅ := by ext x; simp [C, hT0]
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
    apply bipartite_of_cover H D (T (i+1)) (i+1) (100*(i+2)^4) _ _ (heven i)
    · intro x hx
      rcases hx.1 with ⟨c, hc', p, hp⟩
      have hends : ∀ {a b : V}, s(a,b) ∈ E i → a ∈ T (i+1) :=
        fun he ↦ hsub (Nat.le_succ i) (hend i he)
      obtain ⟨y, hy, q, hq⟩ := near_center_after_delete (E i) hends p hc'
      exact ⟨y, hy, q.reverse, by simpa using hq.trans hp⟩
    · calc
        _ ≤ (4*(i+1)+4)*(((i+1)+1)*((i+1)*2)+1) := by gcongr; exact hcard _
        _ ≤ _ := by ring_nf; omega
  · apply two_colorable_iff_forall_loop_even.mpr
    intro u w
    let i := w.length
    let H := G.deleteEdges (↑(E i) : Set (Sym2 V))
    let O := (⋃ j, C j)ᶜ
    let φ : G.induce O →g H := {
      toFun := Subtype.val
      map_rel' := fun {a b} hab ↦ deleteEdges_adj.mpr
        ⟨hab, fun he ↦ a.2 (Set.mem_iUnion.mpr ⟨i, center_mem (hend i he)⟩)⟩ }
    have hl : (w.map φ).length ≤ 100*(i+2)^4 := by
      rw [Walk.length_map]; change i ≤ _; ring_nf; omega
    simpa using heven i u.val (w.map φ) hl

end Erdos74.Disproof
