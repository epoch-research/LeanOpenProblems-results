import FormalConjecturesUtil

/-! # Sparse exceptional edges and bipartite layers -/

open SimpleGraph

namespace Erdos74
variable {V : Type*}

/-- With no short odd closed walks, the radius-`r` neighborhood of one vertex is
2-colorable: color it by the parity of the distance from the vertex. -/
private theorem color_one_ball (G : SimpleGraph V) (a : V) (r : ℕ)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ 2*r+1 → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y}, (∃ p : G.Walk a x, p.length ≤ r) →
      (∃ p : G.Walk a y, p.length ≤ r) → G.Adj x y → c x ≠ c y := by
  refine ⟨fun x ↦ ⟨G.dist a x % 2, by omega⟩, ?_⟩
  rintro x y ⟨p, hp⟩ ⟨q, hq⟩ e heq
  obtain ⟨p', hlenp⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨q', hlenq⟩ := q.reachable.exists_walk_length_eq_dist
  have hd1 := G.dist_le p
  have hd2 := G.dist_le q
  have hh := h a ((p'.concat e).append q'.reverse) (by
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hlenp, hlenq]
    omega)
  rcases hh with ⟨m, hm⟩
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hlenp, hlenq] at hm
  have hEq := congrArg Fin.val heq
  change G.dist a x % 2 = G.dist a y % 2 at hEq
  omega

/-- A union of bounded-radius balls around finitely many centers can be properly
2-colored if the graph has no short odd closed walk. If two centers are near,
absorb one into an enlarged ball around the other; otherwise color separately. -/
theorem color_union_balls (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ (2*r+1)*3^S.card → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y}, (∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r) →
      (∃ a ∈ S, ∃ p : G.Walk a y, p.length ≤ r) → G.Adj x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    by_cases hclose : ∃ b ∈ S, ∃ p : G.Walk b a, p.length ≤ 2*r+1
    · obtain ⟨b, hb, p, hp⟩ := hclose
      have hbound : (2*(3*r+1)+1)*3^S.card = (2*r+1)*3^(S.card+1) := by
        rw [pow_succ]; ring
      obtain ⟨c, hc⟩ := ih (3*r+1) (by rw [hbound]; exact h)
      have hsub : ∀ {x : V}, (∃ v ∈ insert a S, ∃ q : G.Walk v x, q.length ≤ r) →
          ∃ v ∈ S, ∃ q : G.Walk v x, q.length ≤ 3*r+1 := by
        rintro x ⟨v, hv, q, hq⟩
        rcases Finset.mem_insert.mp hv with rfl | hs
        · exact ⟨b, hb, p.append q, by rw [Walk.length_append]; omega⟩
        · exact ⟨v, hs, q, by omega⟩
      exact ⟨c, fun hx hy ↦ hc (hsub hx) (hsub hy)⟩
    · have hsmall : 2*r+1 ≤ (2*r+1)*3^(S.card+1) := Nat.le_mul_of_pos_right _ (by positivity)
      obtain ⟨d, hd⟩ := color_one_ball G a r (fun x p hp ↦ h x p (hp.trans hsmall))
      obtain ⟨c, hc⟩ := ih r (fun x p hp ↦ h x p (hp.trans (by rw [pow_succ]; nlinarith)))
      let A (x : V) : Prop := ∃ p : G.Walk a x, p.length ≤ r
      let B (x : V) : Prop := ∃ b ∈ S, ∃ p : G.Walk b x, p.length ≤ r
      have hmem : ∀ {x}, (∃ v ∈ insert a S, ∃ p : G.Walk v x, p.length ≤ r) → A x ∨ B x := by
        rintro x ⟨v, hv, q, hq⟩
        rcases Finset.mem_insert.mp hv with rfl | hs
        · exact Or.inl ⟨q, hq⟩
        · exact Or.inr ⟨v, hs, q, hq⟩
      have hsep : ∀ {x y}, A x → B y → ¬ G.Adj x y := by
        rintro x y ⟨q, hq⟩ ⟨b, hb, p, hp⟩ e
        exact hclose ⟨b, hb, (p.concat e.symm).append q.reverse, by simp; omega⟩
      refine ⟨fun x ↦ if A x then d x else c x, ?_⟩
      intro x y hx hy e
      dsimp only
      split_ifs with hxA hyA hyA
      · exact hd hxA hyA e
      · exact (hsep hxA ((hmem hy).resolve_left hyA) e).elim
      · exact (hsep hyA ((hmem hx).resolve_left hxA) e.symm).elim
      · exact hc ((hmem hx).resolve_left hxA) ((hmem hy).resolve_left hyA) e

/-- The union of the closed graph balls of radius `r` centered at `S`. -/
def vertexRegion (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {x | ∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r}

theorem vertexRegion_mem (G : SimpleGraph V) {S : Finset V} {a : V} (h : a ∈ S) (r : ℕ) :
    a ∈ vertexRegion G S r := ⟨a, h, .nil, Nat.zero_le r⟩

@[simp] theorem vertexRegion_empty (G : SimpleGraph V) (r : ℕ) :
    vertexRegion G ∅ r = ∅ := by
  ext x
  simp [vertexRegion]

theorem vertexRegion_adj (G : SimpleGraph V) {S T : Finset V} {r : ℕ} {x y : V}
    (hST : S ⊆ T) (hx : x ∈ vertexRegion G S r) (hxy : G.Adj x y) :
    y ∈ vertexRegion G T (r + 1) := by
  obtain ⟨a, ha, p, hp⟩ := hx
  refine ⟨a, hST ha, p.append hxy.toWalk, ?_⟩
  simpa [Walk.length_append, Adj.length_toWalk] using Nat.add_le_add_right hp 1

private theorem vertexRegion_walk_cut (G : SimpleGraph V) (T : Finset V)
    (E : Finset (Sym2 V)) (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ T)
    {x a : V} (p : G.Walk x a) (ha : a ∈ T) :
    ∃ b ∈ T, ∃ q : (G.deleteEdges E).Walk x b, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, ha, .nil, le_rfl⟩
  | @cons x y a h p ih =>
      by_cases he : s(x, y) ∈ E
      · exact ⟨x, hend he, .nil, Nat.zero_le _⟩
      · obtain ⟨b, hb, q, hq⟩ := ih ha
        have h' : (G.deleteEdges E).Adj x y := deleteEdges_adj.mpr ⟨h, he⟩
        exact ⟨b, hb, .cons h' q, Nat.succ_le_succ hq⟩

/-- Deleting edges with both endpoints among the centers preserves the ball coverage. -/
theorem vertexRegion_cut (G : SimpleGraph V) (T : Finset V) (r : ℕ) (E : Finset (Sym2 V))
    (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ T) :
    vertexRegion G T r ⊆ vertexRegion (G.deleteEdges E) T r := by
  rintro x ⟨a, ha, p, hp⟩
  obtain ⟨b, hb, q, hq⟩ := vertexRegion_walk_cut G T E hend p.reverse ha
  exact ⟨b, hb, q.reverse, by simpa using hq.trans (by simpa using hp)⟩

theorem vertexRegion_layer_bipartite (G : SimpleGraph V) (S T : Finset V) (r : ℕ)
    (E : Finset (Sym2 V)) (hend : ∀ {x y : V}, s(x, y) ∈ E → x ∈ S) (hST : S ⊆ T)
    (hcol : ∃ c : V → Fin 2, ∀ {x y}, x ∈ vertexRegion (G.deleteEdges E) T (r+1) →
      y ∈ vertexRegion (G.deleteEdges E) T (r+1) → (G.deleteEdges E).Adj x y → c x ≠ c y) :
    (G.induce (vertexRegion G T (r+1) \ vertexRegion G S r)).IsBipartite := by
  obtain ⟨c, hc⟩ := hcol
  have hcut := vertexRegion_cut G T (r+1) E (fun h ↦ hST (hend h))
  refine ⟨⟨fun v ↦ c v.val, fun {x y} hxy ↦ ?_⟩⟩
  apply hc (hcut x.prop.1) (hcut y.prop.1)
  apply deleteEdges_adj.mpr
  refine ⟨hxy, fun he ↦ x.prop.2 ?_⟩
  exact vertexRegion_mem G (hend he) r

/-- A walk outside all the expanding regions is unaffected by all the deletions, so
it can be tested for even length at any sufficiently large scale. -/
theorem outsideColorable (G : SimpleGraph V) (U : ℕ → Set V)
    (E : ℕ → Finset (Sym2 V)) (L : ℕ → ℕ)
    (hend : ∀ i {x y : V}, s(x, y) ∈ E i → x ∈ U i)
    (hL : ∀ m, ∃ i, m ≤ L i)
    (hwalk : ∀ i (x : V) (p : (G.deleteEdges (E i)).Walk x x), p.length ≤ L i → Even p.length) :
    (G.induce (⋃ i, U i)ᶜ).IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x p
  obtain ⟨i, hi⟩ := hL p.length
  let φ : (G.induce (⋃ j, U j)ᶜ) →g G.deleteEdges (E i) :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b hab
        apply deleteEdges_adj.mpr
        refine ⟨hab, ?_⟩
        intro he
        exact a.property (Set.mem_iUnion.mpr ⟨i, hend i he⟩) }
  simpa using hwalk i _ (p.map φ) (by simpa using hi)

/-- Color bipartite layers using two alternating palettes of two colors. -/
theorem layerColorable (G : SimpleGraph V) (U : ℕ → Set V)
    (hzero : U 0 = ∅)
    (hnext : ∀ i ⦃x y⦄, x ∈ U i → G.Adj x y → y ∈ U (i+1))
    (hlayers : ∀ i, (G.induce (U (i+1) \ U i)).IsBipartite)
    (hrest : (G.induce (⋃ i, U i)ᶜ).IsBipartite) : G.Colorable 4 := by
  classical
  let C (i : ℕ) (x : V) : Fin 2 :=
    if h : x ∈ U (i+1) \ U i then (hlayers i).some ⟨x, h⟩ else 0
  have cgood (i) {x y : V} (hx : x ∈ U (i+1) \ U i) (hy : y ∈ U (i+1) \ U i)
      (hadj : G.Adj x y) : C i x ≠ C i y := by
    simpa only [C, dif_pos hx, dif_pos hy] using (hlayers i).some.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj
  let P (x : V) := ∃ i : ℕ, x ∈ U (i+1)
  have hmem {x} (h : P x) : x ∈ U (Nat.find h + 1) \ U (Nat.find h) := by
    refine ⟨Nat.find_spec h, ?_⟩
    intro h'
    cases he : Nat.find h with
    | zero => simp [he, hzero] at h'
    | succ i => exact Nat.find_min h (show i < Nat.find h by omega) (by simpa [he] using h')
  have hout {x} (h : ¬ P x) : x ∈ (⋃ i, U i)ᶜ := by
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    cases i with
    | zero => simp [hzero] at hi
    | succ i => exact h ⟨i, hi⟩
  have hnbr {x y} (hx : P x) (hadj : G.Adj x y) : P y :=
    ⟨Nat.find hx + 1, hnext _ (hmem hx).1 hadj⟩
  have hnear {x y} (hx : P x) (hy : P y) (hadj : G.Adj x y) :
      Nat.find hy ≤ Nat.find hx + 1 := Nat.find_min' hy (hnext _ (hmem hx).1 hadj)
  let col (x : V) : Fin 2 × Fin 2 := if h : P x then
    (⟨Nat.find h % 2, Nat.mod_lt _ (by decide)⟩, C (Nat.find h) x)
    else (0, hrest.some ⟨x, hout h⟩)
  have good : ∀ {x y}, G.Adj x y → col x ≠ col y := by
    intro x y hadj heq
    by_cases hx : P x
    · have hy := hnbr hx hadj
      simp only [col, dif_pos hx, dif_pos hy, Prod.mk.injEq, Fin.mk.injEq] at heq
      have h₁ := hnear hx hy hadj
      have h₂ := hnear hy hx hadj.symm
      have hi : Nat.find hx = Nat.find hy := by omega
      have hm := hmem hx
      rw [hi] at hm heq
      exact cgood _ hm (hmem hy) hadj heq.2
    · have hy : ¬ P y := fun hy => hx (hnbr hy hadj.symm)
      simp only [col, dif_neg hx, dif_neg hy, Prod.mk.injEq, true_and] at heq
      exact hrest.some.valid (v := ⟨x, hout hx⟩) (w := ⟨y, hout hy⟩) hadj heq
  simpa using (SimpleGraph.Coloring.mk col good).colorable

end Erdos74
