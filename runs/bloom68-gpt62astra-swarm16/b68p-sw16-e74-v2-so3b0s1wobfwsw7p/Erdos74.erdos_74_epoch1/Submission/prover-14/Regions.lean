import FormalConjecturesUtil

/-! # Balls about exceptional edge endpoints and the uncovered set -/

open SimpleGraph

namespace Erdos74

variable {V : Type*}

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

end Erdos74
