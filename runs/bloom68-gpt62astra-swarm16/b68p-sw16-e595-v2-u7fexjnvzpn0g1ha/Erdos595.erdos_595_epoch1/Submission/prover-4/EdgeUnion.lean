import FormalConjecturesUtil

/-! # From an ordinary pair-arrow to the countable triangle-free cover statement -/

namespace Erdos595Aux.EdgeUnion
open SimpleGraph Set
universe u

/-- The arrow conclusion, using total pair-labelings to avoid dependent edge domains. -/
def Arrow {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ q : V → V → ℕ, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
    q x y = q x z ∧ q x z = q y z

/-- A countable triangle-free cover is impossible, by choosing a covering index for each edge. -/
theorem not_cover {V : Type u} {G : SimpleGraph V} (arrow : Arrow G) :
    ¬ ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  rintro ⟨H,hH,hG⟩
  let q (x y : V) := if h : ∃ n, (H n).Adj x y then Nat.find h else 0
  have sel {x y : V} (e : G.Adj x y) : (H (q x y)).Adj x y := by
    have h : ∃ n, (H n).Adj x y := iSup_adj.mp (hG ▸ e)
    simp only [q, dif_pos h]
    exact Nat.find_spec h
  obtain ⟨x,y,z,e,f,g,p,r⟩ := arrow q
  apply hH (q x y) {x,y,z}
  exact is3Clique_triple_iff.mpr ⟨sel e,p ▸ sel f,p.trans r ▸ sel g⟩

/-- The conclusion already entails infinitude of the vertex set. -/
theorem infinite {V : Type u} {G : SimpleGraph V} (arrow : Arrow G) : Infinite V := by
  classical
  apply not_finite_iff_infinite.mp
  intro hF
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  obtain ⟨x,y,z,h,_,_,_,hr⟩ := arrow fun x _ ↦ (e x).val
  exact h.ne (e.injective (Fin.ext hr))

/-- A direct bridge from the graph-level construction, keeping all universes. -/
theorem settle (hw : ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧ Arrow G) :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ¬∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  obtain ⟨V,G,hG,hA⟩ := hw
  exact ⟨V,infinite hA,G,hG,not_cover hA⟩

end Erdos595Aux.EdgeUnion
