import FormalConjecturesUtil

/-! A pointwise characterization of triangle-freeness for an induced graph. -/
namespace E595Host

def Clean {V : Type*} (G : SimpleGraph V) (Y : Set V) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∀ d ∈ Y, G.Adj a b → G.Adj a d → G.Adj b d → False

theorem clean_iff_induce {V : Type*} (G : SimpleGraph V) (Y : Set V) :
    Clean G Y ↔ (G.induce Y).CliqueFree 3 := by
  classical
  constructor
  · intro h s hs
    obtain ⟨a,b,d,hab,had,hbd,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h a a.property b b.property d d.property hab had hbd
  · intro h a ha b hb d hd hab had hbd
    exact h {⟨a,ha⟩, ⟨b,hb⟩, ⟨d,hd⟩} ((SimpleGraph.is3Clique_triple_iff (G := G.induce Y) (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨d,hd⟩)).mpr ⟨hab,had,hbd⟩)

end E595Host
