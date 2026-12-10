import Submission.HNSix.FillDefs

namespace HNSix.Degree
open Set

/-- The actual labels of one strong face at a prescribed mark. Diagonal pairs need not be tested. -/
def GoodFace (F : H → Set ℂ) (W : ℂ → H → H → Prop) (x : ℂ) (t : Finset H) : Prop :=
  t.card = 3 ∧ (∀ a ∈ t, x ∈ F a) ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ W x a b

def IsMark (F : H → Set ℂ) (W : ℂ → H → H → Prop) (x : ℂ) : Prop := ∃ t, GoodFace F W x t

def FaceSep (F : H → Set ℂ) (W : ℂ → H → H → Prop) : Prop :=
  ∀ x y, x ≠ y → ∀ t s, GoodFace F W x t → GoodFace F W y s →
    (∃ a, a ∉ t ∧ a ∉ s) → 1 ≤ dist x y

/-- All hypotheses for the last finite-chain/packing contradiction. The geometric cover
adapter instantiates these with small clopen hue clusters in the square. -/
structure FinishData {I : Type*} [Fintype I] (K : I → Set ℂ) (hue : I → H) (p : I → ℂ)
    (F : H → Set ℂ) (W : ℂ → H → H → Prop) where
  clusterHue : ∀ i, K i ⊆ F (hue i)
  uniqueHue : ∀ x i j, x ∈ K i → x ∈ K j → hue i = hue j → i = j
  near : ∀ i, ∀ z ∈ K i, dist (p i) z ≤ 0.578
  sameCluster : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, IsMark F W x → IsMark F W y → dist x y ≤ 1
  localFill : ∀ x, Fills (fun a b => x ∈ F a ∧ x ∈ F b ∧ a ≠ b ∧ ¬W x a b)
  sep : FaceSep F W

end HNSix.Degree
