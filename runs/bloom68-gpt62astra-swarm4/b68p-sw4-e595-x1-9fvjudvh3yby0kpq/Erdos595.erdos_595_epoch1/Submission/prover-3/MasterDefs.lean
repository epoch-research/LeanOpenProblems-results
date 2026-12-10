import FormalConjecturesUtil

/-! # Master labels on a well-ordered level graph -/
namespace E595

def Admiss {I : Type} [LinearOrder I] (B : SimpleGraph I) (i : I) (M N : Set I) : Prop :=
  i ∈ N ∧ ∀ k, k < i → k ∈ M → k ∈ N → B.Adj k i

def MasterRamsey {I : Type} [LinearOrder I] (B : SimpleGraph I) : Prop :=
  ∀ F : I → Set I → Set I → ℕ, ∃ i j M N R,
    i < j ∧ Admiss B i M N ∧ Admiss B i M R ∧ Admiss B j N R ∧
    F i M N = F i M R ∧ F i M N = F j N R

structure ThickComb (K T : Type) [LinearOrder K] [LinearOrder T] where
  Z : Type
  d : Z → Z → K
  symm : ∀ p q, d p q = d q p
  extract : ∀ h : Z → Z → K → Set ℕ, ∃ (z : Z) (e : (K ×ₗ T) ↪ Z),
    ∀ u v : K ×ₗ T, u < v →
      d (e u) (e v) = (ofLex u).1 ∧ h (e u) (e v) = h (e u) z

end E595
