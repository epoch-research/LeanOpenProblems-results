import Submission.Model

namespace EG184

abbrev Block := Finset ℕ
abbrev Family := Finset Block
abbrev ES := Edges ℕ

def Rich (E : ES) (m : ℕ) (B : Block) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → m ≤ ((nb E x) ∩ (nb E y)).card

def CircPartition : Prop := ∀ (E : ES) (A : Block) (L : ℕ), Simple E → verts E ⊆ A →
  2 ≤ L → (∀ C ⊆ E, Circ C → C.card ≤ L) →
  ∃ J : Finset ES, J.biUnion id = E ∧ (J : Set ES).PairwiseDisjoint id ∧
    (∀ F ∈ J, (verts F).card ≤ 4*L) ∧ (∑ F ∈ J, (verts F).card) ≤ 4*A.card

/-- Hereditary edge estimate (squared to avoid fractional exponents). -/
def RichSparse : Prop := ∀ (E : ES) (I A : Block) (t m : ℕ), Simple E → verts E ⊆ A →
    Covers I E → (∀ B ⊆ I, Rich E m B → B.card < t) → 1 ≤ m → t ≤ m^2 →
    E.card^2 ≤ 16*m^2*A.card^3

/-- Thinning of a hereditary sparse class with a summable piece bill. -/
def CheapCycles : Prop := ∀ (E : ES) (A : Block) (p : ℕ), Simple E → verts E ⊆ A → 64 ≤ p →
    (∀ F ⊆ E, F.card^2 ≤ 16*(p^100)^2*(verts F).card^3) →
    ∃ (F : ES) (k : ℕ), Strip E F k ∧ k*p ≤ A.card ∧ F.card ≤ A.card*p^1000

/-- Pool of many common neighbors for all pairs of most groups. -/
def HubPool : Prop := ∃ base : ℕ, ∀ (E : ES) (A : Block) (J : Family) (p : ℕ),
    verts E ⊆ A → base ≤ p → 2 ≤ p → J.biUnion id ⊆ A → (J : Set Block).PairwiseDisjoint id →
    (∀ B ∈ J, B.card = p^16 ∧ Rich E (p^100) B) → ∃ (R W : Block),
    R ⊆ A ∧ W ⊆ A ∧ R.card*p^60 ≤ A.card ∧ W.card*p^4 ≤ A.card ∧
    ∀ B ∈ J, B ⊆ W ∨ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 16*p^4 ≤ ((nb E x ∩ nb E y) ∩ R).card

/-- Reduce deferred layers with dissimilar prices in one step. -/
def JointKernel : Prop := ∃ K : ℕ, ∀ (A : Block) (l a : ℕ) (q : Fin l → ℕ)
    (H : Fin l → ES) (S : Fin l → Block) (qmin : ℕ), 2 ≤ qmin → (∀ i, qmin ≤ q i) →
    (∀ i j, i < j → 2*q j ≤ q i) →
    (∀ i, Simple (H i) ∧ verts (H i) ⊆ A ∧ Covers (S i) (H i) ∧ S i ⊆ A ∧
      (H i).card ≤ a*A.card*q i ∧ (S i).card * (q i)^3 ≤ a*A.card) →
    ∃ R, Strip (Finset.univ.biUnion H) R (K*(a+1)*A.card) ∧ (verts R).card*qmin ≤ K*a*A.card

end EG184
