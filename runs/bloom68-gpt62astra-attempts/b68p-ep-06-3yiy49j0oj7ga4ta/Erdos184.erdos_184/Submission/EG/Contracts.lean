import Submission.EG.Defs

namespace EG
open Filter

/-- Dense compression interface. -/
def DenseStep : Prop := ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (E : Edges ℕ),
  S.card = N → On E S → (N : ℝ)^(2-eps) < (E.card : ℝ) →
  ∃ (S' : Finset ℕ) (E' : Edges ℕ), On E' S' ∧ S'.card < N ∧
    ∀ k : ℕ, Decomp E' k → priced E ((k : ℝ) + C * ((N : ℝ) - S'.card))

/-- The two children need not have disjoint vertex sets. -/
def SparseStep : Prop := ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (E : Edges ℕ),
  S.card = N → On E S → (E.card : ℝ) ≤ (N : ℝ)^(2-eps) →
  ∃ (A B : Finset ℕ) (EA EB : Edges ℕ) (r : ℕ),
    A ⊆ S ∧ B ⊆ S ∧ EA ⊆ E ∧ EB ⊆ E ∧ On EA A ∧ On EB B ∧ A.card < N ∧ B.card < N ∧
    (r : ℝ) + potential A.card + potential B.card ≤ potential N ∧
    ∀ ka kb : ℕ, Decomp EA ka → Decomp EB kb → Decomp E (r + ka + kb)

def CircAtMost (E : Edges ℕ) (t : ℕ) : Prop := ∀ l : List ℕ, l.Nodup → 3 ≤ l.length →
  cycEdges l ⊆ E → l.length ≤ t

def NoCross (E : Edges ℕ) (A B : Finset ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ B, s(x,y) ∉ E

def BalSep : Prop := ∀ (S : Finset ℕ) (E : Edges ℕ) (t : ℕ), On E S → CircAtMost E t →
  8 * (t+2) ≤ S.card → ∃ (A B C : Finset ℕ), A ∪ B ∪ C = S ∧ Disjoint A B ∧
    Disjoint A C ∧ Disjoint B C ∧ NoCross E A B ∧ C.card ≤ t+2 ∧
    S.card ≤ 4*A.card ∧ S.card ≤ 4*B.card

/-- Common decomposition algebra, written explicitly to simplify the independent modules. -/
def CompleteBound : Prop := ∃ C : ℝ, ∀ (S : Finset ℕ) (E : Edges ℕ), On E S → priced E (C * S.card)

end EG
