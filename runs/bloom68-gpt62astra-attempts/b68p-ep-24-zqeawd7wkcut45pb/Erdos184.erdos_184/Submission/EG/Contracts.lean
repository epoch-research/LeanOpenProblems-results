import Submission.EG.Cores
import Submission.EG.Route

/-! Interfaces for local edge-set transformations. These are predicates, not axioms. -/
namespace EG

/-- Every edge has one end in each side (the sides will be disjoint). -/
def Across (L B : VSet) (F : Edges) : Prop :=
  ∀ ⦃x y : ℕ⦄, s(x,y) ∈ F → (x ∈ L ∧ y ∈ B) ∨ (y ∈ L ∧ x ∈ B)

/-- Contract the low-contact edges of a *single* core. The returned graph has real
exterior vertices and a few proxy vertices belonging to the old core. Other exterior
edges are parameters of the lift, not used when choosing the proxy graph. -/
def CoreCompress (rMin c : ℝ) : Prop :=
  ∀ (s : ℕ) (r : ℝ), rMin ≤ r → r ≤ (s : ℝ)^(1/1000 : ℝ) →
  ∀ (B L : VSet) (E F : Edges), Disjoint L B → L.card ≤ s → B.card ≤ s →
  On B E → Expands E B (s/r) → Across L B F →
  (∀ x ∈ L, ((nbr F x B).card : ℝ) ≤ s/r^100) →
  ∃ (P : VSet) (J : Edges), P ⊆ B ∧ Across L P J ∧ J.card ≤ F.card ∧
    (P.card : ℝ) ≤ c*s/r^3 ∧ ∀ (T : VSet) (W : Edges), Disjoint T B → On T W →
    ∀ b : ℝ, Cover (W ∪ J) b → ∃ U ⊆ E,
      Expands (E \ U) B (s/(2*r)) ∧ Cover ((W ∪ F) ∪ U) (b + c*s/r^3)

/-- Simultaneous compression at a stopping test. -/
def LowCompression (rMin c : ℝ) : Prop :=
  ∀ (S : VSet) (E : Edges) (C : Finset VSet) (r : ℝ), rMin ≤ r →
    r ≤ (S.card : ℝ)^(1/1000 : ℝ) → On S E → Cores.Family S E (S.card/r) C →
    (C.card : ℝ) ≤ r →
    let A := Cores.support C
    let H := Cores.high S E C (S.card/r^100)
    let F := Cores.shell E S A H
    ∃ (T : VSet) (J : Edges), On T J ∧ J.card ≤ F.card ∧
      (T.card : ℝ) ≤ S.card-A.card+c*S.card/r^2 ∧
      ∀ b : ℝ, Cover J b → ∃ U ⊆ Cores.interiors E C,
        (∀ B ∈ C, Expands (inside E B \ U) B (S.card/(2*r))) ∧
        Cover (F ∪ U) (b+c*S.card/r^2)

/-- Linear cleanup of a graph covered by strongly expanding parts. -/
def UnionBound (c : ℝ) : Prop := ∀ (S : VSet) (E : Edges) (C : Finset VSet), On S E →
  Cores.Family S E ((S.card : ℝ)^(998/1000 : ℝ)) C → Cores.support C = S → Cover E (c*S.card)

/-- Linear cleanup for one strongly expanding graph. -/
def SingleBound (c : ℝ) : Prop := ∀ (S : VSet) (E : Edges), On S E →
    Expands E S ((S.card : ℝ)^(94/100 : ℝ)) → Cover E (c*S.card)

end EG
