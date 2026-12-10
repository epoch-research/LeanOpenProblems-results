import Submission.Basic

/-! Statements of the local graph decomposition, clustering, and routing lemmas. -/
namespace EG184

/-- Edge row in a graph with vertex labels `g`. -/
def row (g : ℕ → ℕ) (i j : ℕ) (E : Edges) := E.filter fun e => Sym2.map g e = s(i,j)

@[simp] lemma mem_row {g : ℕ → ℕ} {i j a b : ℕ} {E : Edges} :
    s(a,b) ∈ row g i j E ↔ s(a,b) ∈ E ∧ s(g a,g b) = s(i,j) := Finset.mem_filter

def BipartiteBound : Prop := ∃ c : ℕ, ∀ (V A : Finset ℕ) (E : Edges), On V E →
    (∀ ⦃x y⦄, s(x,y) ∈ E → (x ∈ A ↔ y ∉ A)) → Cost E (c * V.card)

def PathBound : Prop := ∀ (V : Finset ℕ) (E : Edges), On V E →
    ∃ P, PathPack V E P

/-- The terminal clusters extracted by dependent random choice. -/
structure Clusters (V H : Finset ℕ) (E : Edges) (t : ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  I : Finset ℕ
  g : ℕ → ℕ
  Xsub : X ⊆ H
  Ysub : Y ⊆ V
  sep : Disjoint X Y
  mass : V.card ≤ 32 * X.card
  few : I.card ≤ t^9
  label : ∀ x ∈ X, g x ∈ I
  common : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → g a = g b →
    t^40 ≤ ((nbr Y E a) ∩ (nbr Y E b)).card

def ClusterGoal : Prop := ∃ T₀ : ℕ, ∀ (V H : Finset ℕ) (E : Edges) (t : ℕ),
  T₀ ≤ t → t^100 ≤ V.card → V.card ≤ t^101 → On V E → H ⊆ V →
  V.card ≤ 6 * H.card → (∀ x ∈ H, t^98 ≤ (nbr V E x).card) → Nonempty (Clusters V H E t)

/-- Selection of a core `A` and reserved edges `F` joining the other terminals. -/
structure Reserve (V X : Finset ℕ) (E : Edges) (g : ℕ → ℕ) (t : ℕ) where
  A : Finset ℕ
  F : Edges
  Asub : A ⊆ X
  mass : V.card ≤ 256 * A.card
  Fsub : F ⊆ ind (X \ A) E
  degree : ∀ x, (nbr V F x).card ≤ t^25
  capacity : ∀ i j, i ≠ j → min (2 * A.card) (row g i j (ind A E)).card ≤ (row g i j F).card

def ReserveGoal : Prop := ∃ T₀ : ℕ, ∀ (V X I : Finset ℕ) (g : ℕ → ℕ) (E : Edges) (t : ℕ),
  T₀ ≤ t → t^100 ≤ V.card → V.card ≤ t^101 → On V E → X ⊆ V →
  V.card ≤ 32 * X.card → I.card ≤ t^9 → (∀ x ∈ X, g x ∈ I) → Nonempty (Reserve V X E g t)

def RouteGoal : Prop := BipartiteBound → PathBound → ∃ T₀ c : ℕ,
  ∀ (V H : Finset ℕ) (E : Edges) (t : ℕ), T₀ ≤ t → H ⊆ V → On V E →
  ∀ (K : Clusters V H E t) (R : Reserve V K.X E K.g t),
    ∃ B ⊆ E, Cost B (c * V.card) ∧
      ∀ ⦃a b⦄, a ∈ R.A → s(a,b) ∈ E → s(a,b) ∈ B

/-- Pósa sets: the cycle includes `S`, whose closed neighborhood is small. -/
def RotationGoal : Prop := ∀ (V : Finset ℕ) (E : Edges), On V E → V.Nonempty →
  (∀ x ∈ V, 3 ≤ (nbr V E x).card) →
  ∃ (p : List ℕ) (S T : Finset ℕ), p.Nodup ∧ 3 ≤ p.length ∧ ce p ⊆ E ∧
    S.Nonempty ∧ S ⊆ p.toFinset ∧ S ⊆ T ∧ T ⊆ V ∧ T.card ≤ 3*S.card ∧
    ∀ x ∈ S, nbr V E x ⊆ T

def LinearBound : Prop := ∃ c : ℕ, ∀ (V : Finset ℕ) (E : Edges), On V E → Cost E (c * V.card)

end EG184
