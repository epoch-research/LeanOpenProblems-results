import FormalConjecturesUtil

/-! # Finite bipartite patterns and two-apex path models -/

open SimpleGraph Function Fintype

namespace E571

/-- A finite bipartite pattern, with an enumeration of its edges. -/
structure Shape where
  V : Type
  E : Type
  fv : Fintype V
  fe : Fintype E
  side : V → Bool
  left : E → V
  right : E → V
  left_side : ∀ i, side (left i) = false
  right_side : ∀ i, side (right i) = true
  simple : Injective fun i => (left i, right i)

attribute [instance] Shape.fv Shape.fe

/-- The underlying undirected graph. -/
def Shape.graph (S : Shape) : SimpleGraph S.V where
  Adj x y := (∃ i, S.left i = x ∧ S.right i = y) ∨ (∃ i, S.left i = y ∧ S.right i = x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => by
    obtain ⟨i, hl, hr⟩ := h.elim id id
    have := S.left_side i
    rw [hl, ← hr, S.right_side] at this
    contradiction⟩

def Proper {V : Type} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w

/-- A copy in a colored host whose global orientation may be reversed. -/
def Fits (S : Shape) {V : Type} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∃ (f : S.V ↪ V) (b : Bool), (∀ w, c (f w) = (S.side w).xor b) ∧
    ∀ i, G.Adj (f (S.left i)) (f (S.right i))

open scoped Classical in
/-- All host sizes, so that this applies to projections onto small neighborhoods as well. -/
def Upper (S : Shape) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool),
    Proper G c → C * (Fintype.card V : ℝ) ^ (1 + e) < G.edgeFinset.card → Fits S G c

/-- Split the vertices into roots and vertices private to each petal. -/
structure Rooted where
  Root : Type
  Inn : Type
  E : Type
  fr : Fintype Root
  fi : Fintype Inn
  fe : Fintype E
  side : Root ⊕ Inn → Bool
  left : E → Root ⊕ Inn
  right : E → Root ⊕ Inn
  left_side : ∀ i, side (left i) = false
  right_side : ∀ i, side (right i) = true
  simple : Injective fun i => (left i, right i)
  private_end : ∀ i, (∃ u, left i = .inr u) ∨ (∃ u, right i = .inr u)

attribute [instance] Rooted.fr Rooted.fi Rooted.fe

def liftV {R U I : Type} (i : I) : R ⊕ U → R ⊕ I × U :=
  Sum.map id (i, ·)

def baseV {R U I : Type} : R ⊕ I × U → R ⊕ U := Sum.map id Prod.snd

@[simp] theorem baseV_liftV {R U I : Type} (i : I) (x : R ⊕ U) : baseV (liftV i x) = x := by
  cases x <;> rfl

/-- Glue `t` copies exactly at their identically labeled roots. -/
def Rooted.power (F : Rooted) (t : ℕ) : Shape where
  V := F.Root ⊕ Fin t × F.Inn
  E := Fin t × F.E
  fv := inferInstance
  fe := inferInstance
  side x := F.side (baseV x)
  left i := liftV i.1 (F.left i.2)
  right i := liftV i.1 (F.right i.2)
  left_side i := by simp [F.left_side]
  right_side i := by simp [F.right_side]
  simple := by
    rintro ⟨j,i⟩ ⟨k,h⟩ heq
    have hl := congrArg Prod.fst heq
    have hr := congrArg Prod.snd heq
    change liftV j (F.left i) = liftV k (F.left h) at hl
    change liftV j (F.right i) = liftV k (F.right h) at hr
    have hi : i = h := F.simple (Prod.ext (by simpa using congrArg baseV hl)
      (by simpa using congrArg baseV hr))
    subst h
    rcases F.private_end i with ⟨u,hu⟩ | ⟨u,hu⟩
    · rw [hu] at hl
      simpa [liftV] using hl
    · rw [hu] at hr
      simpa [liftV] using hr

/-- Slots of the model with two apices, old branches, and `l` new vertices per edge. -/
abbrev Slots (S : Shape) (l : ℕ) := Bool ⊕ S.V ⊕ S.E × Fin l

def apex (S : Shape) (l : ℕ) (b : Bool) : Slots S l := .inl b
def branch (S : Shape) (l : ℕ) (v : S.V) : Slots S l := .inr (.inl v)
def middle (S : Shape) (l : ℕ) (i : S.E) (r : Fin l) : Slots S l := .inr (.inr (i,r))

/-- Vertex at position `r`, including the two branch ends, of an expanded edge. -/
def pos (S : Shape) (l : ℕ) (i : S.E) (r : Fin (l+2)) : Slots S l :=
  Fin.cases (branch S l (S.left i))
    (Fin.lastCases (branch S l (S.right i)) (middle S l i)) r

/-- Every expanded edge is realized by an internally new path of length `l+1`. -/
def Model (S : Shape) (l : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : Slots S l ↪ V, (∀ v, G.Adj (f (apex S l (S.side v))) (f (branch S l v))) ∧
    ∀ (i : S.E) (r : Fin (l+1)), G.Adj (f (pos S l i r.castSucc)) (f (pos S l i r.succ))

end E571
