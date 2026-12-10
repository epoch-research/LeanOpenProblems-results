import FormalConjecturesUtil

/-!
# Bipartite shapes and their rooted powers

The edge list orients each edge from the false to the true side. A power
shares the root vertices across its pages while keeping the free vertices
separate. A capped layout connects each old edge by a path with `k` new
interior vertices and adds a common neighbor for each of the old color classes.
-/

namespace E571

/-- A finite bipartite edge list with its two sides distinguished. -/
structure Shape where
  V : Type
  E : Type
  [finV : Fintype V]
  [finE : Fintype E]
  col : V → Bool
  src : E → V
  dst : E → V
  src_col : ∀ e, col (src e) = false
  dst_col : ∀ e, col (dst e) = true
  simple : Function.Injective (fun e => (src e, dst e))

attribute [instance] Shape.finV Shape.finE

/-- A rooted shape is allowed isolated vertices, but all edges have a private endpoint. -/
structure Rooted where
  R : Type
  F : Type
  E : Type
  [finR : Fintype R]
  [finF : Fintype F]
  [finE : Fintype E]
  col : R ⊕ F → Bool
  src : E → R ⊕ F
  dst : E → R ⊕ F
  src_col : ∀ e, col (src e) = false
  dst_col : ∀ e, col (dst e) = true
  simple : Function.Injective (fun e => (src e, dst e))
  private_end : ∀ e, (∃ v, src e = .inr v) ∨ (∃ v, dst e = .inr v)

attribute [instance] Rooted.finR Rooted.finF Rooted.finE

variable (P : Rooted)

def Rooted.place {p : ℕ} (i : Fin p) : P.R ⊕ P.F → P.R ⊕ (Fin p × P.F) :=
  Sum.map id (Prod.mk i)

@[simp] theorem Rooted.place_inl {p : ℕ} (i : Fin p) (r : P.R) :
    P.place i (.inl r) = .inl r := rfl
@[simp] theorem Rooted.place_inr {p : ℕ} (i : Fin p) (v : P.F) :
    P.place i (.inr v) = .inr (i,v) := rfl

theorem Rooted.place_injective {p : ℕ} (i : Fin p) : Function.Injective (P.place i) :=
  Sum.map_injective.mpr ⟨Function.injective_id, fun _ _ h => congrArg Prod.snd h⟩

def Rooted.power (p : ℕ) : Shape where
  V := P.R ⊕ (Fin p × P.F)
  E := Fin p × P.E
  col := P.col ∘ Sum.map id Prod.snd
  src e := P.place e.1 (P.src e.2)
  dst e := P.place e.1 (P.dst e.2)
  src_col := by rintro ⟨i,e⟩; have hh := P.src_col e; cases hx : P.src e <;> simpa [hx] using hh
  dst_col := by rintro ⟨i,e⟩; have hh := P.dst_col e; cases hx : P.dst e <;> simpa [hx] using hh
  simple := by
    rintro ⟨i,e⟩ ⟨j,d⟩ heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    dsimp at h₁ h₂
    have hinv {a b : P.R ⊕ P.F} (h : P.place i a = P.place j b) : a = b := by
      cases a <;> cases b <;> simp_all
    have hd := P.simple (Prod.ext (hinv h₁) (hinv h₂))
    subst d
    obtain ⟨v,hv⟩ | ⟨v,hv⟩ := P.private_end e
    · simpa [hv] using h₁
    · simpa [hv] using h₂

variable (H : Shape)

def Shape.graph : SimpleGraph H.V := SimpleGraph.fromRel fun v w => ∃ e, H.src e = v ∧ H.dst e = w

/-- Upper bound with the coloring respected up to a simultaneous swap. -/
def Shape.Upper (x : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c : W → Bool),
    (∀ ⦃a b⦄, G.Adj a b → c a ≠ c b) →
    C * (Fintype.card W : ℝ) ^ (1+x) < G.edgeFinset.card →
    ∃ f : H.V ↪ W, (∀ e, G.Adj (f (H.src e)) (f (H.dst e))) ∧
      ∃ flip : Bool, ∀ v, c (f v) = xor flip (H.col v)

abbrev Shape.CapV (k : ℕ) := Bool ⊕ (H.V ⊕ (H.E × Fin k))

/-- The vertex in position i on a subdivided edge, oriented from src to dst. -/
def Shape.stepV (k : ℕ) (e : H.E) : Fin (k+2) → H.CapV k :=
  Fin.cases (.inr (.inl (H.src e))) (Fin.lastCases (.inr (.inl (H.dst e)))
    (fun i => .inr (.inr (e,i))))

structure Layout (k : ℕ) {W : Type} (G : SimpleGraph W) where
  f : H.CapV k ↪ W
  cap_adj (v : H.V) : G.Adj (f (.inl (H.col v))) (f (.inr (.inl v)))
  path_adj (e : H.E) (i : Fin (k+1)) :
    G.Adj (f (H.stepV k e i.castSucc)) (f (H.stepV k e i.succ))

/-- A uniform bound forcing a capped subdivision, also in non-bipartite hosts. -/
def Shape.LayoutUpper (k : ℕ) (y : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj],
    C * (Fintype.card W : ℝ) ^ (1+y) < G.edgeFinset.card → Nonempty (Layout H k G)

end E571
