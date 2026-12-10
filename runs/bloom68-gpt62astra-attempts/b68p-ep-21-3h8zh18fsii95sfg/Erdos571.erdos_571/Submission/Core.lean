import FormalConjecturesUtil

namespace TurEx
open SimpleGraph

/-- A finite bipartite pattern, with a type indexing its edges once each. -/
structure Pat where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  side : V → Bool
  left : E → V
  right : E → V
  sl : ∀ e, side (left e) = false
  sr : ∀ e, side (right e) = true
  uniqueEdge : Function.Injective (fun e ↦ (left e, right e))

attribute [instance] Pat.fv Pat.fe

def Pat.Occ (P : Pat) {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ f : P.V ↪ W, ∀ e, G.Adj (f (P.left e)) (f (P.right e))

def Pat.Coherent (P : Pat) : Prop := ∀ c : P.V → Bool,
  (∀ e, c (P.left e) ≠ c (P.right e)) → c = P.side ∨ (∀ v, c v = !(P.side v))

def Pat.Upper (P : Pat) (x : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj],
    C * (Fintype.card W : ℝ) ^ (1+x) < (G.edgeFinset.card : ℝ) → P.Occ G

structure Seed extends Pat where
  root : V → Bool
  noRR : ∀ e, root (left e) = false ∨ root (right e) = false

abbrev Seed.U (T : Seed) := {v : T.V // T.root v = false}
abbrev Seed.R (T : Seed) := {v : T.V // T.root v = true}
abbrev Seed.a (T : Seed) := Fintype.card T.U
abbrev Seed.b (T : Seed) := Fintype.card T.E

abbrev PV (T : Seed) (t : ℕ) := T.R ⊕ (Fin t × T.U)

def pin {T : Seed} {t : ℕ} (i : Fin t) (v : T.V) : PV T t :=
  if h : T.root v = true then Sum.inl ⟨v,h⟩ else Sum.inr (i,⟨v, by simpa using h⟩)

def unpin {T : Seed} {t : ℕ} : PV T t → T.V := Sum.elim Subtype.val (fun z ↦ z.2.1)

@[simp] theorem unpin_pin {T : Seed} {t : ℕ} (i : Fin t) (v : T.V) : unpin (pin i v) = v := by
  delta pin
  split <;> rfl

noncomputable def Seed.power (T : Seed) (t : ℕ) : Pat where
  V := PV T t
  E := Fin t × T.E
  side := T.side ∘ unpin
  left p := pin p.1 (T.left p.2)
  right p := pin p.1 (T.right p.2)
  sl := by simp [T.sl]
  sr := by simp [T.sr]
  uniqueEdge := by
    rintro ⟨i,e⟩ ⟨j,f⟩ h
    have hl := Prod.mk.inj h
    have he : e = f := by
      apply T.uniqueEdge
      exact Prod.ext (by simpa using congrArg unpin hl.1) (by simpa using congrArg unpin hl.2)
    subst f
    rcases T.noRR e with h1 | h2
    · have := hl.1
      simpa [pin,h1] using this
    · have := hl.2
      simpa [pin,h2] using this

/-- Successive vertices on an edge replaced by a path with `h` private interiors. -/
def stretch {W : Type} (x y : W) {h : ℕ} (m : Fin h → W) : Fin (h+2) → W :=
  Fin.cons x (Fin.snoc m y)

/-- A simultaneous clean length-(h+1) lift of all edges, and two distinct short-spoke hubs. -/
structure Routing (P : Pat) (h : ℕ) {W : Type} (G : SimpleGraph W) where
  pos : (Bool ⊕ (P.V ⊕ (P.E × Fin h))) ↪ W
  spoke : ∀ v, G.Adj (pos (.inl (P.side v))) (pos (.inr (.inl v)))
  body : ∀ (e : P.E) (j : Fin (h+1)), 
    let p := stretch (pos (.inr (.inl (P.left e)))) (pos (.inr (.inl (P.right e))))
          (fun i : Fin h ↦ pos (.inr (.inr (e,i))))
    G.Adj (p j.castSucc) (p j.succ)

end TurEx
