import FormalConjecturesUtil

/-! Finite diagrams and the configurations used in the extremal estimates. -/

namespace E571
open SimpleGraph Finset

structure Pattern where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  src : E → V
  dst : E → V
  side : V → Bool
  opposite : ∀ e, side (src e) ≠ side (dst e)
  simple : Function.Injective (fun e ↦ s(src e, dst e))

attribute [instance] Pattern.fv Pattern.fe

variable (F : Pattern)

def Pattern.graph : SimpleGraph F.V where
  Adj x y := ∃ e, (F.src e = x ∧ F.dst e = y) ∨ (F.src e = y ∧ F.dst e = x)
  symm := ⟨fun _ _ ⟨e,h⟩ ↦ ⟨e, h.symm⟩⟩
  loopless := ⟨fun v ⟨e,h⟩ ↦ by
    have h' : F.src e = v ∧ F.dst e = v := h.elim id id
    exact F.opposite e (by rw [h'.1,h'.2])⟩

def Models {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : F.V ↪ V, ∀ e, G.Adj (f (F.src e)) (f (F.dst e))

def Rigid : Prop := ∀ c : F.V → Bool, (∀ e, c (F.src e) ≠ c (F.dst e)) →
  (∀ v, c v = F.side v) ∨ (∀ v, c v = !(F.side v))

def Upper (x : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C * (Fintype.card V : ℝ) ^ (1 + x) < G.edgeFinset.card → Models F G

/-- `k` denotes the number of edges in each replacement path. -/
abbrev HubV (k : ℕ) := Bool ⊕ (F.V ⊕ (F.E × Fin (k-1)))

def route {V : Type} {k : ℕ} (f : HubV F k → V) (e : F.E) : List V :=
  f (.inr (.inl (F.src e))) ::
    (List.ofFn (fun i : Fin (k-1) ↦ f (.inr (.inr (e,i))))) ++ [f (.inr (.inl (F.dst e)))]

def HubModel (k : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : HubV F k ↪ V,
    (∀ v, G.Adj (f (.inl (F.side v))) (f (.inr (.inl v)))) ∧
    ∀ e, (route F f e).IsChain G.Adj

/-- `t` private groups, each with `a` vertices and `b` distinct local edges;
only `r` other vertices may occur on the local edges. -/
structure Strands (t r a b : ℕ) where
  vertices : (Fin r ⊕ (Fin t × Fin a)) ↪ F.V
  edges : (Fin t × Fin b) ↪ F.E
  localSrc : ∀ i e, (∃ u, F.src (edges (i,e)) = vertices (.inl u)) ∨
                    (∃ u, F.src (edges (i,e)) = vertices (.inr (i,u)))
  localDst : ∀ i e, (∃ u, F.dst (edges (i,e)) = vertices (.inl u)) ∨
                    (∃ u, F.dst (edges (i,e)) = vertices (.inr (i,u)))

variable {V : Type} (G : SimpleGraph V)

def PathOn (j : ℕ) (p : List V) : Prop :=
  p.length = j+1 ∧ p.Nodup ∧ p.IsChain G.Adj

def Ends (p : List V) (x y : V) : Prop := p.head? = some x ∧ p.getLast? = some y

noncomputable def paths [Fintype V] (j : ℕ) : Finset (List V) := by
  classical
  exact (univ.image (fun f : Fin (j+1) → V ↦ List.ofFn f)).filter (PathOn G j)

open scoped Classical in
def Rich [Fintype V] (j M : ℕ) (x y : V) : Prop := x ≠ y ∧
  M ≤ ((paths G j).filter (fun p ↦ Ends p x y)).card ∧
  ∀ Z : Finset V, Z.card ≤ M → ∃ p ∈ paths G j, Ends p x y ∧
    ∀ w ∈ p.tail.dropLast, w ∉ Z

def Reservoir [Fintype V] (j s Q M d : ℕ) : Prop :=
  ∃ v : V, ∃ R Y : Finset V, s ≤ R.card ∧ d^(j-1) ≤ Q*Y.card ∧ Disjoint R Y ∧
    (∀ x ∈ R, G.Adj v x) ∧ (∀ x ∈ R, ∀ y ∈ Y, Rich G j M x y)

def RichForces (k K j : ℕ) : Prop :=
  ∃ s : ℕ, ∀ Q : ℕ, ∃ M D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ), D ≤ d → (∀ v, G.degree v ≤ K*d) →
      Reservoir G j s Q M d → HubModel F k G

open scoped Classical in
def Tidy [Fintype V] (k d A L : ℕ) : Prop :=
  ∃ u v : V, ∃ c : V → ℕ, ∃ S : Finset (List V),
    d^(k+2) ≤ A * Fintype.card V * S.card ∧
    (∀ p ∈ S, PathOn G (k+2) p ∧ Ends p u v ∧
      ∀ i (hi : i < p.length), c (p[i]) = i) ∧
    (∀ a b : V, (S.filter (fun p ↦ p[1]? = some a ∧ p[k+1]? = some b)).card ≤ L) ∧
    (∀ i, 2 ≤ i → i ≤ k → ∀ a : V, (S.filter (fun p ↦ p[i]? = some a)).card ≤ L)

end E571
