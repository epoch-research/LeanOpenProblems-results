import Submission.Parity
namespace EGProxy
open SimpleGraph
open EGCyclePacking
open scoped Classical
universe u w
/-- Physical graph `G`, surviving sites `W` with their graph `J`, and one remaining
cross-edge from every `t ∈ A` to its port outside the site set. -/
structure Model (V : Type u) (W : Type w) where
  G : SimpleGraph V
  J : SimpleGraph W
  A : Set W
  site : W ↪ V
  port : W → V
  internal : ∀ {x y}, J.Adj x y → G.Adj (site x) (site y)
  spoke : ∀ {x}, x ∈ A → G.Adj (port x) (site x)
  outside : ∀ {x}, x ∈ A → port x ∉ Set.range site

variable {V : Type u} {W : Type w}
namespace Model
variable (M : Model V W)
/-- Join a proxy to just the dangling targets. -/
def rel : Option W → Option W → Prop
  | none, none => False
  | some x, none | none, some x => x ∈ M.A
  | some x, some y => M.J.Adj x y

def Q : SimpleGraph (Option W) where
  Adj := M.rel
  symm := ⟨by rintro (_|x) (_|y) h <;> simp_all [rel, SimpleGraph.adj_comm]⟩
  loopless := ⟨by rintro (_|x); exact id; exact M.J.loopless.irrefl x⟩

@[simp] lemma adj_some_some {x y : W} : M.Q.Adj (some x) (some y) ↔ M.J.Adj x y := Iff.rfl
@[simp] lemma adj_none_some {x : W} : M.Q.Adj none (some x) ↔ x ∈ M.A := Iff.rfl
@[simp] lemma adj_some_none {x : W} : M.Q.Adj (some x) none ↔ x ∈ M.A := Iff.rfl

/-- The physical edges represented by a quotient edge set. -/
def phys (E : Set (Sym2 (Option W))) : Set (Sym2 V) :=
  (Sym2.map M.site '' ((Sym2.map (@some W)) ⁻¹' E)) ∪
  {e | ∃ t : W, s(none, some t) ∈ E ∧ e = s(M.port t, M.site t)}

def repr (K : M.Q.Subgraph) : Set (Sym2 V) := M.phys K.edgeSet

/-- Description of a cycle meeting the proxy, with that proxy punched out. -/
structure Arc (K : M.Q.Subgraph) where
  a : W
  b : W
  ha : K.Adj none (some a)
  hb : K.Adj none (some b)
  ne : a ≠ b
  p : M.G.Walk (M.site a) (M.site b)
  path : p.IsPath
  support : ∀ x ∈ p.support, x ∈ Set.range M.site
  edges : M.repr K = {e | e ∈ p.edges} ∪ {s(M.port a, M.site a), s(M.port b, M.site b)}

variable [Fintype V] [Fintype W]
/-- A piece may be ready, or need one router. -/
inductive Blueprint (K : M.Q.Subgraph) where
  | done (L : M.G.Subgraph) (good : Good L) (edges : L.edgeSet = M.repr K)
  | arc (data : M.Arc K)
end Model
end EGProxy
