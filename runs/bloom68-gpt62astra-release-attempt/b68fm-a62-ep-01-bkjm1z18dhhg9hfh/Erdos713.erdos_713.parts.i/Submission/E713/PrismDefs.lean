import Submission.E713.Basis

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The chosen fixed graph has two rails of 64 branches each, with the last rung split. -/

open SimpleGraph Filter Topology
namespace Erdos713Partial.Prism

abbrev Ix := Fin 64
abbrev Branch := Bool × Ix
abbrev Row := Branch ⊕ Option Ix
abbrev Vertex := Row ⊕ (Branch × Bool)

def p0 (s : Branch) : Row := .inl s
def p1 (s : Branch) : Row := .inl (s.1, s.2+1)
def p2 (s : Branch) : Row := .inr (if s = (true,63) then none else some s.2)

def flag (r : Row) (s : Branch) := r = p0 s ∨ r = p1 s ∨ r = p2 s

def J : SimpleGraph Vertex where
  Adj
    | .inl r, .inr (s, _) | .inr (s, _), .inl r => flag r s
    | _, _ => False
  symm := ⟨by rintro (r|⟨s,b⟩) (r'|⟨s',b'⟩) h <;> exact h⟩
  loopless := ⟨by rintro (r|⟨s,b⟩) <;> exact id⟩

/-- A clean 64-cycle of paired entries supplies these injective point and witness names. -/
structure Placement {V : Type*} (G : SimpleGraph V) where
  row : Row ↪ V
  col : (Branch × Bool) ↪ V
  ne_rc : ∀ r s, row r ≠ col s
  on0 : ∀ s b, G.Adj (row (p0 s)) (col (s,b))
  on1 : ∀ s b, G.Adj (row (p1 s)) (col (s,b))
  on2 : ∀ s b, G.Adj (row (p2 s)) (col (s,b))

theorem Placement.contained {V : Type*} {G : SimpleGraph V} (p : Placement G) : J ⊑ G := by
  let f : Vertex → V := Sum.elim p.row p.col
  have hi : Function.Injective f := by
    rintro (r|s) (r'|s') h
    · exact congrArg Sum.inl (p.row.injective h)
    · exact (p.ne_rc r s' h).elim
    · exact (p.ne_rc r' s h.symm).elim
    · exact congrArg Sum.inr (p.col.injective h)
  refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
  rintro (r|⟨s,b⟩) (r'|⟨s',b'⟩) h
  · exact False.elim h
  · rcases h with h|h|h
    · subst r; exact p.on0 _ _
    · subst r; exact p.on1 _ _
    · subst r; exact p.on2 _ _
  · rcases h with h|h|h
    · subst r'; exact (p.on0 _ _).symm
    · subst r'; exact (p.on1 _ _).symm
    · subst r'; exact (p.on2 _ _).symm
  · exact False.elim h

end Erdos713Partial.Prism
