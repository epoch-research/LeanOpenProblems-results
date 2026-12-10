import Submission.Pattern

/-!
# The undirected power of a rooted pattern
-/

open SimpleGraph

namespace Erdos571.Pattern

variable {R U E : Type*} (T : Pattern R U E)

def flip (o : E → Bool) : Pattern R U E where
  endpt e j := if o e then T.endpt e (!j) else T.endpt e j

def NoLoops : Prop := ∀ e, T.endpt e false ≠ T.endpt e true

def SimpleEdges : Prop := ∀ o : E → Bool, (T.flip o).Distinct

def power (t : ℕ) : SimpleGraph (R ⊕ (Fin t × U)) where
  Adj u v := u ≠ v ∧ ∃ (l : Fin t) (e : E) (j : Bool),
    u = atCopy l (T.endpt e j) ∧ v = atCopy l (T.endpt e (!j))
  symm := ⟨fun u v ⟨hne,l,e,j,hu,hv⟩ =>
    ⟨hne.symm,l,e,!j, hv, by simpa using hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Erdos571.Pattern
