import Submission.PowerGraph
import Submission.HubBasic

/-! # Labels for the rooted branch-edge operation

A hub's name is its **old** side, not its new color. The inserted vertices are
indexed by a position and an old edge. Only the old interiors index spokes.
-/

namespace PowerAlgebra.Pattern

variable {r a b t : ℕ}

/-- Diagram of the clean power, using the canonical sides and the unique row of
an old edge (petal, edge of the base pattern). -/
def powerDiagram (P : Pattern r a b) (t : ℕ) : Hub.Diagram (PowerLabel r a t) (Fin t × Fin b) where
  side := P.powerSide
  left p := liftLabel p.1 (P.left p.2)
  right p := liftLabel p.1 (P.right p.2)
  left_side p := by simp [P.left_side]
  right_side p := by simp [P.right_side]
  simple := P.distinct_rows

@[simp] theorem powerDiagram_side (P : Pattern r a b) (t : ℕ) (x : PowerLabel r a t) :
    (P.powerDiagram t).side x = P.powerSide x := rfl

@[simp] theorem powerDiagram_graph (P : Pattern r a b) (t : ℕ) :
    (P.powerDiagram t).graph = P.powerGraph t := by
  ext x y
  rw [P.powerGraph_adj]
  change (∃ p : Fin t × Fin b, _) ↔ _
  simp only [Prod.exists, powerDiagram]

namespace HubLift

/-- Semantic label before reindexing as a `PowerAlgebra.Label`. -/
inductive Vertex (r a b m : ℕ) where
  | branch (v : Label r a)
  | hub (oldSide : Bool)
  | mid (e : Fin b) (j : Fin m)

variable {m : ℕ}

/-- Old root labels followed by the two named hubs. -/
def rootEquiv : Fin r ⊕ Bool ≃ Fin (r + 2) :=
  (Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv

/-- Old moving labels followed by private subdivision labels. -/
def innerEquiv : Fin a ⊕ (Fin m × Fin b) ≃ Fin (a + m*b) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- There is one row per (segment, old edge), and one direct spoke per old interior. -/
abbrev Row (a b m : ℕ) := (Fin (m+1) × Fin b) ⊕ Fin a

def rowEquiv : Row a b m ≃ Fin ((m+1)*b + a) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

/-- Number the named vertices, preserving precisely which ones are shared roots. -/
def encode : Vertex r a b m → Label (r+2) (a+m*b)
  | .branch (.inl u) => .inl (rootEquiv (.inl u))
  | .branch (.inr n) => .inr (innerEquiv (.inl n))
  | .hub c => .inl (rootEquiv (.inr c))
  | .mid e j => .inr (innerEquiv (.inr (j,e)))

private def decode : Label (r+2) (a+m*b) → Vertex r a b m
  | .inl u => Sum.elim (fun v => .branch (.inl v)) Vertex.hub (rootEquiv.symm u)
  | .inr n => Sum.elim (fun v => .branch (.inr v)) (fun p => .mid p.2 p.1) (innerEquiv.symm n)

/-- Equivalence with the flat label set required by `Pattern`. -/
def labelEquiv : Vertex r a b m ≃ Label (r+2) (a+m*b) where
  toFun := encode
  invFun := decode
  left_inv := by
    rintro (⟨u | n⟩ | c | ⟨e,j⟩) <;> simp [encode, decode]
  right_inv := by
    rintro (u | n)
    · obtain ⟨u | c, rfl⟩ := rootEquiv.surjective u <;> simp [decode, encode]
    · obtain ⟨n | ⟨j,e⟩, rfl⟩ := (innerEquiv (a := a) (b := b) (m := m)).surjective n <;>
        simp [decode, encode]

@[simp] theorem labelEquiv_apply (v : Vertex r a b m) : labelEquiv v = encode v := rfl

@[simp] theorem labelEquiv_symm_encode (v : Vertex r a b m) : labelEquiv.symm (encode v) = v :=
  labelEquiv.symm_apply_apply v

def IsInner : Vertex r a b m → Prop
  | .branch (.inr _) | .mid .. => True
  | _ => False

lemma exists_encode_inr {v : Vertex r a b m} (hv : IsInner v) :
    ∃ n, encode v = Sum.inr n := by
  rcases v with ⟨u | n⟩ | c | ⟨e,j⟩ <;> simp_all [IsInner, encode]

end HubLift
end PowerAlgebra.Pattern
