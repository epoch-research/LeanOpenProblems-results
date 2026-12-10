import Submission.Construction.Defs

/-! # One step on a rooted template

The two new pivots are roots, as are the old roots. Only old free vertices
receive spokes; every interior vertex belongs to its own edge ID.
-/

namespace TuranLift.Step

abbrev RootTy (R : Type) := Bool ⊕ R
abbrev FreeTy (A E : Type) (h : ℕ) := A ⊕ E × Fin h
abbrev EdgeTy (A E : Type) (h : ℕ) := A ⊕ E × Fin (h+1)
abbrev Vertex (R A E : Type) (h : ℕ) := RootTy R ⊕ FreeTy A E h

variable {R A E : Type} {h : ℕ}

def old : R ⊕ A → Vertex R A E h
  | .inl r => .inl (.inr r)
  | .inr a => .inr (.inl a)

abbrev pivot (b : Bool) : Vertex R A E h := .inl (.inl b)
abbrev mid (e : E) (i : Fin h) : Vertex R A E h := .inr (.inr (e,i))

def strand (T : Template R A E) (h : ℕ) (e : E) : Fin (h+2) → Vertex R A E h :=
  chain (old (T.lo e)) (old (T.hi e)) (mid e)

@[simp] theorem strand_zero (T : Template R A E) (e : E) :
    strand T h e 0 = old (T.lo e) := by simp [strand, chain]

@[simp] theorem strand_last (T : Template R A E) (e : E) :
    strand T h e (Fin.last (h+1)) = old (T.hi e) := by simp [strand, chain]

@[simp] theorem strand_mid (T : Template R A E) (e : E) (i : Fin h) :
    strand T h e i.castSucc.succ = mid e i := by simp [strand, chain]

/-- Eliminate a position as an endpoint or a specific midpoint. -/
theorem positions {P : Fin (h+2) → Prop} (lo : P 0) (hi : P (Fin.last (h+1)))
    (interior : ∀ i : Fin h, P i.castSucc.succ) : ∀ k, P k := by
  intro k
  cases k using Fin.cases with
  | zero => exact lo
  | succ k =>
    cases k using Fin.lastCases with
    | last => exact hi
    | cast i => exact interior i

/-- With at least one midpoint, every segment has a midpoint as an endpoint. -/
theorem segment_mid (T : Template R A E) (n : ℕ) (e : E) (i : Fin (n+1+1)) :
    (∃ k, strand T (n+1) e i.castSucc = mid e k) ∨
    (∃ k, strand T (n+1) e i.succ = mid e k) := by
  cases i using Fin.lastCases with
  | last => exact Or.inl ⟨Fin.last n, strand_mid T e (Fin.last n)⟩
  | cast k => exact Or.inr ⟨k, strand_mid T e k⟩

/-- For even `h` we keep the old colors; for odd `h` all old nodes coincide in color. -/
def oldColor (h : ℕ) (b : Bool) : Bool := if h % 2 = 0 then b else false

def alternate (b : Bool) (n : ℕ) : Bool := if n % 2 = 0 then b else !b

def color (T : Template R A E) (h : ℕ) : Vertex R A E h → Bool
  | .inl (.inl b) => !(oldColor h b)
  | .inl (.inr r) => oldColor h (T.side (.inl r))
  | .inr (.inl a) => oldColor h (T.side (.inr a))
  | .inr (.inr (e,i)) => alternate (oldColor h (T.side (T.lo e))) (i.val+1)

@[simp] theorem color_old (T : Template R A E) (w : R ⊕ A) :
    color T h (old w) = oldColor h (T.side w) := by cases w <;> rfl

def liftTemplate (T : Template R A E) (h : ℕ) :
    Template (RootTy R) (FreeTy A E h) (EdgeTy A E h) where
  lo := Sum.elim (fun a => pivot (T.side (.inr a))) (fun p => strand T h p.1 p.2.castSucc)
  hi := Sum.elim (fun a => old (.inr a)) (fun p => strand T h p.1 p.2.succ)
  side := color T h

end TuranLift.Step
