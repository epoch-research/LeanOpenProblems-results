import Submission.Parts.Pattern

/-! The graph of a tuple of multivariate functions. The two vertex classes have
 the same coordinate set `U ⊕ A`; the last `A` coordinates on the right are outputs. -/

noncomputable section
namespace ET.LowerBound

abbrev Space (U A : Type) := U ⊕ A
abbrev Input (U A : Type) := Space U A ⊕ U
abbrev Host (U A K : Type) := Bool × (Space U A → K)

variable {U A K : Type}

def joint (x y : Space U A → K) : Input U A → K := Sum.elim x (y ∘ Sum.inl)

def Row (f : (Input U A → K) → A → K) (v w : Host U A K) : Prop :=
  v.1 = false ∧ w.1 = true ∧ ∀ a, w.2 (.inr a) = f (joint v.2 w.2) a

def hostGraph (f : (Input U A → K) → A → K) : SimpleGraph (Host U A K) :=
  SimpleGraph.fromRel (Row f)

/-- Distinct incidence edges have distinct inputs: the missing coordinates on the
 right vertex are determined by the value of the generator. -/
theorem row_determined {f : (Input U A → K) → A → K} {v w v' w' : Host U A K}
    (h : Row f v w) (h' : Row f v' w') (he : joint v.2 w.2 = joint v'.2 w'.2) :
    v = v' ∧ w = w' := by
  constructor
  · exact Prod.ext (h.1.trans h'.1.symm) (funext fun b => congrFun he (.inl b))
  · refine Prod.ext (h.2.1.trans h'.2.1.symm) (funext ?_)
    rintro (u|a)
    · exact congrFun he (.inr u)
    · rw [h.2.2, h'.2.2, he]

abbrev PtEnd (P : Pat) {s : ℕ} (e : Fin s × P.E) (b : Bool) := P.vid e.1 (P.ep e.2 b)

theorem named_adj (P : Pat) {s : ℕ} (e : Fin s × P.E) :
    (P.graph s).Adj (PtEnd P e false) (PtEnd P e true) := by
  refine ⟨?_, Or.inl ⟨e.1,e.2,rfl,rfl⟩⟩
  intro h
  have hc := congrArg (P.col ∘ P.orig) h
  simp [PtEnd, P.ec] at hc

/-- Endpoint equality up to orientation identifies the *named* edge, including
 its petal, by simplicity and the private endpoint hypothesis. -/
theorem named_inj (P : Pat) {s : ℕ} {e e' : Fin s × P.E} {b b' : Bool}
    (h : PtEnd P e b = PtEnd P e' b') (hh : PtEnd P e (!b) = PtEnd P e' (!b')) : e = e' := by
  have hb : b = b' := by simpa [PtEnd, P.ec] using congrArg (P.col ∘ P.orig) h
  subst b'
  have hall (k : Bool) : PtEnd P e k = PtEnd P e' k := by cases b <;> cases k <;> assumption
  have he : e.2 = e'.2 := P.simple (funext fun k => by simpa [PtEnd] using congrArg P.orig (hall k))
  refine Prod.ext ?_ he
  obtain ⟨i,a,hi⟩ := P.priv e.2
  have hvid := hall i
  simp only [PtEnd, ← he, hi, Pat.vid, Sum.inr.injEq, Prod.mk.injEq, true_and] at hvid
  exact hvid

/-- Relabel the petals by an injection, keeping the roots fixed. -/
def petals (P : Pat) {s t : ℕ} (j : Fin s ↪ Fin t) : P.PV s ↪ P.PV t :=
  Function.Embedding.sumMap (Function.Embedding.refl P.R)
    (Function.Embedding.prodMap (Function.Embedding.refl P.A) j)

@[simp] theorem petals_vid (P : Pat) {s t : ℕ} (j : Fin s ↪ Fin t) (i : Fin s) (x : P.R ⊕ P.A) :
    petals P j (P.vid i x) = P.vid (j i) x := by cases x <;> rfl

/-- Extract rows from an uncolored copy: the orientations may differ edge by edge. -/
theorem oriented_rows (P : Pat) {s t : ℕ} {f : (Input U P.A → K) → P.A → K}
    (g : (P.graph t).Copy (hostGraph f)) (j : Fin s ↪ Fin t) :
    ∃ dir : Fin s × P.E → Bool, ∀ e,
      Row f (g (petals P j (PtEnd P e (dir e)))) (g (petals P j (PtEnd P e (!(dir e))))) := by
  classical
  have h (e : Fin s × P.E) : ∃ b, Row f (g (petals P j (PtEnd P e b)))
      (g (petals P j (PtEnd P e (!b)))) := by
    have ha := g.toHom.map_rel' (named_adj P (j e.1, e.2))
    rcases ha.2 with h'|h'
    · exact ⟨false, by simpa [PtEnd] using h'⟩
    · exact ⟨true, by simpa [PtEnd] using h'⟩
  exact Classical.skolem.mp h

end ET.LowerBound
