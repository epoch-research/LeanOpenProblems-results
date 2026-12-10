import Submission.Pattern

/-! Distinctness and restriction facts for labelled edges in powers of an atom. -/
namespace E571.Low
open Function

variable (A : Atom) {p : ℕ}

def forgetArm : A.PV p → Fin A.r ⊕ Fin A.a := Sum.map id Prod.snd

@[simp] theorem forget_lift (i : Fin p) (x : Fin A.r ⊕ Fin A.a) :
    forgetArm A (A.liftV i x) = x := by cases x <;> rfl

def start (e : Fin p × Fin A.b) : A.PV p := A.liftV e.1 (A.src e.2)
def finish (e : Fin p × Fin A.b) : A.PV p := A.liftV e.1 (A.dst e.2)

theorem start_ne_finish (e e' : Fin p × Fin A.b) : start A e ≠ finish A e' := by
  intro h
  have h' := congrArg (A.side ∘ forgetArm A) h
  simp [Function.comp_apply, start, finish, A.src_side, A.dst_side] at h'

private theorem same_arm {x : Fin A.r ⊕ Fin A.a} {i j : Fin p} (hx : x.isRight)
    (h : A.liftV i x = A.liftV j x) : i = j := by
  cases x <;> simp_all [Atom.liftV]

theorem same_edge {e e' : Fin p × Fin A.b} (hs : start A e = start A e')
    (hf : finish A e = finish A e') : e = e' := by
  obtain ⟨i,k⟩ := e
  obtain ⟨j,l⟩ := e'
  have h : k = l := A.distinct (Prod.ext (by simpa [start] using congrArg (forgetArm A) hs)
    (by simpa [finish] using congrArg (forgetArm A) hf))
  subst l
  rcases A.independent k with h | h
  · exact Prod.ext (same_arm A h hs) rfl
  · exact Prod.ext (same_arm A h hf) rfl

abbrev Row (A : Atom) (p : ℕ) := Fin p × Fin A.b

def orientedL (s : Row A p → Bool) (e : Row A p) := if s e then finish A e else start A e
def orientedR (s : Row A p → Bool) (e : Row A p) := if s e then start A e else finish A e

theorem oriented_inj (s : Row A p → Bool) :
    Injective fun e ↦ (orientedL A s e, orientedR A s e) := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  cases hi : s i <;> cases hj : s j <;>
    simp only [orientedL,orientedR,hi,hj,Bool.false_eq_true,if_false,if_true] at h₁ h₂ <;>
    first | exact same_edge A h₁ h₂ | exact same_edge A h₂ h₁ |
            exact (start_ne_finish A _ _ h₁).elim | exact (start_ne_finish A _ _ h₁.symm).elim

theorem labelled_adj (e : Row A p) : (A.graph p).Adj (start A e) (finish A e) :=
  ⟨start_ne_finish A e e, Or.inl ⟨e.1, e.2, rfl, rfl⟩⟩

/-- Relabel only private vertices, leaving all roots fixed. -/
def relabel {t : ℕ} (g : Fin t → Fin p) : A.PV t → A.PV p :=
  Sum.map id (Prod.map g id)

theorem relabel_inj {t : ℕ} {g : Fin t → Fin p} (hg : Injective g) : Injective (relabel A g) :=
  injective_id.sumMap (hg.prodMap injective_id)

@[simp] theorem relabel_lift {t : ℕ} (g : Fin t → Fin p) (i : Fin t) (x : Fin A.r ⊕ Fin A.a) :
    relabel A g (A.liftV i x) = A.liftV (g i) x := by cases x <;> rfl

end E571.Low
