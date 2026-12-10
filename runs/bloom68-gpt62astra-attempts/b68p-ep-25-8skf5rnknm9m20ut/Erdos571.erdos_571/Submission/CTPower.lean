import Submission.CTLayout

/-! Independent-root templates and their powers. Edge labels stay private
as each edge uses a nonroot. -/
namespace E571.CT
open SimpleGraph Function
noncomputable section

structure Template where
  R : Type
  I : Type
  E : Type
  [finR : Fintype R]
  [finI : Fintype I]
  [finE : Fintype E]
  D : Layout (R ⊕ I) E
  touch : ∀ e, (∃ u, D.fst e = .inr u) ∨ ∃ u, D.snd e = .inr u

attribute [instance] Template.finR Template.finI Template.finE

namespace Template
variable (T : Template)
abbrev V := T.R ⊕ T.I
abbrev PV (t : ℕ) := T.R ⊕ (Fin t × T.I)
abbrev PE (t : ℕ) := Fin t × T.E

def slot {t : ℕ} (i : Fin t) : T.V → T.PV t := Sum.map id fun u ↦ (i,u)
def forget {t : ℕ} : T.PV t → T.V := Sum.map id Prod.snd
@[simp] theorem forget_slot {t : ℕ} (i : Fin t) (v : T.V) : T.forget (T.slot i v) = v := by
  cases v <;> rfl

private theorem private_edges (t : ℕ) : Injective fun p : T.PE t ↦
    s(T.slot p.1 (T.D.fst p.2), T.slot p.1 (T.D.snd p.2)) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  change s(T.slot i (T.D.fst e), T.slot i (T.D.snd e)) =
    s(T.slot j (T.D.fst f), T.slot j (T.D.snd f)) at h
  have hef : e = f := T.D.uniq (by simpa [Sym2.map_mk] using congrArg (Sym2.map T.forget) h)
  subst f
  refine Prod.ext ?_ rfl
  change i = j
  rcases Sym2.eq_iff.mp h with ⟨a,b⟩ | ⟨a,_⟩
  · rcases T.touch e with ⟨u,hu⟩ | ⟨u,hu⟩
    · rw [hu] at a; exact congrArg Prod.fst (Sum.inr.inj a)
    · rw [hu] at b; exact congrArg Prod.fst (Sum.inr.inj b)
  · exact (T.D.diff e (congrArg T.D.col (by simpa using congrArg T.forget a))).elim

def power (t : ℕ) : Layout (T.PV t) (T.PE t) where
  fst p := T.slot p.1 (T.D.fst p.2)
  snd p := T.slot p.1 (T.D.snd p.2)
  col v := T.D.col (T.forget v)
  diff p := by simp only [forget_slot]; exact T.D.diff _
  uniq := T.private_edges t

@[simp] theorem power_col_slot {t : ℕ} (i : Fin t) (v : T.V) :
    (T.power t).col (T.slot i v) = T.D.col v := by simp [power]
@[simp] theorem power_left {t : ℕ} (i : Fin t) (e : T.E) :
    (T.power t).left (i,e) = T.slot i (T.D.left e) := by
  cases h : T.D.col (T.D.fst e) <;> simp [Layout.left,power,h]
@[simp] theorem power_right {t : ℕ} (i : Fin t) (e : T.E) :
    (T.power t).right (i,e) = T.slot i (T.D.right e) := by
  cases h : T.D.col (T.D.fst e) <;> simp [Layout.right,power,h]

abbrev PowerPattern (t : ℕ) : Pat := (T.power t).pat

/-- The uncolored host bound and the compatible, two-colored bound are propagated together. -/
def Ordinary {V : Type} (H : SimpleGraph V) (β : ℝ) : Prop := ∃ C : ℕ, ∀ {W : Type} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj], H.Free G →
      (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ) ^ (1+β)

def Bounds (β : ℝ) : Prop := ∀ t : ℕ, 2 ≤ t →
  Ordinary (T.power t).graph β ∧ Upper (T.PowerPattern t) β

end Template
end
end E571.CT
