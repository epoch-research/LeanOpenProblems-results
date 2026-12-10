import Submission.Rooted

namespace E571.Shape

def project (T : Shape) {t : ℕ} : T.Vert t → T.R ⊕ T.U
  | .inl r => .inl r
  | .inr p => .inr p.2

@[simp] theorem project_liftV (T : Shape) {t : ℕ} (i : Fin t) (v : T.R ⊕ T.U) :
    T.project (T.liftV i v) = v := by cases v <;> rfl

/-- Identify corresponding roots of the `t` copies and nothing else. -/
def power (T : Shape) (t : ℕ) : Frame where
  V := T.Vert t
  E := Fin t × T.E
  col := T.col ∘ T.project
  src := fun p => T.liftV p.1 (T.src p.2)
  dst := fun p => T.liftV p.1 (T.dst p.2)
  src_col := by simp
  dst_col := by simp
  simple := by
    rintro ⟨i,e⟩ ⟨j,d⟩ h
    have hs := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    change T.liftV i (T.src e) = T.liftV j (T.src d) at hs
    change T.liftV i (T.dst e) = T.liftV j (T.dst d) at ht
    have he : e = d := T.simple (Prod.ext (by simpa using congrArg T.project hs)
        (by simpa using congrArg T.project ht))
    subst d
    rcases T.privateEdge e with ⟨u,hu⟩ | ⟨u,hu⟩
    · simpa [hu, liftV] using hs
    · simpa [hu, liftV] using ht

@[simp] theorem power_occurs (T : Shape) (t : ℕ) {W : Type} (G : SimpleGraph W) :
    (T.power t).Occurs G ↔ T.Copy t G := by
  constructor <;> rintro ⟨f,hf⟩
  · exact ⟨f,fun i e => hf (i,e)⟩
  · exact ⟨f,fun p => hf p.1 p.2⟩

/-- The upper estimate, with its constants allowed to depend on the number of copies. -/
def Good (T : Shape) (b : ℝ) : Prop := ∀ t, 0 < t → (T.power t).Rigid ∧ (T.power t).Upper b

end E571.Shape
