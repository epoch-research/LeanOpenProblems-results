import Submission.HubLightPaths

/-! The two hubs and the two branch roles have distinct palettes;
all interior vertices share a fifth palette. -/
namespace Hub.Light
variable {V : Type} {m : ℕ}

abbrev Layer := Bool ⊕ Bool ⊕ Unit

/-- Prescribed colors of `a,u,w₁,…,wₘ,v,b`. -/
def word (m : ℕ) (i : Fin (m+4)) : Layer :=
  if i.val = 0 then .inl false else if i.val = m+3 then .inl true else
  if i.val = 1 then .inr (.inl false) else if i.val = m+2 then .inr (.inl true)
  else .inr (.inr ())

@[simp] theorem word_start : word m 0 = .inl false := by simp [word]
@[simp] theorem word_end : word m (Fin.last _) = .inl true := by simp [word]

@[simp] theorem word_left : word m ((0 : Fin (m+2)).succ.castSucc) = .inr (.inl false) := by
  simp [word]

@[simp] theorem word_right : word m ((Fin.last (m+1)).succ.castSucc) = .inr (.inl true) := by
  simp [word]

@[simp] theorem word_inside (i : Fin m) : word m i.succ.castSucc.succ.castSucc = .inr (.inr ()) := by
  have ha : i.val ≠ m+1 := by omega
  have hb : i.val ≠ m := by omega
  simp [word,ha,hb]

end Hub.Light
