import Submission.CTPower

/-! Replace an old edge by a path with `m` private interior vertices, and
attach each old nonroot to its class cap. Both caps are new roots, even if a
class has no nonroots. -/
namespace E571.CT
open SimpleGraph Function
noncomputable section

/-- Parity as a color, chosen to start at false. -/
def bit : ℕ → Bool
  | 0 => false
  | n+1 => !(bit n)

def lastLevel (m : ℕ) (b : Bool) : ℕ := if b then m+1 else 0

namespace Template
variable (T : Template) (m : ℕ)
abbrev NR := Bool ⊕ T.R
abbrev NI := T.I ⊕ (T.E × Fin m)
abbrev NE := T.I ⊕ (T.E × Fin (m+1))
abbrev NV := T.NR ⊕ T.NI m

def old : T.V → T.NV m := Sum.map Sum.inr Sum.inl
abbrev newCap (b : Bool) : T.NV m := .inl (.inl b)
abbrev center (e : T.E) (k : Fin m) : T.NV m := .inr (.inr (e,k))

theorem old_inj : Injective (T.old m) := by
  rintro (x|x) (y|y) h <;> simp_all [old]

def curve (e : T.E) : Seq (T.NV m) (m+1) := Fin.cases (T.old m (T.D.left e))
  (Fin.lastCases (T.old m (T.D.right e)) (T.center m e))

@[simp] theorem curve_zero (e : T.E) : T.curve m e 0 = T.old m (T.D.left e) := rfl
@[simp] theorem curve_last (e : T.E) : T.curve m e (.last (m+1)) = T.old m (T.D.right e) := by
  rw [← Fin.succ_last]; simp only [curve,Fin.cases_succ,Fin.lastCases_last]
@[simp] theorem curve_inner (e : T.E) (k : Fin m) : T.curve m e k.castSucc.succ = T.center m e k := by
  simp [curve]

def height : T.NV m → ℕ
  | .inl (.inl b) => lastLevel m b + 1
  | .inl (.inr r) => lastLevel m (T.D.col (.inl r))
  | .inr (.inl u) => lastLevel m (T.D.col (.inr u))
  | .inr (.inr (_,k)) => k.val+1

@[simp] theorem height_old (v : T.V) : T.height m (T.old m v) = lastLevel m (T.D.col v) := by
  cases v <;> rfl
@[simp] theorem height_curve (e : T.E) (a : Fin (m+1+1)) : T.height m (T.curve m e a) = a.val := by
  induction a using Fin.cases with
  | zero => simp [lastLevel]
  | succ a =>
    induction a using Fin.lastCases with
    | last => simp [lastLevel]
    | cast k => simp [height]

theorem curve_ne_cap (e : T.E) (a : Fin (m+1+1)) (b : Bool) : T.curve m e a ≠ T.newCap m b := by
  have h (v : T.V) : T.old m v ≠ T.newCap m b := by cases v <;> simp [old]
  induction a using Fin.cases with
  | zero => exact h _
  | succ a =>
    induction a using Fin.lastCases with
    | last => simpa only [Fin.succ_last,curve_last] using h (T.D.right e)
    | cast k => simp only [curve_inner, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Either this segment spans both endpoints, or one specified end of the
segment bears the private label of the old edge. This includes `m = 0`. -/
private theorem segment_cases (i : Fin (m+1)) :
    (∀ e, T.curve m e i.castSucc = T.old m (T.D.left e) ∧
      T.curve m e i.succ = T.old m (T.D.right e)) ∨
    (∃ k, ∀ e, T.curve m e i.castSucc = T.center m e k) ∨
    (∃ k, ∀ e, T.curve m e i.succ = T.center m e k) := by
  induction i using Fin.cases with
  | zero =>
    cases m with
    | zero => exact .inl fun e ↦ ⟨rfl, by exact T.curve_last 0 e⟩
    | succ m => exact .inr (.inr ⟨0, fun e ↦ T.curve_inner (m+1) e 0⟩)
  | succ k => exact .inr (.inl ⟨k, fun e ↦ T.curve_inner m e k⟩)

def start : T.NE m → T.NV m
  | .inl u => T.newCap m (T.D.col (.inr u))
  | .inr (e,i) => T.curve m e i.castSucc

def finish : T.NE m → T.NV m
  | .inl u => T.old m (.inr u)
  | .inr (e,i) => T.curve m e i.succ

private theorem height_step (j : T.NE m) : bit (T.height m (T.start m j)) ≠ bit (T.height m (T.finish m j)) := by
  rcases j with u|⟨e,i⟩
  · simp only [start,finish,height_old]; change (!(bit _)) ≠ bit _
    exact Bool.not_ne_self _
  · simp only [start,finish,height_curve,Fin.val_castSucc,Fin.val_succ,bit]; exact (Bool.not_ne_self _).symm

private theorem segment_inj {e f : T.E} {i j : Fin (m+1)}
    (h : s(T.curve m e i.castSucc,T.curve m e i.succ) = s(T.curve m f j.castSucc,T.curve m f j.succ)) :
    (e,i) = (f,j) := by
  rcases Sym2.eq_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩
  · have hij : i = j := Fin.ext (by simpa using congrArg (T.height m) a)
    subst j
    refine Prod.ext ?_ rfl
    change e = f
    rcases T.segment_cases m i with hz | ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [(hz e).1, (hz f).1] at a
      rw [(hz e).2, (hz f).2] at b
      exact T.D.sorted_inj (Prod.ext (T.old_inj m a) (T.old_inj m b))
    · rw [hk,hk] at a; exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj a))
    · rw [hk,hk] at b; exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj b))
  · have h₁ := congrArg (T.height m) a; have h₂ := congrArg (T.height m) b
    simp only [height_curve, Fin.val_castSucc, Fin.val_succ] at h₁ h₂; omega

private theorem new_unique : Injective fun j ↦ s(T.start m j,T.finish m j) := by
  rintro (u|⟨e,i⟩) (v|⟨f,j⟩) h
  · simp [start, finish, old] at h; exact congrArg Sum.inl h.2
  · rcases Sym2.eq_iff.mp h with ⟨a,_⟩ | ⟨a,_⟩ <;> exact (T.curve_ne_cap m _ _ _ a.symm).elim
  · rcases Sym2.eq_iff.mp h with ⟨a,_⟩ | ⟨_,a⟩ <;> exact (T.curve_ne_cap m _ _ _ a).elim
  · exact congrArg Sum.inr (T.segment_inj m h)

private theorem new_touch (j : T.NE m) : (∃ u, T.start m j = .inr u) ∨ ∃ u, T.finish m j = .inr u := by
  rcases j with u | ⟨e,i⟩
  · exact .inr ⟨_,rfl⟩
  change (∃ u, T.curve m e i.castSucc = .inr u) ∨ ∃ u, T.curve m e i.succ = .inr u
  rcases T.segment_cases m i with hz | ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [(hz e).1,(hz e).2]
    have h (x : T.V) (h' : ∃ u, x = .inr u) : ∃ u, T.old m x = .inr u := by
      obtain ⟨u,rfl⟩ := h'; exact ⟨_,rfl⟩
    rcases Sym2.eq_iff.mp (T.D.sorted e) with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> rw [hl,hr]
    · exact (T.touch e).imp (h _) (h _)
    · exact (T.touch e).symm.imp (h _) (h _)
  · exact .inl ⟨_,hk e⟩
  · exact .inr ⟨_,hk e⟩

def child : Template where
  R := T.NR
  I := T.NI m
  E := T.NE m
  D := ⟨T.start m, T.finish m, fun v ↦ bit (T.height m v), T.height_step m, T.new_unique m⟩
  touch := T.new_touch m

@[simp] theorem card_child_I : Fintype.card (T.child m).I = Fintype.card T.I + Fintype.card T.E*m := by
  change Fintype.card (T.NI m) = _; simp [NI]
@[simp] theorem card_child_E : Fintype.card (T.child m).E = Fintype.card T.I + Fintype.card T.E*(m+1) := by
  change Fintype.card (T.NE m) = _; simp [NE]

end Template
end
end E571.CT
