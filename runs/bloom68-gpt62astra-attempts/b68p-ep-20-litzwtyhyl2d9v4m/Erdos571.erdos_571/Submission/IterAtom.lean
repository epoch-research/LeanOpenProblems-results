import Submission.IterBase
import Submission.IterQ

/-! One rooted iteration: retain both apices, but keep apex edges only to old private vertices. -/
namespace E571.Iter
noncomputable section
open Function SimpleGraph

abbrev Roots (A : Atom) := Bool ⊕ Fin A.r
abbrev Private (A : Atom) (k : ℕ) := Fin A.a ⊕ (Fin A.b × Fin k)

def rootCode (A : Atom) : Roots A ≃ Fin (2+A.r) := Fintype.equivFinOfCardEq (by simp [Roots])

def privCode (A : Atom) (k : ℕ) : Private A k ≃ Fin (A.a+k*A.b) :=
  Fintype.equivFinOfCardEq (by simp [Private, mul_comm])

private def partitionQ (A : Atom) (k : ℕ) : (single A).QV k ≃ (Roots A ⊕ Private A k) where
  toFun
    | .inl s => .inl (.inl s)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr v)) => .inr (.inl v)
    | .inr (.inr z) => .inr (.inr z)
  invFun
    | .inl (.inl s) => .inl s
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (.inl v) => .inr (.inl (.inr v))
    | .inr (.inr z) => .inr (.inr z)
  left_inv := by rintro (s|(r|v)|z) <;> rfl
  right_inv := by rintro ((s|r)|v|z) <;> rfl

/-- Classification into new root and private labels. -/
def pack (A : Atom) (k : ℕ) : (single A).QV k ≃ Fin (2+A.r) ⊕ Fin (A.a+k*A.b) :=
  (partitionQ A k).trans (Equiv.sumCongr (rootCode A) (privCode A k))

@[simp] lemma pack_apex (A : Atom) (k : ℕ) (s : Bool) :
    pack A k (.inl s) = .inl (rootCode A (.inl s)) := rfl
@[simp] lemma pack_root (A : Atom) (k : ℕ) (r : Fin A.r) :
    pack A k (.inr (.inl (.inl r))) = .inl (rootCode A (.inr r)) := rfl
@[simp] lemma pack_private (A : Atom) (k : ℕ) (v : Fin A.a) :
    pack A k (.inr (.inl (.inr v))) = .inr (privCode A k (.inl v)) := rfl
@[simp] lemma pack_internal (A : Atom) (k : ℕ) (z : Fin A.b × Fin k) :
    pack A k (.inr (.inr z)) = .inr (privCode A k (.inr z)) := rfl

private lemma pack_original_right (A : Atom) (k : ℕ) (v : AV A) :
    (pack A k (.inr (.inl v))).isRight = v.isRight := by cases v <;> rfl

/-- Reuse the private-label enumeration at `k+1` as the edge-label enumeration.
The first summand indexes just the private apex edges, the second *all* the segments. -/
def stepEdge (A : Atom) (k : ℕ) : Fin (A.a+(k+1)*A.b) ↪ (single A).QE k where
  toFun e := Sum.map Sum.inr id ((privCode A (k+1)).symm e)
  inj' := (Sum.inr_injective.sumMap injective_id).comp (privCode A (k+1)).symm.injective

private lemma independent_raw (A : Atom) (k : ℕ) (u : Fin (A.a+(k+1)*A.b)) :
    (pack A k ((single A).qfrom k (stepEdge A k u))).isRight ∨
    (pack A k ((single A).qto k (stepEdge A k u))).isRight := by
  change (pack A k ((single A).qfrom k (Sum.map Sum.inr id ((privCode A (k+1)).symm u)))).isRight ∨
    (pack A k ((single A).qto k (Sum.map Sum.inr id ((privCode A (k+1)).symm u)))).isRight
  generalize (privCode A (k+1)).symm u = a
  rcases a with v|⟨e,j⟩
  · right; rfl
  · change (pack A k ((single A).pos k e j)).isRight ∨ (pack A k ((single A).pos k e (j.val+1))).isRight
    by_cases hi : j.val+1 ≤ k
    · right
      simp only [Pattern.pos, Nat.succ_ne_zero, ↓reduceDIte, hi]; rfl
    · by_cases hz : j.val = 0
      · simp only [hz,Pattern.pos,↓reduceDIte,Nat.succ_ne_zero,show ¬ 0+1 ≤ k by omega]
        rw [pack_original_right,pack_original_right]
        exact A.independent e
      · left
        simp only [Pattern.pos,hz,show j.val ≤ k by omega,↓reduceDIte]; rfl

/-- The new rooted atom: old roots and two new apex roots, with `k` private vertices
per old edge, and no apex-to-old-root edges. -/
abbrev step (A : Atom) (k : ℕ) : Atom where
  r := 2 + A.r
  a := A.a + k*A.b
  b := A.a + (k+1)*A.b
  src := fun u => pack A k (front (single A) k (stepEdge A k u))
  dst := fun u => pack A k (back (single A) k (stepEdge A k u))
  side := fun v => qcolor (single A) k ((pack A k).symm v)
  src_side := by simp [color_front]
  dst_side := by simp [color_back]
  distinct := by
    intro u v h
    apply (stepEdge A k).injective
    apply front_back_inj (single A) k
    exact Prod.ext ((pack A k).injective (congrArg Prod.fst h)) ((pack A k).injective (congrArg Prod.snd h))
  independent := by
    intro u; have h := independent_raw A k u
    unfold front back; split_ifs
    · exact h.symm
    · exact h

@[simp] lemma step_a (A : Atom) (k : ℕ) : (step A k).a = A.a + k*A.b := rfl
@[simp] lemma step_b (A : Atom) (k : ℕ) : (step A k).b = A.a + (k+1)*A.b := rfl

end
end E571.Iter
