import Submission.HubPatternLabels

/-! # Paths, direct spokes, and their bipartite row orientations -/

namespace PowerAlgebra.Pattern.HubLift

variable {r a b : ℕ} (P : Pattern r a b) (m : ℕ)

/-- Positions `0,...,m+1` on an old edge, always traversed from OLD left to OLD right. -/
def point (e : Fin b) : Fin (m+2) → Vertex r a b m :=
  Fin.cases (.branch (P.left e)) (Fin.lastCases (.branch (P.right e)) (Vertex.mid e))

@[simp] lemma point_zero (e : Fin b) : point P m e 0 = .branch (P.left e) := rfl

@[simp] lemma point_last (e : Fin b) : point P m e (Fin.last (m+1)) = .branch (P.right e) := by
  rw [← Fin.succ_last, point, Fin.cases_succ, Fin.lastCases_last]

@[simp] lemma point_mid (e : Fin b) (j : Fin m) : point P m e j.succ.castSucc = .mid e j := by
  rw [Fin.castSucc_succ, point, Fin.cases_succ, Fin.lastCases_castSucc]

/-- Eliminate a path position into the two branch ends or a moving interior. -/
lemma positions {C : Fin (m+2) → Prop} (h₀ : C 0) (hl : C (Fin.last (m+1)))
    (hi : ∀ j : Fin m, C j.succ.castSucc) : ∀ j, C j :=
  Fin.cases h₀ (Fin.lastCases (motive := fun j => C j.succ) hl hi)

/-- If the path length is even, both OLD classes are now on the false side.
The distinction between their hub names is nevertheless retained. -/
def branchSide (c : Bool) : Bool := c && (m+1).bodd

def color : Vertex r a b m → Bool
  | .branch v => branchSide m (P.side v)
  | .hub c => !(branchSide m c)
  | .mid _ j => (j.val + 1).bodd

@[simp] lemma color_point (e : Fin b) (j : Fin (m+2)) :
    color P m (point P m e j) = j.val.bodd := by
  apply positions m (C := fun j => color P m (point P m e j) = j.val.bodd) _ _ _ j
  · simp [color, branchSide, P.left_side]
  · simp [color, branchSide, P.right_side]
  · intro i; rw [point_mid]; rfl

/-- The old side is still recoverable on branch ends even when the new coloring
folds them together. Thus segments oriented by traversal go up one level. -/
private def level : Vertex r a b m → ℕ
  | .branch v => if P.side v then m+1 else 0
  | .mid _ j => j.val+1
  | .hub _ => 0

private lemma level_point (e : Fin b) (j : Fin (m+2)) :
    level P m (point P m e j) = j.val := by
  apply positions m (C := fun j => level P m (point P m e j) = j.val) _ _ _ j
  · simp [level, P.left_side]
  · simp [level, P.right_side]
  · intro i; rw [point_mid]; rfl

lemma point_ne_hub (e : Fin b) (c : Bool) (j : Fin (m+2)) : point P m e j ≠ .hub c := by
  apply positions m (C := fun j => point P m e j ≠ .hub c) _ _ _ j
  · simp
  · simp
  · intro i; rw [point_mid]; simp

/-- A length-one link has just its old ends. Otherwise at least one end of each
segment is a midpoint, whose label records the old edge. -/
private lemma segment_cases (j : Fin (m+1)) :
    (∀ e, point P m e j.castSucc = .branch (P.left e) ∧ point P m e j.succ = .branch (P.right e)) ∨
    (∃ i : Fin m, ∀ e, point P m e j.castSucc = .mid e i) ∨
    (∃ i : Fin m, ∀ e, point P m e j.succ = .mid e i) := by
  cases m with
  | zero =>
    obtain rfl : j = 0 := Fin.ext (by simp)
    exact Or.inl (fun e => ⟨point_zero P 0 e, point_last P 0 e⟩)
  | succ n =>
    cases j using Fin.cases with
    | zero => exact Or.inr (Or.inr ⟨0, fun e => point_mid P (n+1) e 0⟩)
    | succ j => exact Or.inr (Or.inl ⟨j, fun e => point_mid P (n+1) e j⟩)

/-- Unoriented source: path traversal starts at old left; a spoke starts at the hub. -/
def start : Row a b m → Vertex r a b m
  | .inl (j,e) => point P m e j.castSucc
  | .inr n => .hub (P.side (.inr n))

/-- Unoriented target. Spokes end only at old moving vertices. -/
def finish : Row a b m → Vertex r a b m
  | .inl (j,e) => point P m e j.succ
  | .inr n => .branch (.inr n)

lemma opposite (q : Row a b m) : color P m (finish P m q) = !(color P m (start P m q)) := by
  rcases q with ⟨j,e⟩ | n
  · simp [start, finish, Nat.bodd_succ]
  · simp [start, finish, color]

private lemma has_inner (q : Row a b m) : IsInner (start P m q) ∨ IsInner (finish P m q) := by
  rcases q with ⟨j,e⟩ | n
  · rcases segment_cases P m j with h | ⟨i,h⟩ | ⟨i,h⟩
    · rcases P.root_independent e with ⟨n,hn⟩ | ⟨n,hn⟩
      · exact Or.inl (by simp [start, (h e).1, hn, IsInner])
      · exact Or.inr (by simp [finish, (h e).2, hn, IsInner])
    · exact Or.inl (by simp [start, h, IsInner])
    · exact Or.inr (by simp [finish, h, IsInner])
  · exact Or.inr trivial

private lemma segment_injective {j k : Fin (m+1)} {e f : Fin b}
    (h₀ : point P m e j.castSucc = point P m f k.castSucc)
    (h₁ : point P m e j.succ = point P m f k.succ) : (j,e) = (k,f) := by
  have hj : j = k := Fin.ext (by simpa only [level_point, Fin.val_castSucc] using congrArg (level P m) h₀)
  subst k
  refine Prod.ext rfl ?_
  rcases segment_cases P m j with h | ⟨i,h⟩ | ⟨i,h⟩
  · rw [(h e).1, (h f).1] at h₀
    rw [(h e).2, (h f).2] at h₁
    exact P.simple (Prod.ext (Vertex.branch.inj h₀) (Vertex.branch.inj h₁))
  · rw [h e, h f] at h₀
    exact (Vertex.mid.inj h₀).1
  · rw [h e, h f] at h₁
    exact (Vertex.mid.inj h₁).1

/-- Distinct unordered segments cannot coincide in reverse (compare levels).
A path vertex is never a hub; distinct spokes have distinct old moving ends. -/
private lemma unordered_injective : Function.Injective (fun q => s(start P m q, finish P m q)) := by
  intro q q' h
  rcases q with ⟨j,e⟩ | n <;> rcases q' with ⟨k,f⟩ | n'
  · rcases Sym2.eq_iff.mp h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact congrArg Sum.inl (segment_injective P m h₀ h₁)
    · have h₂ := congrArg (level P m) h₀
      have h₃ := congrArg (level P m) h₁
      simp only [start, finish, level_point, Fin.val_castSucc, Fin.val_succ] at h₂ h₃
      omega
  · rcases Sym2.eq_iff.mp h with h | h
    · exact (point_ne_hub P m _ _ _ h.1).elim
    · exact (point_ne_hub P m _ _ _ h.2).elim
  · rcases Sym2.eq_iff.mp h with h | h
    · exact (point_ne_hub P m _ _ _ h.1.symm).elim
    · exact (point_ne_hub P m _ _ _ h.1.symm).elim
  · rcases Sym2.eq_iff.mp h with h | h
    · exact congrArg Sum.inr (Sum.inr.inj (Vertex.branch.inj h.2))
    · cases h.1

/-- Put the false vertex first, reversing some path segments and some spokes. -/
def oriented (q : Row a b m) : Vertex r a b m × Vertex r a b m :=
  if color P m (start P m q) then (finish P m q, start P m q) else (start P m q, finish P m q)

lemma oriented_cases (q : Row a b m) :
    oriented P m q = (start P m q, finish P m q) ∨ oriented P m q = (finish P m q, start P m q) := by
  unfold oriented; split <;> simp

lemma oriented_colors (q : Row a b m) :
    color P m (oriented P m q).1 = false ∧ color P m (oriented P m q).2 = true := by
  cases h : color P m (start P m q) <;> simp [oriented, opposite, h]

lemma oriented_inner (q : Row a b m) : IsInner (oriented P m q).1 ∨ IsInner (oriented P m q).2 := by
  rcases oriented_cases P m q with h | h <;> rw [h]
  · exact has_inner P m q
  · exact (has_inner P m q).symm

lemma oriented_injective : Function.Injective (oriented P m) := by
  have hu (q : Row a b m) : s((oriented P m q).1, (oriented P m q).2) = s(start P m q, finish P m q) := by
    rcases oriented_cases P m q with h | h
    · rw [h]
    · rw [h]; exact Sym2.eq_swap
  intro q q' he
  apply unordered_injective P m
  exact (hu q).symm.trans ((congrArg (fun p => s(p.1, p.2)) he).trans (hu q'))

end PowerAlgebra.Pattern.HubLift
