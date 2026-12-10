import Submission.Core

/-! # Subdivide a rooted pattern and attach its nonroots to two new roots -/

namespace E571

namespace Rooted.Expansion

abbrev Root (F : Rooted) := Bool ⊕ F.Root
abbrev Inn (F : Rooted) (l : ℕ) := F.Inn ⊕ F.E × Fin l
abbrev Edge (F : Rooted) (l : ℕ) := F.Inn ⊕ F.E × Fin (l+1)
abbrev Vertex (F : Rooted) (l : ℕ) := Root F ⊕ Inn F l

variable (F : Rooted) (l : ℕ)

def apexV (b : Bool) : Vertex F l := .inl (.inl b)

def oldV : F.Root ⊕ F.Inn → Vertex F l
  | .inl v => .inl (.inr v)
  | .inr v => .inr (.inl v)

def midV (e : F.E) (i : Fin l) : Vertex F l := .inr (.inr (e,i))

/-- Color of an old branch in terms of its old side. -/
def branchSide (l : ℕ) (s : Bool) := s && (l+1).bodd

def side : Vertex F l → Bool
  | .inl (.inl s) => !(branchSide l s)
  | .inl (.inr v) => branchSide l (F.side (.inl v))
  | .inr (.inl u) => branchSide l (F.side (.inr u))
  | .inr (.inr (_,i)) => (i.val + 1).bodd

@[simp] theorem side_oldV (v : F.Root ⊕ F.Inn) :
    side F l (oldV F l v) = branchSide l (F.side v) := by
  cases v <;> rfl

@[simp] theorem side_apexV (s : Bool) : side F l (apexV F l s) = !(branchSide l s) := rfl
@[simp] theorem side_midV (e : F.E) (i : Fin l) :
    side F l (midV F l e i) = (i.val+1).bodd := rfl

/-- A position on the path replacing an old edge, numbered from its old left endpoint. -/
def pathPos (e : F.E) (r : Fin (l+2)) : Vertex F l :=
  Fin.cases (oldV F l (F.left e))
    (Fin.lastCases (oldV F l (F.right e)) (midV F l e)) r

@[simp] theorem pathPos_zero (e : F.E) : pathPos F l e 0 = oldV F l (F.left e) := rfl
@[simp] theorem pathPos_last (e : F.E) :
    pathPos F l e (Fin.last (l+1)) = oldV F l (F.right e) := by
  rw [← Fin.succ_last]; simp only [pathPos, Fin.cases_succ, Fin.lastCases_last]
@[simp] theorem pathPos_inside (e : F.E) (i : Fin l) :
    pathPos F l e i.castSucc.succ = midV F l e i := by simp [pathPos]

theorem position_cases (r : Fin (l+2)) :
    r = 0 ∨ r = Fin.last (l+1) ∨ ∃ i : Fin l, r = i.castSucc.succ := by
  cases r using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j => cases j using Fin.lastCases with
    | last => exact Or.inr (Or.inl rfl)
    | cast i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem side_pathPos (e : F.E) (r : Fin (l+2)) :
    side F l (pathPos F l e r) = r.val.bodd := by
  rcases position_cases l r with rfl | rfl | ⟨i,rfl⟩ <;>
    simp [branchSide, F.left_side, F.right_side]

/-- Start in path order (on an apex incidence, start at the old nonroot). -/
def start : Edge F l → Vertex F l
  | .inl u => oldV F l (.inr u)
  | .inr (e,r) => pathPos F l e r.castSucc

def finish : Edge F l → Vertex F l
  | .inl u => apexV F l (F.side (.inr u))
  | .inr (e,r) => pathPos F l e r.succ

/-- Ordered endpoints with the new `false` side first. -/
def ends (a : Edge F l) : Vertex F l × Vertex F l :=
  if side F l (start F l a) then (finish F l a, start F l a) else (start F l a, finish F l a)

theorem side_finish (a : Edge F l) : side F l (finish F l a) = !(side F l (start F l a)) := by
  rcases a with u | ⟨e,r⟩
  · rfl
  · simp [start, finish, Nat.bodd_succ]

theorem ends_sides (a : Edge F l) :
    side F l (ends F l a).1 = false ∧ side F l (ends F l a).2 = true := by
  cases h : side F l (start F l a) <;> simp [ends, side_finish, h]

/- To prove simplicity after possibly flipping an edge, use its *height* to
recover the order before the flip. All the path edges strictly increase in
height and the new apices are strictly above both kinds of old branches. -/

private def height : Vertex F l → ℕ
  | .inl (.inl _) => l+2
  | .inl (.inr v) => if F.side (.inl v) then l+1 else 0
  | .inr (.inl u) => if F.side (.inr u) then l+1 else 0
  | .inr (.inr (_,i)) => i.val+1

@[simp] private theorem height_oldV (v : F.Root ⊕ F.Inn) :
    height F l (oldV F l v) = (if F.side v then l+1 else 0) := by cases v <;> rfl

@[simp] private theorem height_pathPos (e : F.E) (r : Fin (l+2)) :
    height F l (pathPos F l e r) = r.val := by
  rcases position_cases l r with rfl | rfl | ⟨i,rfl⟩
  · simp [F.left_side]
  · simp [F.right_side]
  · simp [midV, height]

private theorem increasing (a : Edge F l) : height F l (start F l a) < height F l (finish F l a) := by
  rcases a with u | ⟨e,r⟩
  · change (if F.side (.inr u) then l+1 else 0) < l+2
    split <;> omega
  · simp [start, finish]

/-- A path segment has an interior at one of its ends, unless it is the entire
length-one path. This also deals with `l = 0` without assuming a midpoint. -/
private theorem segment_cases (r : Fin (l+1)) :
    (∃ i : Fin l, r.castSucc = i.castSucc.succ) ∨
    (∃ i : Fin l, r.succ = i.castSucc.succ) ∨
    (r.castSucc = 0 ∧ r.succ = Fin.last (l+1)) := by
  cases r using Fin.lastCases with
  | cast i => exact Or.inr (Or.inl ⟨i, rfl⟩)
  | last => cases l with
    | zero => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | succ n => exact Or.inl ⟨Fin.last n, rfl⟩

private theorem oldV_injective : Function.Injective (oldV F l) := by
  rintro (x|x) (y|y) h <;> simp_all [oldV]

private theorem segment_ext {e d : F.E} (r : Fin (l+1))
    (h₀ : pathPos F l e r.castSucc = pathPos F l d r.castSucc)
    (h₁ : pathPos F l e r.succ = pathPos F l d r.succ) : e = d := by
  rcases segment_cases l r with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨h0,h1⟩
  · simpa [hi, midV] using h₀
  · simpa [hi, midV] using h₁
  · exact F.simple (Prod.ext (oldV_injective F l (by simpa [h0] using h₀))
      (oldV_injective F l (by simpa [h1] using h₁)))

private theorem start_finish_injective :
    Function.Injective fun a : Edge F l => (start F l a, finish F l a) := by
  rintro (u | ⟨e,r⟩) (v | ⟨d,s⟩) h
  · simpa [start, oldV] using congrArg Prod.fst h
  · have hh := congrArg (fun p : Vertex F l × Vertex F l => height F l p.2) h
    change l+2 = height F l (pathPos F l d s.succ) at hh
    rw [height_pathPos] at hh
    exact False.elim (s.succ.isLt.ne hh.symm)
  · have hh := congrArg (fun p : Vertex F l × Vertex F l => height F l p.2) h
    change height F l (pathPos F l e r.succ) = l+2 at hh
    rw [height_pathPos] at hh
    exact False.elim (r.succ.isLt.ne hh)
  · have h₀ : pathPos F l e r.castSucc = pathPos F l d s.castSucc := congrArg Prod.fst h
    have h₁ : pathPos F l e r.succ = pathPos F l d s.succ := congrArg Prod.snd h
    have hrs : r = s := Fin.ext (by simpa using congrArg (height F l) h₀)
    subst s
    rw [segment_ext F l r h₀ h₁]

private def heightOrder (p : Vertex F l × Vertex F l) :=
  if height F l p.1 < height F l p.2 then p else p.swap

private theorem heightOrder_ends (a : Edge F l) :
    heightOrder F l (ends F l a) = (start F l a, finish F l a) := by
  have h := increasing F l a
  cases hs : side F l (start F l a) <;> simp [heightOrder, ends, hs, h, h.not_gt]

theorem ends_injective : Function.Injective (ends F l) := by
  intro a b hab
  apply start_finish_injective F l
  simpa only [heightOrder_ends] using congrArg (heightOrder F l) hab

private theorem private_start_finish (a : Edge F l) :
    (∃ u, start F l a = .inr u) ∨ (∃ u, finish F l a = .inr u) := by
  rcases a with u | ⟨e,r⟩
  · exact Or.inl ⟨_, rfl⟩
  · rcases segment_cases l r with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨h0,h1⟩
    · exact Or.inl ⟨.inr (e,i), by simp [start, hi, midV]⟩
    · exact Or.inr ⟨.inr (e,i), by simp [finish, hi, midV]⟩
    · rcases F.private_end e with ⟨v,hv⟩ | ⟨v,hv⟩
      · exact Or.inl ⟨.inl v, by simp [start, h0, hv, oldV]⟩
      · exact Or.inr ⟨.inl v, by simp [finish, h1, hv, oldV]⟩

theorem private_ends (a : Edge F l) :
    (∃ u, (ends F l a).1 = .inr u) ∨ (∃ u, (ends F l a).2 = .inr u) := by
  have hp := private_start_finish F l a
  cases h : side F l (start F l a)
  · simpa only [ends, h, Bool.false_eq_true, if_false] using hp
  · simpa only [ends, h, if_true] using hp.symm

end Rooted.Expansion

namespace Rooted

open Expansion

/-- Subdivide every old edge with `l` new private vertices, and join each old
private vertex to its old side's apex. Both apices are retained as roots. -/
def expand (F : Rooted) (l : ℕ) : Rooted where
  Root := Expansion.Root F
  Inn := Expansion.Inn F l
  E := Edge F l
  fr := inferInstance
  fi := inferInstance
  fe := inferInstance
  side := Expansion.side F l
  left a := (ends F l a).1
  right a := (ends F l a).2
  left_side a := (ends_sides F l a).1
  right_side a := (ends_sides F l a).2
  simple := ends_injective F l
  private_end := private_ends F l

@[simp] theorem card_expand_inn (F : Rooted) (l : ℕ) :
    Fintype.card (F.expand l).Inn = Fintype.card F.Inn + l * Fintype.card F.E := by
  change Fintype.card (F.Inn ⊕ F.E × Fin l) = _
  simp [Nat.mul_comm]

@[simp] theorem card_expand_edge (F : Rooted) (l : ℕ) :
    Fintype.card (F.expand l).E = Fintype.card F.Inn + (l+1) * Fintype.card F.E := by
  change Fintype.card (F.Inn ⊕ F.E × Fin (l+1)) = _
  simp [Nat.mul_comm]

end Rooted

end E571
