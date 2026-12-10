import Submission.Core

/-! The rooted two-hub transformation. Each old edge has its own chain, and only
old unroots get spokes. The two new hubs are distinct, including when the chain
length is even or a hub becomes isolated. -/

namespace E571
open Function

namespace Growth

variable {H : Shape} {m : ℕ}

@[simp] theorem at_zero (e : H.E) :
    vertexAt (H := H) (m := m) e 0 = .inr (.inl (H.src e)) := rfl

@[simp] theorem at_last (e : H.E) :
    vertexAt (H := H) e (Fin.last (m+1)) = .inr (.inl (H.dst e)) := by
  rw [← Fin.succ_last, vertexAt, chain, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem at_inner (e : H.E) (j : Fin m) :
    vertexAt (H := H) e j.castSucc.succ = .inr (.inr (e,j)) := by
  rw [vertexAt, chain, Fin.cases_succ, Fin.lastCases_castSucc]

/-- The new side of an old vertex as a function of its old side. -/
def oldSide (m : ℕ) (b : Bool) := if b then (m+1).bodd else false

def side (H : Shape) (m : ℕ) : SV H m → Bool
  | .inl b => !(oldSide m b)
  | .inr (.inl v) => oldSide m (H.side v)
  | .inr (.inr (_,j)) => (j.val+1).bodd

@[simp] theorem side_at (e : H.E) (i : Fin (m+2)) :
    side H m (vertexAt e i) = i.val.bodd := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [side, oldSide]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [side, oldSide]
    · simp [side]

/-- A rank strictly increasing in the *unoriented* order hub-to-old and
source-to-destination along each chain. This recovers that order after orienting. -/
private def rank (H : Shape) (m : ℕ) : SV H m → ℕ
  | .inl _ => 0
  | .inr (.inl v) => (if H.side v then m+1 else 0) + 1
  | .inr (.inr (_,j)) => j.val+2

private theorem rank_at (e : H.E) (i : Fin (m+2)) :
    rank H m (vertexAt e i) = i.val+1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [rank]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [rank]
    · simp [rank]

/-- If a segment is traversed in the chain order, its first vertex identifies
its old source and its second vertex identifies its old destination. -/
private def project (H : Shape) (m : ℕ) (p : H.E → H.V) : SV H m → Option H.V
  | .inl _ => none
  | .inr (.inl v) => some v
  | .inr (.inr (e,_)) => some (p e)

private theorem project_left (e : H.E) (i : Fin (m+1)) :
    project H m H.src (vertexAt e i.castSucc) = some (H.src e) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [project]
  · simp [Fin.castSucc_succ, project]

private theorem project_right (e : H.E) (i : Fin (m+1)) :
    project H m H.dst (vertexAt e i.succ) = some (H.dst e) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [project]

/-- A spoke is indexed by an old unroot; a segment by an old edge and a step. -/
abbrev Edge (P : Rooted) (m : ℕ) := P.U ⊕ P.E × Fin (m+1)

def left (P : Rooted) (m : ℕ) : Edge P m → SV P.toShape m
  | .inl u => .inl (P.side u)
  | .inr (e,i) => vertexAt e i.castSucc

def right (P : Rooted) (m : ℕ) : Edge P m → SV P.toShape m
  | .inl u => .inr (.inl u.val)
  | .inr (e,i) => vertexAt e i.succ

private theorem opposite (P : Rooted) (m : ℕ) (e : Edge P m) :
    side P.toShape m (right P m e) = !(side P.toShape m (left P m e)) := by
  rcases e with u | ⟨f,i⟩
  · simp [left, right, side]
  · simpa only [left, right, side_at, Fin.val_succ, Fin.val_castSucc] using Nat.bodd_succ i.val

private theorem rank_lt (P : Rooted) (m : ℕ) (e : Edge P m) :
    rank P.toShape m (left P m e) < rank P.toShape m (right P m e) := by
  rcases e with u | ⟨f,i⟩
  · simp [left, right, rank]
  · simp [left, right, rank_at]

private theorem forward_inj (P : Rooted) (m : ℕ) :
    Injective (fun e => (left P m e, right P m e)) := by
  intro x y h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  rcases x with u | ⟨e,i⟩ <;> rcases y with v | ⟨f,j⟩
  · simpa [right, Subtype.ext_iff] using hr
  · have := congrArg (rank P.toShape m) hl; simp only [left, rank_at] at this; simp [rank] at this
  · have := congrArg (rank P.toShape m) hl; simp only [left, rank_at] at this; simp [rank] at this
  · have hs := congrArg (project P.toShape m P.src) hl
    have hd := congrArg (project P.toShape m P.dst) hr
    have hi := congrArg (rank P.toShape m) hl
    simp only [left, right, project_left, project_right, rank_at,
      Option.some.injEq, Fin.val_castSucc, Nat.add_left_inj] at hs hd hi
    rw [P.pair_inj (Prod.ext hs hd), Fin.ext hi]

/-- Orient from the new false part to the new true part. -/
def ends (P : Rooted) (m : ℕ) (e : Edge P m) : SV P.toShape m × SV P.toShape m :=
  if side P.toShape m (left P m e) then (right P m e, left P m e) else (left P m e, right P m e)

private theorem ends_inj (P : Rooted) (m : ℕ) : Injective (ends P m) := by
  intro e f h
  have he := rank_lt P m e
  have hf := rank_lt P m f
  apply forward_inj P m
  cases h₁ : side P.toShape m (left P m e) <;> cases h₂ : side P.toShape m (left P m f) <;>
    simp only [ends, h₁, h₂, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h ⊢
  · exact h
  · obtain ⟨hL,hR⟩ := h; rw [hL,hR] at he; omega
  · obtain ⟨hR,hL⟩ := h; rw [hL,hR] at he; omega
  · exact h.symm

@[simp] def IsRoot (P : Rooted) (m : ℕ) : SV P.toShape m → Prop
  | .inl _ => True
  | .inr (.inl v) => v ∈ P.roots
  | .inr (.inr _) => False

noncomputable def roots (P : Rooted) (m : ℕ) : Finset (SV P.toShape m) := by
  classical exact Finset.univ.filter (IsRoot P m)

@[simp] theorem mem_roots (P : Rooted) (m : ℕ) (x : SV P.toShape m) :
    x ∈ roots P m ↔ IsRoot P m x := by classical simp [roots]

private theorem independent (P : Rooted) (m : ℕ) (e : Edge P m) :
    left P m e ∉ roots P m ∨ right P m e ∉ roots P m := by
  rcases e with u | ⟨e,i⟩
  · right; simpa [right] using u.property
  · rcases P.root_indep e with hs | hd
    · left; change vertexAt (H := P.toShape) e i.castSucc ∉ roots P m
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.castSucc_succ, hs]
    · right; change vertexAt (H := P.toShape) e i.succ ∉ roots P m
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hd]

end Growth

namespace Rooted
open Growth

/-- Subdivide the template edges by `m` private interiors each. The two new
roots send spokes to all old unroots of their respective old sides. -/
noncomputable def grow (P : Rooted) (m : ℕ) : Rooted := by
  classical
  refine { V := SV P.toShape m, E := Edge P m, fv := inferInstance, fe := inferInstance,
           side := Growth.side P.toShape m, src := fun e => (ends P m e).1,
           dst := fun e => (ends P m e).2, src_side := ?_, dst_side := ?_,
           pair_inj := ends_inj P m, roots := Growth.roots P m, root_indep := ?_ }
  · intro e; cases h : Growth.side P.toShape m (left P m e) <;> simp [ends, h, opposite]
  · intro e; cases h : Growth.side P.toShape m (left P m e) <;> simp [ends, h, opposite]
  · intro e; have hi := independent P m e
    unfold ends; split <;> first | exact hi | exact hi.symm

@[simp] theorem mem_grow_roots (P : Rooted) (m : ℕ) (x : SV P.toShape m) :
    x ∈ (P.grow m).roots ↔ IsRoot P m x := Growth.mem_roots P m x

/-- The unroots are exactly the old unroots and the private chain interiors. -/
noncomputable def growUnrootEquiv (P : Rooted) (m : ℕ) : (P.grow m).U ≃ P.U ⊕ P.E × Fin m where
  toFun
    | ⟨.inl b, h⟩ => False.elim (h ((mem_grow_roots P m (.inl b)).mpr trivial))
    | ⟨.inr (.inl v), h⟩ => .inl ⟨v, fun hv => h ((mem_grow_roots ..).mpr hv)⟩
    | ⟨.inr (.inr z), _⟩ => .inr z
  invFun
    | .inl u => ⟨.inr (.inl u.val), fun h => u.property ((mem_grow_roots P m _).mp h)⟩
    | .inr z => ⟨.inr (.inr z), fun h => (mem_grow_roots P m _).mp h⟩
  left_inv := by
    rintro ⟨b | v | z,h⟩
    · exact (h ((mem_grow_roots P m (.inl b)).mpr trivial)).elim
    · rfl
    · rfl
  right_inv := by rintro (u|z) <;> rfl

@[simp] theorem a_grow (P : Rooted) (m : ℕ) : (P.grow m).a = P.a + m * P.b := by
  classical
  change Nat.card (P.grow m).U = _
  rw [Nat.card_congr (growUnrootEquiv P m)]
  simp [a, b, Nat.card_eq_fintype_card, Nat.mul_comm]

@[simp] theorem b_grow (P : Rooted) (m : ℕ) : (P.grow m).b = P.a + (m+1) * P.b := by
  classical
  change Fintype.card (Edge P m) = _
  simp [Edge, a, b, Nat.card_eq_fintype_card, Nat.mul_comm]

end Rooted
end E571
