import Submission.Power

/-! The rooted shape for the two-anchor operation. Only nonroots get spokes,
and a pole is retained exactly when there is a spoke using it. -/
namespace E571.Shape
namespace Step

abbrev Pole (T : Shape) := {s : Bool // ∃ u : T.U, T.col (.inr u) = s}
abbrev R (T : Shape) := T.R ⊕ Pole T
abbrev U (T : Shape) (k : ℕ) := T.U ⊕ T.E × Fin k
abbrev E (T : Shape) (k : ℕ) := T.U ⊕ T.E × Fin (k+1)
abbrev V (T : Shape) (k : ℕ) := R T ⊕ U T k

variable (T : Shape) (k : ℕ)

def side (u : T.U) : Pole T := ⟨T.col (.inr u), u, rfl⟩

def old : T.R ⊕ T.U → V T k
  | .inl r => .inl (.inl r)
  | .inr u => .inr (.inl u)

def pole (s : Pole T) : V T k := .inl (.inr s)
def mid (e : T.E) (i : Fin k) : V T k := .inr (.inr (e,i))

theorem old_injective : Function.Injective (old T k) := by
  rintro (r|u) (r'|u') h <;> simp_all [old]

/-- Vertex at a position on the path replacing `e`, including its endpoints. -/
def along (e : T.E) (i : Fin (k+2)) : V T k :=
  if h : i.val = 0 then old T k (T.src e)
  else if h' : i.val ≤ k then mid T k e ⟨i.val-1, by omega⟩
  else old T k (T.dst e)

@[simp] theorem along_zero (e : T.E) : along T k e 0 = old T k (T.src e) := by simp [along]
@[simp] theorem along_last (e : T.E) : along T k e (Fin.last (k+1)) = old T k (T.dst e) := by
  simp [along]
@[simp] theorem along_mid (e : T.E) (j : Fin k) :
    along T k e j.castSucc.succ = mid T k e j := by
  simp [along, Nat.succ_le_iff.mpr j.isLt]

/-- On a replacement path this coordinate recovers its position, independently
of the edge. Poles are tagged separately and carry their *old* side. -/
def endPos (s : Bool) := if s then k+1 else 0

def coord : V T k → Bool ⊕ ℕ
  | .inl (.inl r) => .inr (endPos k (T.col (.inl r)))
  | .inl (.inr s) => .inl s.val
  | .inr (.inl u) => .inr (endPos k (T.col (.inr u)))
  | .inr (.inr (_,i)) => .inr (i.val+1)

@[simp] theorem coord_old (v : T.R ⊕ T.U) :
    coord T k (old T k v) = .inr (endPos k (T.col v)) := by cases v <;> rfl
@[simp] theorem coord_pole (s : Pole T) : coord T k (pole T k s) = .inl s.val := rfl
@[simp] theorem coord_mid (e : T.E) (i : Fin k) : coord T k (mid T k e i) = .inr (i.val+1) := rfl

@[simp] theorem coord_along (e : T.E) (i : Fin (k+2)) :
    coord T k (along T k e i) = .inr i.val := by
  unfold along
  split
  · simp [*, endPos]
  split
  · simp only [coord_mid, Sum.inr.injEq]; omega
  · have : i.val = k+1 := by omega
    simp [this, endPos]

def col (v : V T k) : Bool :=
  match coord T k v with
  | .inl s => !(endPos k s).bodd
  | .inr n => n.bodd

@[simp] theorem col_along (e : T.E) (i : Fin (k+2)) : col T k (along T k e i) = i.val.bodd := by
  simp [col]

def left : E T k → V T k
  | .inl u => pole T k (side T u)
  | .inr (e,i) => along T k e i.castSucc

def right : E T k → V T k
  | .inl u => old T k (.inr u)
  | .inr (e,i) => along T k e i.succ

theorem col_right (a : E T k) : col T k (right T k a) = !(col T k (left T k a)) := by
  rcases a with u | ⟨e,i⟩
  · simp [col, left, right, side]
  · simp [left, right, Nat.bodd_succ]

def src (a : E T k) := if col T k (left T k a) then right T k a else left T k a
def dst (a : E T k) := if col T k (left T k a) then left T k a else right T k a

theorem src_col (a : E T k) : col T k (src T k a) = false := by
  cases h : col T k (left T k a) <;> simp [src, col_right, h]
theorem dst_col (a : E T k) : col T k (dst T k a) = true := by
  cases h : col T k (left T k a) <;> simp [dst, col_right, h]

/-- Forget the choice of orientation when testing a symmetric relation. -/
theorem oriented_iff {P : V T k → V T k → Prop} (hs : ∀ x y, P x y → P y x) (a : E T k) :
    P (src T k a) (dst T k a) ↔ P (left T k a) (right T k a) := by
  cases h : col T k (left T k a) <;> simp [src, dst, h]
  exact ⟨hs _ _, hs _ _⟩

/-- Unless there are no intermediate vertices, every segment has an end
which is a midpoint tagged with its edge, uniformly in that edge. -/
theorem segment_mid (hk : 0 < k) (i : Fin (k+1)) :
    (∃ j : Fin k, ∀ e, along T k e i.castSucc = mid T k e j) ∨
    (∃ j : Fin k, ∀ e, along T k e i.succ = mid T k e j) := by
  by_cases h : i.val = 0
  · right
    exact ⟨⟨0,hk⟩, fun e => by simp [along, h, show 1 ≤ k by omega]⟩
  · left
    exact ⟨⟨i.val-1, by omega⟩, fun e => by simp [along, h, Nat.le_of_lt_succ i.isLt]⟩

private theorem segment_inj {e d : T.E} {i j : Fin (k+1)}
    (hl : along T k e i.castSucc = along T k d j.castSucc)
    (hr : along T k e i.succ = along T k d j.succ) : (e,i) = (d,j) := by
  have hij : i = j := Fin.ext (by simpa using congrArg (coord T k) hl)
  subst j
  suffices e = d by simp [this]
  cases k with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by simp)
    apply T.simple
    exact Prod.ext (old_injective T 0 (by simpa [along] using hl))
      (old_injective T 0 (by simpa [along] using hr))
  | succ k =>
    rcases segment_mid T _ (Nat.succ_pos _) i with ⟨j,h⟩ | ⟨j,h⟩
    · simpa [h, mid] using hl
    · simpa [h, mid] using hr

private theorem pole_ne_along (s : Pole T) (e : T.E) (i : Fin (k+2)) :
    pole T k s ≠ along T k e i := by
  intro h; simpa using congrArg (coord T k) h

private theorem raw_simple {a b : E T k}
    (h : (left T k a = left T k b ∧ right T k a = right T k b) ∨
         (left T k a = right T k b ∧ right T k a = left T k b)) : a = b := by
  rcases a with u | ⟨e,i⟩ <;> rcases b with v | ⟨d,j⟩
  · rcases h with ⟨_,hr⟩ | ⟨hl,_⟩
    · simpa [right, old] using hr
    · cases hl
  · rcases h with ⟨hl,_⟩ | ⟨hl,_⟩ <;> exact (pole_ne_along T k _ _ _ hl).elim
  · rcases h with ⟨hl,_⟩ | ⟨_,hr⟩
    · exact (pole_ne_along T k _ _ _ hl.symm).elim
    · exact (pole_ne_along T k _ _ _ hr.symm).elim
  · rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact congrArg Sum.inr (segment_inj T k hl hr)
    · have h₁ : i.val = j.val + 1 := by simpa [left, right] using congrArg (coord T k) hl
      have h₂ : i.val + 1 = j.val := by simpa [left, right] using congrArg (coord T k) hr
      omega

theorem simple : Function.Injective (fun a => (src T k a, dst T k a)) := by
  intro a b h
  apply raw_simple
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  cases ha : col T k (left T k a) <;> cases hb : col T k (left T k b) <;>
    simp only [src, dst, ha, hb, Bool.false_eq_true,
      if_false, if_true] at hl hr <;> tauto

private theorem raw_private (a : E T k) :
    (∃ u, left T k a = .inr u) ∨ (∃ u, right T k a = .inr u) := by
  rcases a with u | ⟨e,i⟩
  · exact Or.inr ⟨.inl u, rfl⟩
  cases k with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by simp)
    rcases T.privateEdge e with ⟨u,hu⟩ | ⟨u,hu⟩
    · exact Or.inl ⟨.inl u, by simp [left, along, hu, old]⟩
    · exact Or.inr ⟨.inl u, by simp [right, along, hu, old]⟩
  | succ k =>
    rcases segment_mid T _ (Nat.succ_pos _) i with ⟨j,h⟩ | ⟨j,h⟩
    · exact Or.inl ⟨.inr (e,j), h e⟩
    · exact Or.inr ⟨.inr (e,j), h e⟩

theorem privateEdge (a : E T k) :
    (∃ u, src T k a = .inr u) ∨ (∃ u, dst T k a = .inr u) := by
  apply (oriented_iff T k (P := fun x y => (∃ u, x = .inr u) ∨ (∃ u, y = .inr u))
    (fun _ _ h => h.symm) a).mpr
  exact raw_private T k a

end Step

/-- Replace every edge by a path with `k` intermediate nonroots, and join
every old nonroot to the common pole of its old color. -/
noncomputable def step (T : Shape) (k : ℕ) : Shape := by
  classical
  exact {
    R := Step.R T
    U := Step.U T k
    E := Step.E T k
    src := Step.src T k
    dst := Step.dst T k
    col := Step.col T k
    src_col := Step.src_col T k
    dst_col := Step.dst_col T k
    simple := Step.simple T k
    privateEdge := Step.privateEdge T k }

theorem step_card_U (T : Shape) (k : ℕ) :
    Fintype.card (T.step k).U = Fintype.card T.U + k * Fintype.card T.E := by
  change Fintype.card (T.U ⊕ T.E × Fin k) = _
  simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

theorem step_card_E (T : Shape) (k : ℕ) :
    Fintype.card (T.step k).E = Fintype.card T.U + (k+1) * Fintype.card T.E := by
  change Fintype.card (T.U ⊕ T.E × Fin (k+1)) = _
  simp [Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

end E571.Shape
