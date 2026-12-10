import Submission.Framework
import Submission.Power

/-! The two-apex replacement, before and after indexing its labels by `Fin`.
The unindexed vertices have exactly the tags used in `Lift.inj`. -/

namespace Apex571.PatternStep
open Power571 SimpleGraph Function
open scoped Sym2

abbrev Label (V E : Type) (m : ℕ) := Bool ⊕ (V ⊕ (E × Fin m))

section Path
variable {V E : Type} (B : Bi V E) (m : ℕ)

/-- One old edge becomes the chain (old false end, private interiors, old true end). -/
def point (e : E) : Chain (Label V E m) (m+1) :=
  Fin.cons (.inr (.inl (B.left e)))
    (Fin.snoc (fun i : Fin m => Sum.inr (Sum.inr (e,i))) (.inr (.inl (B.right e))))

@[simp] theorem point_zero (e : E) : point B m e 0 = .inr (.inl (B.left e)) := Fin.cons_zero ..

@[simp] theorem point_last (e : E) : point B m e (Fin.last (m+1)) = .inr (.inl (B.right e)) := by
  rw [← Fin.succ_last, point, Fin.cons_succ, Fin.snoc_last]

@[simp] theorem point_inner (e : E) (i : Fin m) :
    point B m e i.succ.castSucc = .inr (.inr (e,i)) := by
  rw [Fin.castSucc_succ, point, Fin.cons_succ, Fin.snoc_castSucc]

theorem position_cases {m : ℕ} (k : Fin (m+2)) :
    k = 0 ∨ k = Fin.last (m+1) ∨ ∃ d : Fin m, k = d.succ.castSucc := by
  induction k using Fin.cases with
  | zero => exact .inl rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast d => exact .inr (.inr ⟨d, rfl⟩)

/-- Every segment touches an interior, except for the entire unsubdivided edge. -/
private theorem segment_cases {m : ℕ} (k : Fin (m+1)) :
    (∃ d : Fin m, k.castSucc = d.succ.castSucc) ∨
    (∃ d : Fin m, k.succ = d.succ.castSucc) ∨ (k.castSucc = 0 ∧ k.succ = Fin.last (m+1)) := by
  cases m with
  | zero =>
    have hk : k = 0 := Fin.ext (by have := k.isLt; change k.val = 0; omega)
    subst k; exact .inr (.inr ⟨rfl, rfl⟩)
  | succ m =>
    cases k using Fin.cases with
    | zero => exact .inr (.inl ⟨0, rfl⟩)
    | succ d => exact .inl ⟨d, rfl⟩

/-- Both old shores are at a fixed path position; this still distinguishes them
when `m+1` is even, although the *new* colors then agree. -/
def branchHeight (m : ℕ) (d : Bool) : ℕ := if d then m+1 else 0

def height (col : V → Bool) (m : ℕ) : Label V E m → ℕ
  | .inl d => branchHeight m d + 1
  | .inr (.inl v) => branchHeight m (col v)
  | .inr (.inr (_,i)) => i.val + 1

def labelColor (col : V → Bool) (m : ℕ) (z : Label V E m) : Bool := (height col m z).bodd

@[simp] theorem height_point (e : E) (k : Fin (m+2)) :
    height B.color m (point B m e k) = k.val := by
  rcases position_cases k with rfl | rfl | ⟨d, rfl⟩
  · simp [height, branchHeight, B.cleft]
  · simp [height, branchHeight, B.cright]
  · rw [point_inner]; rfl

private theorem point_ne_apex (e : E) (k : Fin (m+2)) (d : Bool) : point B m e k ≠ .inl d := by
  rcases position_cases k with rfl | rfl | ⟨p, rfl⟩ <;>
    simp only [point_zero, point_last, point_inner, ne_eq, reduceCtorEq, not_false_eq_true]

private theorem edge_of_segment {e f : E} (k : Fin (m+1))
    (hl : point B m e k.castSucc = point B m f k.castSucc)
    (hr : point B m e k.succ = point B m f k.succ) : e = f := by
  rcases segment_cases k with ⟨d,h⟩ | ⟨d,h⟩ | ⟨h,h'⟩
  · rw [h, point_inner, point_inner] at hl
    exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj hl))
  · rw [h, point_inner, point_inner] at hr
    exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj hr))
  · rw [h, point_zero, point_zero] at hl
    rw [h', point_last, point_last] at hr
    exact B.inj (Prod.ext (Sum.inl.inj (Sum.inr.inj hl)) (Sum.inl.inj (Sum.inr.inj hr)))

/-- Height recovers the direction and position from an unordered segment. Then
an interior tag (or, at length one, the original ordered pair) recovers the edge. -/
private theorem segments_inj : Injective (fun ek : E × Fin (m+1) =>
    s(point B m ek.1 ek.2.castSucc, point B m ek.1 ek.2.succ)) := by
  rintro ⟨e,k⟩ ⟨f,j⟩ h
  rcases Sym2.eq_iff.mp h with hp | hp
  · have hk : k = j := Fin.ext (by simpa using congrArg (height B.color m) hp.1)
    subst j
    exact Prod.ext (edge_of_segment B m k hp.1 hp.2) rfl
  · have h₁ := congrArg (height B.color m) hp.1
    have h₂ := congrArg (height B.color m) hp.2
    simp only [height_point, Fin.val_castSucc, Fin.val_succ] at h₁ h₂
    omega
end Path

abbrev Root (r : ℕ) := Fin r ⊕ Bool
abbrev Priv (a b m : ℕ) := Fin a ⊕ (Fin b × Fin m)
abbrev Edge (a b m : ℕ) := (Fin b × Fin (m+1)) ⊕ Fin a

noncomputable def rootIndex (r : ℕ) : Root r ≃ Fin (r+2) :=
  Fintype.equivFinOfCardEq (by simp [Root])
noncomputable def privIndex (a b m : ℕ) : Priv a b m ≃ Fin (a+m*b) :=
  Fintype.equivFinOfCardEq (by simp [Priv, Nat.mul_comm])
noncomputable def edgeIndex (a b m : ℕ) : Edge a b m ≃ Fin ((m+1)*b+a) :=
  Fintype.equivFinOfCardEq (by simp [Edge, Nat.mul_comm])

/-- Sort the abstract vertices into shared roots and copy-specific private labels. -/
def baseSplit (r a b m : ℕ) : Label (BaseV r a) (Fin b) m ≃ Root r ⊕ Priv a b m where
  toFun
    | .inl d => .inl (.inr d)
    | .inr (.inl (.inl x)) => .inl (.inl x)
    | .inr (.inl (.inr v)) => .inr (.inl v)
    | .inr (.inr p) => .inr (.inr p)
  invFun
    | .inl (.inl x) => .inr (.inl (.inl x))
    | .inl (.inr d) => .inl d
    | .inr (.inl v) => .inr (.inl (.inr v))
    | .inr (.inr p) => .inr (.inr p)
  left_inv := by rintro (d | (x | v) | p) <;> rfl
  right_inv := by rintro ((x | d) | (v | p)) <;> rfl

noncomputable def baseIndex (r a b m : ℕ) :
    Label (BaseV r a) (Fin b) m ≃ BaseV (r+2) (a+m*b) :=
  (baseSplit r a b m).trans ((rootIndex r).sumCongr (privIndex a b m))

section Template
variable {r a b : ℕ} (B : Bi (BaseV r a) (Fin b)) (m : ℕ)

/-- Only the *old private* labels have an apex edge. -/
def source : Edge a b m → Label (BaseV r a) (Fin b) m
  | .inl (e,i) => point B m e i.castSucc
  | .inr x => .inl (B.color (.inr x))

def target : Edge a b m → Label (BaseV r a) (Fin b) m
  | .inl (e,i) => point B m e i.succ
  | .inr x => .inr (.inl (.inr x))

theorem different_colors (d : Edge a b m) :
    labelColor B.color m (source B m d) ≠ labelColor B.color m (target B m d) := by
  rcases d with ⟨e,i⟩ | x
  · simp only [source, target, labelColor, height_point, Fin.val_castSucc, Fin.val_succ,
      Nat.bodd_succ]
    exact (Bool.not_ne_self _).symm
  · simp only [source, target, labelColor, height, Nat.bodd_succ]
    exact Bool.not_ne_self _

private theorem template_inj : Injective (fun d => s(source B m d, target B m d)) := by
  rintro (⟨e,i⟩ | x) (⟨f,j⟩ | y) h
  · exact congrArg Sum.inl (segments_inj B m h)
  · rcases Sym2.eq_iff.mp h with hp | hp
    · exact (point_ne_apex B m _ _ _ hp.1).elim
    · exact (point_ne_apex B m _ _ _ hp.2).elim
  · rcases Sym2.eq_iff.mp h.symm with hp | hp
    · exact (point_ne_apex B m _ _ _ hp.1).elim
    · exact (point_ne_apex B m _ _ _ hp.2).elim
  · rcases Sym2.eq_iff.mp h with hp | hp
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj hp.2)))
    · exact (Sum.inl_ne_inr hp.1).elim

variable (hnr : ∀ i, (B.left i).isRight ∨ (B.right i).isRight)

include hnr in
private theorem template_nonroot (d : Edge a b m) :
    (baseIndex r a b m (source B m d)).isRight ∨ (baseIndex r a b m (target B m d)).isRight := by
  rcases d with ⟨e,k⟩ | x
  · change (baseIndex r a b m (point B m e k.castSucc)).isRight ∨
        (baseIndex r a b m (point B m e k.succ)).isRight
    rcases segment_cases k with ⟨p,h⟩ | ⟨p,h⟩ | ⟨hl,hr⟩
    · rw [h, point_inner]; exact .inl rfl
    · rw [h, point_inner]; exact .inr rfl
    · rw [hl, hr, point_zero, point_last]
      have hb (v : BaseV r a) : (baseIndex r a b m (.inr (.inl v))).isRight = v.isRight := by
        cases v <;> rfl
      simpa only [hb] using hnr e
  · exact .inr rfl

/-- Reindex the template at the exact new root, private-vertex, and edge counts. -/
noncomputable def pattern : Pattern (r+2) (a+m*b) ((m+1)*b+a) where
  u i := baseIndex r a b m (source B m ((edgeIndex a b m).symm i))
  v i := baseIndex r a b m (target B m ((edgeIndex a b m).symm i))
  ne i h := different_colors B m _ (congrArg (labelColor B.color m) ((baseIndex r a b m).injective h))
  uniqueEdge := by
    exact ((Sym2.map.injective (baseIndex r a b m).injective).comp (template_inj B m)).comp
      (edgeIndex a b m).symm.injective
  nonroot i := template_nonroot B m hnr _

@[simp] theorem pattern_u (d : Edge a b m) :
    (pattern B m hnr).u (edgeIndex a b m d) = baseIndex r a b m (source B m d) := by simp [pattern]

@[simp] theorem pattern_v (d : Edge a b m) :
    (pattern B m hnr).v (edgeIndex a b m d) = baseIndex r a b m (target B m d) := by simp [pattern]

end Template
end Apex571.PatternStep
