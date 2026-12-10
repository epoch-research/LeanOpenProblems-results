import Submission.PatternStepTemplate

/-! Coordinates and coloring of a copy of the replacement inside a lift. -/

namespace Apex571.PatternStep
open Power571 SimpleGraph Function

section PowerLabels

/-- In a power, share both apices and all old roots; keep the copy index on
both old privates and path interiors. -/
def powerSplit (r a b m t : ℕ) : Label (PowerV r a t) (Fin t × Fin b) m ≃
    Root r ⊕ (Fin t × Priv a b m) where
  toFun
    | .inl d => .inl (.inr d)
    | .inr (.inl (.inl x)) => .inl (.inl x)
    | .inr (.inl (.inr (j,v))) => .inr (j,.inl v)
    | .inr (.inr ((j,e),p)) => .inr (j,.inr (e,p))
  invFun
    | .inl (.inl x) => .inr (.inl (.inl x))
    | .inl (.inr d) => .inl d
    | .inr (j,.inl v) => .inr (.inl (.inr (j,v)))
    | .inr (j,.inr (e,p)) => .inr (.inr ((j,e),p))
  left_inv := by rintro (d | (x | ⟨j,v⟩) | ⟨⟨j,e⟩,p⟩) <;> rfl
  right_inv := by rintro ((x | d) | ⟨j,v | ⟨e,p⟩⟩) <;> rfl

noncomputable def powerIndex (r a b m t : ℕ) : Label (PowerV r a t) (Fin t × Fin b) m ≃
    PowerV (r+2) (a+m*b) t := (powerSplit r a b m t).trans
      ((rootIndex r).sumCongr ((Equiv.refl (Fin t)).prodCongr (privIndex a b m)))

variable {r a b m t : ℕ}

def liftLabel (j : Fin t) : Label (BaseV r a) (Fin b) m → Label (PowerV r a t) (Fin t × Fin b) m
  | .inl d => .inl d
  | .inr (.inl v) => .inr (.inl (liftV j v))
  | .inr (.inr (e,p)) => .inr (.inr ((j,e),p))

@[simp] theorem decode_liftV (j : Fin t) (z : Label (BaseV r a) (Fin b) m) :
    (powerIndex r a b m t).symm (liftV j (baseIndex r a b m z)) = liftLabel j z := by
  apply (powerIndex r a b m t).symm_apply_eq.mpr
  rcases z with d | (x | v) | ⟨e,p⟩ <;> rfl

theorem liftLabel_point (B : Bi (BaseV r a) (Fin b)) (D : Bi (PowerV r a t) (Fin t × Fin b))
    (j : Fin t) (e : Fin b) (hl : D.left (j,e) = liftV j (B.left e))
    (hr : D.right (j,e) = liftV j (B.right e)) (k : Fin (m+2)) :
    liftLabel j (point B m e k) = point D m (j,e) k := by
  rcases position_cases k with rfl | rfl | ⟨i, rfl⟩
  · rw [point_zero, point_zero, hl]; rfl
  · rw [point_last, point_last, hr]; rfl
  · rw [point_inner, point_inner]; rfl

theorem labelColor_liftLabel {col : BaseV r a → Bool} {col' : PowerV r a t → Bool}
    (j : Fin t) (h : ∀ x, col' (liftV j x) = col x) (z : Label (BaseV r a) (Fin b) m) :
    labelColor col' m (liftLabel j z) = labelColor col m z := by
  rcases z with d | v | ⟨e,p⟩
  · rfl
  · simp only [liftLabel, labelColor, height, h]
  · rfl

theorem power_representative {r a t : ℕ} (j₀ : Fin t) (z : PowerV r a t) :
    ∃ j x, liftV j x = z := by
  rcases z with x | ⟨j,v⟩
  · exact ⟨j₀,.inl x,rfl⟩
  · exact ⟨j,.inr v,rfl⟩
end PowerLabels

section Realization
variable {V E W : Type} {B : Bi V E} {m : ℕ} {G : SimpleGraph W}

/-- Evaluate the three tags by the lift's apices, branches and edge interiors. -/
def realize (L : Lift B m G) : Label V E m → W :=
  Sum.elim L.apex (Sum.elim L.branch (fun ei : E × Fin m => L.path ei.1 ei.2.succ.castSucc))

theorem realize_inj (L : Lift B m G) : Injective (realize L) := L.inj

@[simp] theorem realize_point (L : Lift B m G) (e : E) (k : Fin (m+2)) :
    realize L (point B m e k) = L.path e k := by
  rcases position_cases k with rfl | rfl | ⟨i, rfl⟩
  · rw [point_zero]; exact (L.head e).symm
  · rw [point_last]; exact (L.last e).symm
  · rw [point_inner]; rfl

private theorem walk_colors {n : ℕ} {p : Chain W n} {c : W → Bool}
    (hc : Proper G c) (hw : IsWalk G p) (i : Fin (n+1)) :
    c (p i) = (c (p 0) ^^ i.val.bodd) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Bool.eq_not_of_ne (hc (hw i)).symm, ih, Fin.val_castSucc, Fin.val_succ, Nat.bodd_succ, Bool.xor_not]

/-- A single path ties the two old shores together. Within a shore the full
apex star ties *every* old vertex to the same color, even an old isolate.
This uses the lift's edges, not connectivity of the replacement template. -/
theorem realize_aligned (L : Lift B m G) {c : W → Bool} (hc : Proper G c) (e₀ : E) :
    Aligned (labelColor B.color m) c (realize L) := by
  let sw := c (L.branch (B.left e₀))
  have same (v w : V) (h : B.color v = B.color w) : c (L.branch v) = c (L.branch w) := by
    rw [Bool.eq_not_of_ne (hc (L.apexAdj v)).symm, Bool.eq_not_of_ne (hc (L.apexAdj w)).symm, h]
  have far : c (L.branch (B.right e₀)) = (sw ^^ (m+1).bodd) := by
    simpa only [L.head, L.last, Fin.val_last, sw] using walk_colors hc (L.walk e₀) (Fin.last (m+1))
  have branch (v : V) : c (L.branch v) = (sw ^^ (branchHeight m (B.color v)).bodd) := by
    cases h : B.color v
    · simpa [branchHeight, sw] using same v (B.left e₀) (h.trans (B.cleft e₀).symm)
    · simpa [branchHeight] using (same v (B.right e₀) (h.trans (B.cright e₀).symm)).trans far
  have allColors (z : Label V E m) : c (realize L z) = (sw ^^ labelColor B.color m z) := by
    rcases z with d | v | ⟨e,k⟩
    · have rep (d : Bool) : ∃ v, B.color v = d := by
        cases d
        · exact ⟨_, B.cleft e₀⟩
        · exact ⟨_, B.cright e₀⟩
      obtain ⟨v,rfl⟩ := rep d
      change c (L.apex (B.color v)) = (sw ^^ (branchHeight m (B.color v) + 1).bodd)
      rw [Bool.eq_not_of_ne (hc (L.apexAdj v)), branch, Nat.bodd_succ, Bool.xor_not]
    · exact branch v
    · have h := walk_colors hc (L.walk e) k.succ.castSucc
      rw [L.head, branch, B.cleft] at h
      simpa [branchHeight, labelColor, height, realize] using h
  cases h : sw
  · exact .inl (fun z => by simpa only [h, Bool.false_xor] using allColors z)
  · exact .inr (fun z => by simpa only [h, Bool.true_xor] using allColors z)

end Realization

section PowerCopy
variable {r a b m t : ℕ} {W : Type} {G : SimpleGraph W}
    {D : Bi (PowerV r a t) (Fin t × Fin b)} (L : Lift D m G)

/-- An interior's full key in the lift is `((copy, old edge), position)`. -/
noncomputable def copyMap : PowerV (r+2) (a+m*b) t ↪ W :=
  (powerIndex r a b m t).symm.toEmbedding.trans ⟨realize L, realize_inj L⟩

@[simp] theorem copyMap_liftV (j : Fin t) (z : Label (BaseV r a) (Fin b) m) :
    copyMap L (liftV j (baseIndex r a b m z)) = realize L (liftLabel j z) :=
  congrArg (realize L) (decode_liftV j z)

/-- Path segments map to actual walk steps. Star edges use the lift only on
old private vertices, even though the lift supplies additional incidences. -/
theorem copyMap_adj (B : Bi (BaseV r a) (Fin b)) (j : Fin t)
    (hl : ∀ e, D.left (j,e) = liftV j (B.left e)) (hr : ∀ e, D.right (j,e) = liftV j (B.right e))
    (hcol : ∀ v, D.color (liftV j v) = B.color v) (d : Edge a b m) :
    G.Adj (copyMap L (liftV j (baseIndex r a b m (source B m d))))
      (copyMap L (liftV j (baseIndex r a b m (target B m d)))) := by
  rw [copyMap_liftV, copyMap_liftV]
  rcases d with ⟨e,k⟩ | x
  · dsimp only [source, target]
    rw [liftLabel_point B D j e (hl e) (hr e), liftLabel_point B D j e (hl e) (hr e),
      realize_point, realize_point]
    exact L.walk (j,e) k
  · change G.Adj (L.apex (B.color (.inr x))) (L.branch (liftV j (.inr x)))
    rw [← hcol]; exact L.apexAdj _

theorem copyMap_aligned {c : W → Bool} (hc : Proper G c) (e₀ : Fin t × Fin b)
    (col : PowerV (r+2) (a+m*b) t → Bool)
    (hcol : ∀ z, col z = labelColor D.color m ((powerIndex r a b m t).symm z)) :
    Aligned col c (copyMap L) := by
  rcases realize_aligned L hc e₀ with h | h
  · exact .inl (fun z => (h _).trans (hcol z).symm)
  · exact .inr (fun z => (h _).trans (congrArg not (hcol z).symm))

end PowerCopy
end Apex571.PatternStep
