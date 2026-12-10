import Submission.RootedPattern

/-! The private template step. It is not the full forbidden pattern: its power
embeds in a full hub. Only the apex edges at *private* old vertices are tracked.
All subdivisions of private edges are tracked, with their full paths. -/

namespace Erdos571.RootTemplate
open Function
variable (T : RootTemplate)

/-- Rearrange one local hub's vertices into new roots and new private vertices. -/
def splitHub (k : ℕ) : HubV T.pat k ≃ (Bool ⊕ T.R) ⊕ (T.A ⊕ (T.B × Fin k)) where
  toFun
    | .inl s => .inl (.inl s)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr a)) => .inr (.inl a)
    | .inr (.inr p) => .inr (.inr p)
  invFun
    | .inl (.inl s) => .inl s
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (.inl a) => .inr (.inl (.inr a))
    | .inr (.inr p) => .inr (.inr p)
  left_inv x := by rcases x with s | ((r | a) | p) <;> rfl
  right_inv x := by rcases x with (s | r) | (a | p) <;> rfl

/-- Local indices retained from the full hub edge set. -/
def stepIndex (k : ℕ) : T.A ⊕ (T.B × Fin (k+1)) ↪ HubE T.pat k :=
  Embedding.inr.sumMap (Embedding.refl _)

/-- Augment the template: retain both apices as roots, but no edge from an apex
to a root. Orient the private edges by the very same colouring as the full hub. -/
def step (k : ℕ) : RootTemplate where
  R := Bool ⊕ T.R
  A := T.A ⊕ (T.B × Fin k)
  B := T.A ⊕ (T.B × Fin (k+1))
  l e := T.splitHub k ((hub T.pat k).l (T.stepIndex k e))
  r e := T.splitHub k ((hub T.pat k).r (T.stepIndex k e))
  side x := (hub T.pat k).side ((T.splitHub k).symm x)
  side_l e := by erw [Equiv.symm_apply_apply, Pat.side_l]
  side_r e := by erw [Equiv.symm_apply_apply, Pat.side_r]

@[simp] theorem card_step_R (k : ℕ) : Fintype.card (T.step k).R = 2 + Fintype.card T.R := by
  change Fintype.card (Bool ⊕ T.R) = _
  simp

@[simp] theorem card_step_A (k : ℕ) : Fintype.card (T.step k).A = Fintype.card T.A + k * Fintype.card T.B := by
  change Fintype.card (T.A ⊕ (T.B × Fin k)) = _
  simp [Nat.mul_comm]

@[simp] theorem card_step_B (k : ℕ) : Fintype.card (T.step k).B = (k+1) * Fintype.card T.B + Fintype.card T.A := by
  change Fintype.card (T.A ⊕ (T.B × Fin (k+1))) = _
  simp [Nat.mul_comm, Nat.add_comm]

/-- For a clean old power we may biject the new vertex sets. Once embedded in
another full pattern this becomes just a vertex injection; nothing requires
tracking the interiors of *untracked* fixed edges. -/
def stepPowerV (k t : ℕ) : ((T.step k).power t).V ≃ HubV (T.power t) k where
  toFun
    | .inl (.inl s) => .inl s
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (i,.inl a) => .inr (.inl (.inr (i,a)))
    | .inr (i,.inr (e,j)) => .inr (.inr ((i,e),j))
  invFun
    | .inl s => .inl (.inl s)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr (i,a))) => .inr (i,.inl a)
    | .inr (.inr ((i,e),j)) => .inr (i,.inr (e,j))
  left_inv x := by rcases x with (s | r) | ⟨i,(a | ⟨e,j⟩)⟩ <;> rfl
  right_inv x := by rcases x with s | ((r | ⟨i,a⟩) | ⟨⟨i,e⟩,j⟩) <;> rfl

/-- Tagging the edge and then the step preserves the whole `(group,edge,step)`
index. The other summand is precisely `(group,variable vertex)` (an apex edge). -/
def stepPowerE (k t : ℕ) : ((T.step k).power t).E ↪ HubE (T.power t) k :=
  (Equiv.prodSumDistrib (Fin t) T.A (T.B × Fin (k+1))).toEmbedding.trans
    (Embedding.inr.sumMap (Equiv.prodAssoc (Fin t) T.B (Fin (k+1))).symm.toEmbedding)

private theorem step_tag (k t : ℕ) (i : Fin t) (x : HubV T.pat k) :
    T.stepPowerV k t ((T.step k).tag i (T.splitHub k x)) = ((T.copyMap i).liftHub k).v x := by
  rcases x with s | ((r | a) | ⟨e,j⟩) <;> rfl

private theorem step_edge_copy (k t : ℕ) (i : Fin t) (x : (T.step k).B) :
    T.stepPowerE k t (i,x) = ((T.copyMap i).liftHub k).e (T.stepIndex k x) := by
  rcases x with a | ⟨e,j⟩ <;> rfl

/-- The key clean inclusion, preserving orientation as well as global vertex
and edge injectivity. It is in general not a spanning-edge isomorphism. -/
def stepPower (k t : ℕ) : ((T.step k).power t).LabelEmbedding (hub (T.power t) k) where
  v := (T.stepPowerV k t).toEmbedding
  e := T.stepPowerE k t
  left p := by
    obtain ⟨i,e⟩ := p
    exact (congrArg (hub (T.power t) k).l (T.step_edge_copy k t i e)).trans
      ((((T.copyMap i).liftHub k).left _).trans (T.step_tag k t i _).symm)
  right p := by
    obtain ⟨i,e⟩ := p
    exact (congrArg (hub (T.power t) k).r (T.step_edge_copy k t i e)).trans
      ((((T.copyMap i).liftHub k).right _).trans (T.step_tag k t i _).symm)
  color x := by rcases x with (s | r) | ⟨i,(a | ⟨e,j⟩)⟩ <;> rfl

/-- Close the invariant inside an arbitrary full family. -/
def stepEmbedding {t : ℕ} {F : Pat} (m : (T.power t).LabelEmbedding F) (k : ℕ) :
    ((T.step k).power t).LabelEmbedding (hub F k) :=
  (T.stepPower k t).trans (m.liftHub k)

end Erdos571.RootTemplate
