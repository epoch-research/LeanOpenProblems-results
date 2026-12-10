import Submission.Erdos571.DualTile

/-! Each private attachment and each segment of each old edge has its own
edge slot in the dual of the power. The poles, like the old roots, do not
carry petal indices. -/
namespace E571Work.Tile
open E571Work.Dual Function
noncomputable section
namespace Split
variable {a c r t : ℕ} (P : Tile a c r) (s : ℕ)

def rawV : (Fin r ⊕ P.Used) ⊕ (Fin t × Priv a c s) → DV (Slots t a r) (Fin t × Fin (a+c)) s
  | .inl (.inl u) => .inl (.inl (.inl u))
  | .inl (.inr b) => .inl (.inr b.val)
  | .inr (i,.inl x) => .inl (.inl (.inr (i,x)))
  | .inr (i,.inr (e,j)) => .inr ((i,e),j)

def powerV : Slots t (A a c s) P.newRoots → DV (Slots t a r) (Fin t × Fin (a+c)) s :=
  rawV P s ∘ Sum.map (root P).symm (Prod.map id (priv s).symm)

lemma powerV_inj : Injective (powerV (t := t) P s) := by
  apply Injective.comp _ ((root P).symm.injective.sumMap (injective_id.prodMap (priv s).symm.injective))
  rintro ((u|b)|⟨i,x|⟨e,p⟩⟩) ((v|d)|⟨j,y|⟨f,q⟩⟩) h <;> simp [rawV,and_assoc] at h ⊢ <;> first | exact h | exact Subtype.ext h

lemma powerV_slot (j : Fin t) (x : New P s) :
    powerV P s (slot j x) = (P.petal j).dv s (evalV P s x) := by
  rcases x with k|k
  · obtain ⟨u|b,rfl⟩ := (root P).surjective k <;> simp [powerV,rawV,slot,evalV,FrameMap.dv,petal]
  · obtain ⟨u|⟨e,i⟩,rfl⟩ := (priv s).surjective k <;> simp [powerV,rawV,slot,evalV,FrameMap.dv,petal]

def rawE : Fin t × Edge a c s → DE (Slots t a r) (Fin t × Fin (a+c)) s
  | (i,.inl x) => .inl (.inr (i,x))
  | (i,.inr (e,j)) => .inr ((i,e),j)

def powerE := (rawE (a := a) (c := c) (r := r) (t := t) s) ∘ Prod.map id (edge s).symm

lemma powerE_inj : Injective (powerE (a := a) (c := c) (r := r) (t := t) s) := by
  apply Injective.comp _ (injective_id.prodMap (edge s).symm.injective)
  rintro ⟨i,x|⟨e,p⟩⟩ ⟨j,y|⟨f,q⟩⟩ h <;> simp [rawE,and_assoc] at h ⊢ <;> exact h

lemma powerE_petal (j : Fin t) (i : Fin (A a c s + (a+c))) :
    powerE s (j,i) = (P.petal j).de s (evalE s ((edge s).symm i)) := by
  obtain ⟨x|⟨e,p⟩,rfl⟩ := (edge s).surjective i <;> simp [powerE,rawE,FrameMap.de,evalE,petal,slot]

end Split
open Split
variable {a c r t : ℕ}

/-- Subframe of the exact reference dual, with both role and edge maps injective. -/
def dualPowerMap (P : Tile a c r) (s t : ℕ) :
    FrameMap ((P.dualTile s).powerFrame t) (dual (P.powerFrame t) s) where
  v := powerV P s
  e := powerE s
  side x := by
    rcases x with k|⟨j,k⟩
    · obtain ⟨u|b,rfl⟩ := (root P).surjective k <;>
        simp [powerV,rawV,dual,powerFrame,sideD,role,dualTile,Split.tag,evalV,roleFrame]
    · change sideD _ s (powerV P s (slot j (.inr k))) = Split.tag P s (.inr k)
      rw [powerV_slot]; exact (P.petal j).dv_side s _
  src := by
    rintro ⟨j,i⟩
    change powerV P s (slot j (L P s _)) = _
    rw [powerV_slot,eval_L,powerE_petal P]
    exact ((P.petal j).lift s).src _
  dst := by
    rintro ⟨j,i⟩
    change powerV P s (slot j (R P s _)) = _
    rw [powerV_slot,eval_R,powerE_petal P]
    exact ((P.petal j).lift s).dst _

theorem dualTile_robust (P : Tile a c r) (s t : ℕ) {δ : ℝ}
    (h : Robust (dual (P.powerFrame t) s) δ) : Robust ((P.dualTile s).powerFrame t) δ :=
  (P.dualPowerMap s t).robust (powerV_inj ..) (powerE_inj ..) h

end
end E571Work.Tile
