import Submission.E101.Linear.BundleMask
import Submission.E101.Linear.BundleLab

/-! # Actual restrictions of the full parent to live slots

The target `X` specifies *where* we read, and `P` specifies *all equations*
that must still admit a common solution. On a second mask, restrict this
same image. Do not take `full (flagRows X)` as the tracked space.
-/
namespace E101.Bundle
open Module Submodule Set LinearMap Function Process Motion Stationary
noncomputable section

def liveSlots (X : Code) (s : FlagSlot) : Bool := X.live s.1.1

def parentSpace (P X : Code) : Submodule ℝ Profile := (full (flagRows P)).map (retain (liveSlots X))

/-- One global extension, not a different motion for every finite list. -/
theorem mem_parentSpace (P X : Code) (w : Profile) : w ∈ parentSpace P X ↔
    ∃ u ∈ full (flagRows P), ∀ s : FlagSlot, w s = if X.live s.1.1 then u s else 0 := by
  constructor
  · rintro ⟨u,hu,rfl⟩; exact ⟨u,hu,fun s => retain_apply _ _ s⟩
  · rintro ⟨u,hu,h⟩; exact ⟨u,hu,funext fun s => (retain_apply ..).trans (h s).symm⟩

private def slotRead (X : Code) (s : FlagSlot) : Sparse FlagSlot := if X.live s.1.1 then coord s else 0

private theorem range_slotRead (P X : Code) : LinearMap.range (read (flagRows P) (slotRead X)) = parentSpace P X := by
  have he : read (flagRows P) (slotRead X) = (retain (liveSlots X)).domRestrict (full (flagRows P)) := by
    apply LinearMap.ext; intro w; funext s; cases h : X.live s.1.1 <;> simp [slotRead,h,liveSlots]
  rw [he,LinearMap.range_domRestrict,parentSpace]

/-- The Borel graph and finite rank strata of the actual padded restrictions. -/
def parentField {Ω : Type*} [MeasurableSpace Ω] (P X : Ω → Code) (hP : Measurable P) (hX : Measurable X) :
    BorelField Ω FlagSlot := by
  let V := BorelField.ofReads (flagRows ∘ P) (slotRead ∘ X) (fun j i => (measurable_flagRows j i).comp hP)
    (fun s i => by
      simp only [Function.comp_apply,slotRead,apply_ite (fun f : Sparse FlagSlot => f i)]
      exact Measurable.ite (((Code.continuous_live s.1.1).measurable.comp hX).eq_const true).setOf measurable_const measurable_const)
  exact { space := fun z => parentSpace (P z) (X z), graph := by simpa only [V,BorelField.ofReads,Function.comp_apply,range_slotRead] using V.graph,
          stratum := fun n => by simpa only [V,BorelField.ofReads,Function.comp_apply,range_slotRead] using V.stratum n }

/-- The core's list bound, testing only retained flags (and hence never
requiring a rank bound on all of `P`). Empty masks and rank zero are allowed. -/
theorem finite_parentSpace (P X : Code) (b : ℕ)
    (bound : ∀ m (l : Fin m → FlagSlot), (∀ j, X.live (l j).1.1 = true) → restrictionRank (flagRows P) l ≤ b) :
    FiniteDimensional ℝ (parentSpace P X) ∧ finrank ℝ (parentSpace P X) ≤ b := by
  let k := liveSlots X
  let f := (Subtype.val : {s // k s = true} → FlagSlot)
  obtain ⟨hf,hb⟩ := finiteDimensional_of_bounded (flagRows P) (coord ∘ f) b (fun m l => bound m (f ∘ l) (fun j => (l j).property))
  have he : parentSpace P X = (LinearMap.range (restrictSlots (flagRows P) f)).map (pad k) := by
    rw [← LinearMap.range_comp, ← range_slotRead]
    congr 1; apply LinearMap.ext; intro w; funext s
    change read _ _ _ s = dite (k s = true) _ _
    by_cases h : k s = true <;> simp [slotRead,k,liveSlots] at h ⊢ <;> simp [h,f]
    exact (restrictSlots_apply (flagRows P) f w ⟨s,h⟩).symm
  rw [he]; exact ⟨Module.Finite.map ..,(finrank_map_le ..).trans hb⟩

theorem retain_lab (X : Code) (g : Cell) : (lab g).toLinearMap.comp (retain (liveSlots X)) =
    (retain (liveSlots (Code.shift g X))).comp (lab g).toLinearMap := by
  apply LinearMap.ext; intro w; funext ⟨i,c⟩
  fin_cases c <;> cases h : X.live (g+i.1) <;> simp [liveSlots, Code.moveFlag,h]

/-- The rerooting is onto the *actual* new restricted space. -/
theorem map_parentSpace (P X : Code) (g : Cell) :
    (parentSpace P X).map (lab g).toLinearMap = parentSpace (Code.shift g P) (Code.shift g X) := by
  rw [parentSpace,parentSpace,← map_full_lab,← Submodule.map_comp,← Submodule.map_comp,retain_lab]

/-- Exact image under a second thinning. -/
theorem parentSpace_mask (P X : Code) (b : Keep.Bits) :
    parentSpace P (X.mask b) = (parentSpace P X).map (retain (fun s => b s.1.1)) := by
  simp only [parentSpace,← Submodule.map_comp,retain_comp]; congr 2; funext s
  exact Bool.and_comm ..

theorem live_vel_ne {P : Code} {gap : ℝ} (v : Valid gap P) (hg : 0 < gap) (p : Cell) (hp : P.live p = true) :
    P.vel (p,0) ≠ P.vel (p,1) := by
  have hh := v.cross_vel (i := (p,0)) (j := (p,1)) hp hp (show (0 : Role) < 1 by decide); linarith

/-- The tracked space satisfies the masked drawing's name, site, and padding
equations. This is only an inclusion: rebuilding the masked kernel need not
give parent-extendible motions. -/
theorem parentSpace_le_mask_full (P : Code) (b : Keep.Bits) :
    parentSpace P (P.mask b) ≤ full (flagRows (P.mask b)) := by
  intro w hw
  obtain ⟨u,hu,h⟩ := (mem_parentSpace ..).mp hw
  have H := (mem_full_iff ..).1 hu
  have kept (i : Flag) (c : Fin 2) (hi : b i.1 = true) : w (i,c) = u (i,c) := by
    cases hl : P.live i.1 with
    | true => simpa [hi,hl] using h (i,c)
    | false =>
      have h0 : u (i,c) = 0 := by simpa [flagRows,hl] using H (.inr (.inr (i,c)))
      simpa only [Code.mask_live, hl, Bool.and_false, Bool.false_eq_true, if_false, h0] using h (i,c)
  apply (mem_full_iff ..).2
  rintro (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩))
  · cases hl : (P.mask b).live p with
    | false => simp [flagRows,hl]
    | true =>
      obtain ⟨hb,hp⟩ := Code.mask_live_iff.1 hl
      have eq (j : Role) (c : Fin 2) := kept (p,j) c hb
      simpa only [flagRows,hl,hp,if_true,pairing_siteRow,eq,Code.mask_pos,Code.mask_vel] using H (.inl (p,o))
  · cases hs : (P.mask b).same i j with
    | false => simp [flagRows,hs]
    | true =>
      obtain ⟨⟨hi,hj⟩,he⟩ : (b i.1 = true ∧ b j.1 = true) ∧ P.same i j = true := by simpa using hs
      simpa only [flagRows,hs,he,if_true,map_sub,pairing_coord,kept i c hi,kept j c hj] using H (.inr (.inl ((i,j),c)))
  · cases hl : (P.mask b).live i.1 with
    | true => simp [flagRows,hl]
    | false => simpa only [flagRows,hl,Bool.false_eq_true,if_false,pairing_coord] using h (i,c)

end
end E101.Bundle
