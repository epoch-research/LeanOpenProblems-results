import Submission.E101.Linear.BundleParent
import Submission.E101.Linear.BundleTransport
import Submission.E101.Process.CoreLimit

/-! # Framing the full-parent restrictions on the active ergodic core -/
namespace E101.Bundle
open Process Stationary Motion MeasureTheory Module LinearMap Filter Function
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {P X : Ω → Code} {gap : ℝ} {r : ℕ}

namespace ProfileFrame
variable (F : ProfileFrame Ω r)

/-- The actual padded restrictions of **all** full parent motions, with
unique frame coefficients. This is stronger than solving every retained row. -/
abbrev FramesParent (μ : Measure Ω) (P X : Ω → Code) := F.Frames μ fun z => parentSpace (P z) (X z)

structure Physical (μ : Measure Ω) (X : Ω → Code) : Prop where
  named : ∀ᵐ z ∂μ, ∀ c i j, (X z).same i j = true → ∀ d, F.synth z c (i,d) = F.synth z c (j,d)
  compatible : ∀ᵐ z ∂μ, ∀ c p, (X z).live p = true → ∃ B A : ℝ, ∀ j : Role,
    F.synth z c ((p,j),0) + ((X z).pos p).1 * F.synth z c ((p,j),1) = B + A * (X z).vel (p,j)
  padded : ∀ᵐ z ∂μ, ∀ c i, (X z).live i.1 = false → ∀ d, F.synth z c (i,d) = 0

theorem physical_of_mem (D : IsDrawing μ gap X) (hg : 0 < gap)
    (mem : ∀ᵐ z ∂μ, ∀ c, F.synth z c ∈ full (flagRows (X z))) : F.Physical μ X := by
  have H {z} (v : Valid gap (X z)) (h : ∀ c, F.synth z c ∈ full (flagRows (X z))) c :=
    (mem_full_flagRows_iff (X z) (F.synth z c) (live_vel_ne v hg)).mp (h c)
  have h := D.valid.and mem
  exact ⟨h.mono fun _ hz c => (H hz.1 hz.2 c).2.1, h.mono fun _ hz c => (H hz.1 hz.2 c).1,
    h.mono fun _ hz c => (H hz.1 hz.2 c).2.2⟩

theorem Physical.range_le {F : ProfileFrame Ω r} (phys : F.Physical μ X) (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∀ᵐ z ∂μ, LinearMap.range (F.synth z) ≤ full (flagRows (X z)) := by
  filter_upwards [D.valid,phys.named,phys.compatible,phys.padded] with z v hn hc hp w ⟨c,hw⟩
  rw [← hw]; exact (mem_full_flagRows_iff _ _ (live_vel_ne v hg)).mpr ⟨hc c,hn c,hp c⟩

theorem physical_of_framesParent (D : IsDrawing μ gap X) (hg : 0 < gap) (hF : F.FramesParent μ P X)
    (b : Ω → Keep.Bits) (mask : ∀ᵐ z ∂μ, X z = (P z).mask (b z)) : F.Physical μ X := by
  apply F.physical_of_mem D hg
  filter_upwards [mask,hF] with z hz hf c
  have hw : F.synth z c ∈ parentSpace (P z) (X z) := hf.2.le ((F.synth z).mem_range_self c)
  rw [hz] at hw ⊢; exact parentSpace_le_mask_full _ _ hw

/-- Both directions of the extension assertion: every frame vector extends,
and every parent has exactly one set of coefficients **for its restriction**. -/
theorem parent_exact (h : F.FramesParent μ P X) : ∀ᵐ z ∂μ,
    (∀ c, ∃ u ∈ full (flagRows (P z)), ∀ s : FlagSlot, F.synth z c s = if (X z).live s.1.1 then u s else 0) ∧
    ∀ u : full (flagRows (P z)), ∃! c, F.synth z c = retain (liveSlots (X z)) u.val := by
  filter_upwards [h] with z hz
  constructor
  · intro c; apply (mem_parentSpace ..).mp; rw [← hz.2]; exact (F.synth z).mem_range_self c
  · intro u
    have hu : retain (liveSlots (X z)) u.val ∈ parentSpace (P z) (X z) := ⟨_,u.property,rfl⟩
    rw [← hz.2] at hu; obtain ⟨c,hc⟩ := hu
    exact ⟨c,hc,fun c' h' => hz.1 (h'.trans hc.symm)⟩

theorem ae_dim {V : Ω → Submodule ℝ Profile} (h : F.Frames μ V) : ∀ᵐ z ∂μ, HasDim (V z) r := by
  filter_upwards [h] with z hz
  rw [← hz.2]; let e := LinearEquiv.ofInjective (F.synth z) hz.1
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (finrank_fin_fun ℝ)⟩

private def vertical (p : Code) (s : FlagSlot) : ℝ := if p.live s.1.1 && decide (s.2 = 0) then 1 else 0

private theorem vertical_mem {p : Code} (v : Valid gap p) (hg : 0 < gap) : vertical p ∈ full (flagRows p) := by
  apply (mem_full_flagRows_iff _ _ (live_vel_ne v hg)).2
  refine ⟨fun q hq => ⟨1,0,fun j => by simp [vertical,hq]⟩, fun i j hj c => ?_, fun i hi c => by simp [vertical,hi]⟩
  simp only [vertical,(v.same_data hj).1,(v.same_data hj).2.1]

/-- On an active thinning of a valid parent the restriction contains the
nonzero vertical translation. In particular the scenery sphere has seeds;
this is not an additional rank hypothesis. -/
theorem rank_pos (D : IsDrawing μ gap X) (hg : 0 < gap) (vp : ∀ᵐ z ∂μ, Valid gap (P z))
    (sub : ∀ᵐ z ∂μ, (X z).live 0 = true → (P z).live 0 = true) (hF : F.FramesParent μ P X) : 0 < r := by
  by_contra! h; obtain rfl := Nat.eq_zero_of_le_zero h
  have dead : ∀ᵐ z ∂μ, (X z).live 0 = false := by
    filter_upwards [vp, sub, F.parent_exact hF] with z v hs he
    refine Bool.eq_false_iff.mpr fun hon => ?_
    obtain ⟨c,hc,_⟩ := he.2 ⟨vertical (P z), vertical_mem v hg⟩
    have eq := congrFun hc (((0,0) : Flag),0)
    rw [Subsingleton.elim c 0, map_zero] at eq
    simp [liveSlots,vertical,hon,hs hon] at eq
  have h0 : ∫ z, liveAtZero (X z) ∂μ = 0 := by
    calc _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (dead.mono fun z hz => by simp [liveAtZero,hz])
         _ = _ := by simp
  exact D.active.ne' h0

end ProfileFrame

/-- Given the thinned drawing and the parent factor, the finite retained-list
bound suffices. No control on the other slots, finite-dimensional parent,
Borel parent lifts, equivariant basis, or new rank bound after a shift is
required. The mask identity may itself be only a.e. -/
theorem exists_restricted_frame [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    (D : IsDrawing μ gap X) (hg : 0 < gap) (hP : Measurable P)
    (eP : ∀ g : Cell, ∀ᵐ z ∂μ, P (g +ᵥ z) = Code.shift g (P z))
    (bits : Ω → Keep.Bits) (mask : ∀ᵐ z ∂μ, X z = (P z).mask (bits z)) (b : ℕ)
    (bound : ∀ᵐ z ∂μ, ∀ (m : ℕ) (l : Fin m → FlagSlot), (∀ j, bits z (l j).1.1 = true) →
      restrictionRank (flagRows (P z)) l ≤ b) :
    ∃ r ≤ b, ∃ F : ProfileFrame Ω r, F.FramesParent μ P X ∧ F.Physical μ X := by
  let V := parentField P X hP D.measurable
  have hb : ∀ᵐ z ∂μ, FiniteDimensional ℝ (V.space z) ∧ finrank ℝ (V.space z) ≤ b := by
    filter_upwards [mask,bound] with z hz hr
    exact finite_parentSpace _ _ b fun m l hl => hr m l fun j => Code.mask_live_iff.mp (hz ▸ hl j) |>.1
  obtain ⟨r,hr,F,hF⟩ := V.exists_profileFrame D.erg b hb fun g => by
    filter_upwards [eP g,D.equivariant g] with z hp hx
    change (parentSpace _ _).map _ = parentSpace _ _; rw [hp,hx,map_parentSpace]
  exact ⟨r,hr,F,hF,F.physical_of_framesParent D hg hF bits mask⟩

/-- The actual crop/limit endpoint: both drawings are on the same extension;
the projection preserves the original marginal. The result does not replace
the retained geometry by a conditional law of the parent. -/
theorem exists_framed_extension [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    (D : IsDrawing μ gap P) (hg : 0 < gap) : ∃ ν : ProbabilityMeasure (Ω × Keep.Bits),
    let m := (ν : Measure (Ω × Keep.Bits))
    let Q := P ∘ Prod.fst (β := Keep.Bits)
    let X := fun z : Ω × Keep.Bits => (Q z).mask z.2
    MeasurePreserving Prod.fst m μ ∧ IsDrawing m gap Q ∧ IsDrawing m gap X ∧
    ∃ r > 0, ∃ F : ProfileFrame (Ω × Keep.Bits) r, F.FramesParent m Q X ∧ F.Physical m X := by
  obtain ⟨b,ν,hπ,parent,ha,hl,hb⟩ := Core.exists_ranked_extension D hg
  have thin := parent.mask (b := Prod.snd) measurable_snd (fun _ => .of_forall fun _ => rfl) hl ha
  obtain ⟨r,_,F,hF,hphys⟩ := exists_restricted_frame thin hg parent.measurable parent.equivariant Prod.snd (.of_forall fun _ => rfl) b hb
  have hr := F.rank_pos thin hg parent.valid (.of_forall fun _ h => (Code.mask_live_iff.mp h).2) hF
  exact ⟨ν,hπ,parent,thin,r,hr,F,hF,hphys⟩

end
end E101.Bundle
