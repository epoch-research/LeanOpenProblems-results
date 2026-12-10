import Submission.E101.Field.GaugePeriod
import Submission.E101.Linear.MotionFlags
import Submission.E101.Process.ValidBasic
import Submission.E101.Process.WireRep

/-! # A flagRows client of the retained-period theorem

Use the actual equality-bit names of the parent, including when a name's
first representative flag lies at a deleted site. No masked kernel is rebuilt.
-/

namespace E101.Gauge.CodeLab
open Process Critical Motion Matrix
noncomputable section
variable {x : Code} {gap : ℝ} (V : Valid gap x) (hg : 0 < gap)

abbrev Live (x : Code) := {p : Cell // x.live p = true}
include V in
private theorem names : NameLaw x := ⟨V.refl_iff,V.symm,@V.trans,@V.same_data⟩

/-- The name of a flag is read only with evidence that the flag is live. -/
def name (i : Flag) (hl : x.live i.1 = true) : Rep x := ⟨repOf x i,(names V).isRep_repOf hl⟩

@[simp] theorem vel_name (i : Flag) (hl : x.live i.1 = true) : x.vel (name V i hl) = x.vel i :=
  (V.same_data ((names V).same_repOf hl)).2.2.1.symm
@[simp] theorem off_name (i : Flag) (hl : x.live i.1 = true) : x.off (name V i hl) = x.off i :=
  (V.same_data ((names V).same_repOf hl)).2.2.2.symm

include V hg in
private theorem vel_inj (p : Live x) : Function.Injective fun i : Role => x.vel (p.val,i) :=
  fun _ _ e => V.role_of_vel_eq hg p.property p.property e

/-- True rows with one lab slot pair per **distinct parent wire**. -/
def drawing : Drawing (Rep x) (Live x) where
  wire p := ⟨fun i => name V (p.val,i) p.property, fun i j e => (V.same_at_live _ p.property i j).mp
    (((names V).same_iff_repOf_eq p.property p.property).mpr (congrArg Subtype.val e))⟩
  h l := x.off l
  v l := x.vel l
  pos p := x.pos p
  inc p i := by
    change _ = x.off (name V (p.val,i) p.property) + x.vel (name V (p.val,i) p.property)*_
    rw [off_name,vel_name]; simp [Code.off]
  transverse p := by
    intro i j e; apply vel_inj V hg p
    change x.vel (name V (p.val,i) p.property) = x.vel (name V (p.val,j) p.property) at e
    simpa only [vel_name] using e

/-- Padded pullback of a motion indexed by names. -/
def flags (w : Rep x × Fin 2 → ℝ) (s : FlagSlot) : ℝ :=
  if hl : x.live s.1.1 = true then w (name V s.1 hl,s.2) else 0

theorem flags_mem_full {w : Rep x × Fin 2 → ℝ} (hw : (drawing V hg).Compatible w) :
    flags V w ∈ full (flagRows x) := by
  apply (mem_full_flagRows_iff x _ (fun p hp => (vel_inj V hg ⟨p,hp⟩).ne (by decide))).mpr
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨B,A,h⟩ := hw ⟨p,hp⟩
    change ∀ i : Role, w (name V (p,i) hp,0) + (x.pos p).1*w (name V (p,i) hp,1) =
      B + A*x.vel (name V (p,i) hp) at h
    exact ⟨B,A,fun i => by simpa [flags,hp] using h i⟩
  · intro i j e c
    obtain ⟨hi,hj,_⟩ := V.same_data e
    have eqn : name V i hi = name V j hj := Subtype.ext ((names V).repOf_eq_of_same e)
    simp [flags,hi,hj,eqn]
  · intro i hi c; simp [flags,hi]

/-- Algebraicity from representations of all `Motion.full (flagRows x)`
profiles. Both the hypothesis on the gauge and the walk use just retained
rows; the quantified flag motion satisfies *every parent equation*. -/
theorem isAlgebraic_period {b n : ℕ} (keep : Set (Live x)) (z : Rep x → Vec b)
    (aff : ((drawing V hg).restrict keep).AffineRows z)
    (model : ∀ w ∈ full (flagRows x), ∃ P : QPoly b, ((drawing V hg).restrict keep).Symbols z P ∧
      ∀ p ∈ keep, ∀ i t, w ((p.val,i),0) + t*w ((p.val,i),1) =
        z (name V (p.val,i) p.property) ⬝ᵥ P.eval (t,x.off (p.val,i) + x.vel (p.val,i)*t))
    {c : ComparisonCycle (Rep x) n} (hc : ((drawing V hg).restrict keep).CycleOn c) :
    IsAlgebraic ℚ (c.period fun l => x.vel l) := by
  apply (drawing V hg).isAlgebraic_retained_period keep aff _ hc
  intro u hu
  obtain ⟨P,hs,h⟩ := model (flags V u) (flags_mem_full V hg hu)
  refine ⟨P,hs,?_⟩
  intro p i t
  let l := name V (p.val.val,i) p.val.property
  change u (l,0) + t*u (l,1) = z l ⬝ᵥ P.eval (t,x.off l + x.vel l*t)
  simpa [l,flags,p.val.property] using h p.val p.property i t

end
end E101.Gauge.CodeLab
