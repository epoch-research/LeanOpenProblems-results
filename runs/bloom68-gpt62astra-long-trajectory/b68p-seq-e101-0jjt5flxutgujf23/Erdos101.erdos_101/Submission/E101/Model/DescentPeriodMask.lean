import Submission.E101.Field.Periods

/-! # Signed comparison cycles of a whole-row mask

A first representative of a retained name is a live flag of the parent, but
need not be its *first* flag there. Conversely the parent representative may
be a dead flag of the mask. Transport by equality bits in the two labs.
-/
namespace E101.Model.DescentPeriod
open Process Stationary Gauge Critical Motion Matrix
noncomputable section
variable {P : Code} {gap : ℝ} (VP : Valid gap P) (bits : Keep.Bits)

/-- Reselect the parent name of a genuine output name. Injectivity uses both
keep bits (known on these flags), not identity of geometric coordinates. -/
def parentRep : Rep (P.mask bits) ↪ Rep P where
  toFun l := CodeLab.name VP l (Code.mask_live_iff.mp l.property.1).2
  inj' l k h := by
    obtain ⟨bl,hl⟩ := Code.mask_live_iff.mp l.property.1
    obtain ⟨bk,hk⟩ := Code.mask_live_iff.mp k.property.1
    apply ((VP.mask bits).nameLaw.same_iff_rep_eq l k).mp
    rw [Code.mask_same_of_keep bl bk]
    exact (VP.nameLaw.same_iff_repOf_eq hl hk).mpr (congrArg Subtype.val h)

theorem same_parentRep (l : Rep (P.mask bits)) : P.same l (parentRep VP bits l) = true :=
  VP.nameLaw.same_repOf (Code.mask_live_iff.mp l.property.1).2

@[simp] theorem vel_parentRep (l : Rep (P.mask bits)) : P.vel (parentRep VP bits l) = (P.mask bits).vel l :=
  CodeLab.vel_name VP l (Code.mask_live_iff.mp l.property.1).2

@[simp] theorem off_parentRep (l : Rep (P.mask bits)) : P.off (parentRep VP bits l) = (P.mask bits).off l :=
  CodeLab.off_name VP l (Code.mask_live_iff.mp l.property.1).2

/-- Naming a retained live flag commutes with lifting the name. -/
theorem parentRep_name (V : Valid gap (P.mask bits)) (i : Flag) (hi : (P.mask bits).live i.1 = true) :
    parentRep VP bits (CodeLab.name V i hi) = CodeLab.name VP i (Code.mask_live_iff.mp hi).2 := by
  have e := V.nameLaw.same_repOf hi
  apply Subtype.ext
  exact (VP.nameLaw.repOf_eq_of_same (Bool.and_eq_true_iff.mp e).2).symm

/-- The retained rows are selected by the *live field* of the output. -/
def liveRows (P x : Code) : Set (CodeLab.Live P) := {p | x.live p.val = true}

/-- Map visits and third witnesses, leaving the cyclic order unchanged. -/
def parentCycle {n : ℕ} (c : ComparisonCycle (Rep (P.mask bits)) n) : ComparisonCycle (Rep P) n :=
  ⟨fun e => parentRep VP bits (c.wire e), fun e => parentRep VP bits (c.third e)⟩

/-- The same cell, roles and third witness realize each lifted edge, including
its closing edge. Nothing is asserted about cycles lost under the mask. -/
theorem parentCycle_on (V : Valid gap (P.mask bits)) (hg : 0 < gap) {n : ℕ}
    {c : ComparisonCycle (Rep (P.mask bits)) n} (hc : (CodeLab.drawing V hg).CycleOn c) :
    ((CodeLab.drawing VP hg).restrict (liveRows P (P.mask bits))).CycleOn (parentCycle VP bits c) := by
  intro e
  obtain ⟨p,i,j,k,hij,hik,hjk,hi,hj,hk⟩ := hc e
  let q : CodeLab.Live P := ⟨p.val,(Code.mask_live_iff.mp p.property).2⟩
  have wire (a : Role) : (CodeLab.drawing VP hg).wire q a = parentRep VP bits ((CodeLab.drawing V hg).wire p a) :=
    (parentRep_name VP bits V (p.val,a) p.property).symm
  exact ⟨⟨q,p.property⟩,i,j,k,hij,hik,hjk,(wire i).trans (congrArg (parentRep VP bits) hi),
    (wire j).trans (congrArg (parentRep VP bits) hj),(wire k).trans (congrArg (parentRep VP bits) hk)⟩

theorem parentCycle_period {n : ℕ} (c : ComparisonCycle (Rep (P.mask bits)) n) :
    (parentCycle VP bits c).period (fun l => P.vel l) = c.period (fun l => (P.mask bits).vel l) := by
  simp only [ComparisonCycle.period,ComparisonCycle.gain,ComparisonCycle.target,parentCycle,vel_parentRep]

include VP in
/-- Pathwise flag-profile client: one polynomial per **full parent** motion
represents all its readings on the live output. Name features are only known
at output flags, not at arbitrary first representatives of `P`. -/
theorem algebraicPeriods_of_flagProfiles {x : Code} (mask : x = P.mask bits) (V : Valid gap x) (hg : 0 < gap)
    {b : ℕ} (f : Flag → Gauge.Vec b) (named : ∀ i j, x.same i j = true → f i = f j)
    (aff : ∀ p, x.live p = true → ∃ A B, ∀ a : Role, f (p,a) = B - x.vel (p,a) • A)
    (model : ∀ w ∈ full (flagRows P), ∃ Q : QPoly b,
      (∀ i : Flag, x.live i.1 = true → Q.symbol (x.vel i) (f i) = 0) ∧
      ∀ i : Flag, x.live i.1 = true → ∀ t : ℝ, w (i,0) + t*w (i,1) = f i ⬝ᵥ Q.eval (t,x.off i + x.vel i*t)) :
    Periods.AlgebraicPeriods x V hg := by
  subst x
  let F := Function.extend (parentRep VP bits) (fun l : Rep (P.mask bits) => f l) (fun _ => 0)
  have feature (i : Flag) (hl : (P.mask bits).live i.1 = true) :
      F (CodeLab.name VP i (Code.mask_live_iff.mp hl).2) = f i := by
    rw [← parentRep_name VP bits V i hl]
    exact ((parentRep VP bits).injective.extend_apply _ _ _).trans (named i _ (V.nameLaw.same_repOf hl)).symm
  intro n c hc
  rw [← parentCycle_period VP bits c]
  apply CodeLab.isAlgebraic_period VP hg (liveRows P (P.mask bits)) F ?_ ?_ (parentCycle_on VP bits V hg hc)
  · rintro ⟨⟨p,hp⟩,hl⟩
    obtain ⟨A,B,h⟩ := aff p hl
    refine ⟨A,B,fun a => ?_⟩
    change F (CodeLab.name VP (p,a) hp) = B - P.vel (CodeLab.name VP (p,a) hp) • A
    rw [feature (p,a) hl,CodeLab.vel_name]; exact h a
  · intro w hw
    obtain ⟨Q,hs,hr⟩ := model w hw
    refine ⟨Q,?_,?_⟩
    · rintro ⟨⟨p,hp⟩,hl⟩ a
      change Q.symbol (P.vel (CodeLab.name VP (p,a) hp)) (F (CodeLab.name VP (p,a) hp)) = 0
      rw [feature (p,a) hl,CodeLab.vel_name]; exact hs (p,a) hl
    · intro p hp a t
      rw [feature (p.val,a) hp]; exact hr (p.val,a) hp t

end
end E101.Model.DescentPeriod
