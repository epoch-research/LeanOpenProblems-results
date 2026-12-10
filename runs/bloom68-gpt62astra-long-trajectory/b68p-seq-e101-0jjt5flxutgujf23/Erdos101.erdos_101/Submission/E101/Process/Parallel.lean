import Submission.E101.Process.Pin
import Submission.E101.Linear.BundleLab

/-! # An invariant profile line consists of parallel readings

No joint first moment of the profile values is required. A representative
of a moving vector line can be rescaled, even by a negative scalar, on each
origin change. A nonconstant affine reading would mark its own zero.
-/
namespace E101.Process.Pin
open MeasureTheory Set E101.Bundle
open scoped Classical
noncomputable section

/-- Address of the unique zero, if any; a constant zero profile has no pin. -/
def zeroAddr (x : Code) (w : Profile) (i : Flag) : Option Cell :=
  if w (i,1) = 0 then none else
    let t := -w (i,0) / w (i,1)
    some (⌊t⌋,⌊x.off i + x.vel i*t⌋)

@[simp] theorem zeroAddr_eq_none (x : Code) (w : Profile) (i : Flag) :
    zeroAddr x w i = none ↔ w (i,1) = 0 := by simp [zeroAddr]

theorem zeroAddr_named {x : Code} (hx : NameLaw x) {w : Profile}
    (hw : ∀ i j, x.same i j = true → ∀ c, w (i,c) = w (j,c)) {i j : Flag} (e : x.same i j = true) :
    zeroAddr x w i = zeroAddr x w j := by
  simp only [zeroAddr,hw i j e,(hx.same_data e).2.2.1,(hx.same_data e).2.2.2]

theorem zeroAddr_loc {x : Code} {w : Profile} {i : Flag} {p : Cell} {n : ℕ}
    (hp : p ∈ Core.square n) (ha : zeroAddr x w i = some p) :
    ∃ t : ℝ, |t| ≤ n ∧ |x.off i+x.vel i*t| ≤ n := by
  rw [zeroAddr] at ha
  split_ifs at ha with h
  obtain rfl := Option.some.inj ha
  have axis {z : ℝ} (h : ⌊z⌋ ∈ Core.axis n) : |z| ≤ n := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp h
    have lo : -(n:ℝ) ≤ (⌊z⌋:ℝ) := by exact_mod_cast hl
    have hi : (⌊z⌋:ℝ) + 1 ≤ n := by exact_mod_cast (show ⌊z⌋ + 1 ≤ (n:ℤ) by omega)
    exact abs_le.mpr ⟨lo.trans (Int.floor_le _),(Int.lt_floor_add_one _).le.trans hi⟩
  exact ⟨_,axis (Finset.mem_product.mp hp).1,axis (Finset.mem_product.mp hp).2⟩

theorem zeroAddr_shift_iff (x : Code) (w : Profile) (g : Cell) {u : ℝ} (hu : u ≠ 0) (i : Flag) (p : Cell) :
    zeroAddr (Code.shift g x) (u • lab g w) i = some p ↔ zeroAddr x w (Code.moveFlag g i) = some (g+p) := by
  let j := Code.moveFlag g i
  let t := -w (j,0)/w (j,1)
  let y := x.off j+x.vel j*t
  by_cases ha : w (j,1) = 0
  · simp [zeroAddr,← show j = Code.moveFlag g i from rfl,ha]
  have e : -(u*(w (j,0)+(g.1:ℝ)*w (j,1)))/(u*w (j,1)) = t-g.1 := by dsimp [t]; field_simp; ring
  have e' : x.off j+x.vel j*(g.1:ℝ)-g.2+x.vel j*(t-g.1) = y-g.2 := by dsimp [y]; ring
  simp only [zeroAddr,Pi.smul_apply,smul_eq_mul,lab_apply,labMap_a,labMap_k,
    ← show j = Code.moveFlag g i from rfl,mul_ne_zero hu ha,ha,if_false,e,Code.shift_off,Code.shift_vel]
  change some (⌊t-(g.1:ℝ)⌋,⌊x.off j+x.vel j*(g.1:ℝ)-g.2+x.vel j*(t-g.1)⌋) = some p ↔ some (⌊t⌋,⌊y⌋) = some (g+p)
  simp only [e',Int.floor_sub_intCast,Option.some.injEq,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  omega

/-- Simultaneously every live flag has zero time slope, for *any*
representative (only its line need be invariant). -/
theorem parallel_of_stationary_ray {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
    {X : Ω → Code} {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} (D : IsDrawing μ gap X)
    {w : Ω → Profile} (mw : ∀ s, Measurable fun z => w z s)
    (names : ∀ᵐ z ∂μ, ∀ i j, (X z).same i j = true → ∀ c, w z (i,c) = w z (j,c))
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, ∃ u : ℝ, u ≠ 0 ∧ w (g +ᵥ z) = u • lab g (w z)) :
    ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true → w z (i,1) = 0 := by
  apply (no_address (a := fun z => zeroAddr (X z) (w z)) D ?_ ?_ ?_ ?_).mono
  · intro z h i hi
    exact (zeroAddr_eq_none ..).1 (h i hi)
  · intro i p
    have e (z : Ω) : (zeroAddr (X z) (w z) i = some p) ↔ w z (i,1) ≠ 0 ∧
        (⌊-w z (i,0)/w z (i,1)⌋ = p.1 ∧ ⌊(X z).off i + (X z).vel i * (-w z (i,0)/w z (i,1))⌋ = p.2) := by
      by_cases a : w z (i,1) = 0 <;> simp [zeroAddr,a,Prod.ext_iff]
    simp only [e,Set.ofPred_and]
    apply MeasurableSet.inter (measurableSet_eq_fun (mw _) measurable_const).compl
    have mt := (mw (i,0)).neg.div (mw (i,1))
    exact (measurableSet_eq_fun mt.floor measurable_const).inter (measurableSet_eq_fun
      (((Code.measurable_off i).comp D.measurable).add (((Code.measurable_vel i).comp D.measurable).mul mt)).floor measurable_const)
  · exact (D.valid.and names).mono fun _ ⟨v,h⟩ _ _ e => zeroAddr_named v.nameLaw h e
  · intro g
    filter_upwards [D.equivariant g,cov g] with z he ⟨u,hu,e⟩ i _ p
    rw [he,e]; exact zeroAddr_shift_iff _ _ _ hu i p
  · exact .of_forall fun _ _ _ _ hp h => zeroAddr_loc hp h

end
end E101.Process.Pin
