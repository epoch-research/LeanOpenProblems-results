import Submission.HNSix.SmoothingVolume
import Submission.HNSix.InvariantLawFixed

/-! Existence of a local Banach volume. M. Riesz's positive extension theorem gives a
nonempty space of positive integral extensions. This is a compact convex subset of
a product of real lines. The commuting translations on it have a common fixed point.
No measurability of the functions in the enlarged domain is imposed. -/
noncomputable section
namespace HNSix
open Set MeasureTheory

namespace VolumeConstruction

private def B : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | BoxFn f}
  zero_mem' := BoxFn.zero
  add_mem' := BoxFn.add
  smul_mem' := fun a _ hx => BoxFn.smul a hx

private abbrev D := ↥B
private abbrev Values := D → ℝ

private def meas : Submodule ℝ D where
  carrier := {f : D | Integrable (f.1 : ℝ → ℝ) volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun {f g} hf hg => Integrable.add (f := f.1) (g := g.1) hf hg
  smul_mem' := fun a f hf => Integrable.const_mul (f := f.1) hf a

private def ordinary : D →ₗ.[ℝ] ℝ := ⟨meas, {
  toFun := fun f => ∫ x, f.1.1 x
  map_add' := fun f g => integral_add (μ := volume) (f := f.1.1) (g := g.1.1) f.2 g.2
  map_smul' := fun a f => integral_const_mul a f.1.1 }⟩

private def cone : PointedCone ℝ D where
  carrier := {f | ∀ x, 0 ≤ f.1 x}
  zero_mem' := fun _ => le_rfl
  add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
  smul_mem' := fun a _ hf x => mul_nonneg a.property (hf x)

private theorem int_box (a b : ℝ) : Integrable (boxInd a b) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_ne_top)

/-- Integrable elements majorize the absolute value of each element. -/
private theorem majorant (f : D) : ∃ g : meas, ∀ x, |f.1 x| ≤ g.1.1 x := by
  obtain ⟨R,C,hR,hC,H,S⟩ := f.2
  let g : D := ⟨fun x => C*boxInd (-R) R x, BoxFn.smul C (BoxFn.box ..)⟩
  refine ⟨⟨g,(int_box (-R) R).const_mul C⟩, fun x => ?_⟩
  change |f.1 x| ≤ C*boxInd (-R) R x
  by_cases hx : x ∈ Icc (-R) R
  · simpa only [boxInd,indicator_of_mem hx,mul_one] using H x
  · simp only [boxInd,indicator_of_notMem hx,mul_zero,S x (lt_of_not_ge fun H => hx (abs_le.mp H)),abs_zero,le_rfl]

private def states : Set Values := {L |
  (∀ f g, L (f+g) = L f + L g) ∧ (∀ (a : ℝ) f, L (a • f) = a * L f) ∧
  (∀ f : D, (∀ x, 0 ≤ f.1 x) → 0 ≤ L f) ∧ (∀ f : D, Integrable f.1 → L f = ∫ x, f.1 x)}

private theorem states_nonempty : states.Nonempty := by
  obtain ⟨L,hL,pL⟩ := riesz_extension cone ordinary (fun f hf => integral_nonneg hf) (fun f => by
    obtain ⟨g,hg⟩ := majorant f
    refine ⟨g, fun x => ?_⟩
    change 0 ≤ g.1.1 x + f.1 x
    have := neg_le_abs (f.1 x); linarith [hg x])
  exact ⟨L,fun f g => map_add L f g, fun a f => map_smul L a f, pL, fun f hf => hL ⟨f,hf⟩⟩

private theorem states_closed : IsClosed states := by
  simp only [states, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun f => isClosed_iInter fun g => ?_).inter
    ((isClosed_iInter fun a => isClosed_iInter fun f => ?_).inter
      ((isClosed_iInter fun f => isClosed_iInter fun _ => ?_).inter
       (isClosed_iInter fun f => isClosed_iInter fun _ => ?_)))
  · exact isClosed_eq (continuous_apply _) ((continuous_apply f).add (continuous_apply g))
  · exact isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  · exact isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_eq (continuous_apply _) continuous_const

private theorem states_compact : IsCompact states := by
  choose g hg using majorant
  let K (f : D) := ∫ x, (g f).1.1 x
  apply (isCompact_univ_pi (s := fun f => Icc (-K f) (K f)) fun _ => isCompact_Icc).of_isClosed_subset states_closed
  rintro L ⟨hadd,hsm,hpos,hint⟩
  apply mem_univ_pi.mpr; intro f
  let u := (g f).1
  have h₁ := hpos (u+f) fun x => by
    change 0 ≤ (g f).1.1 x + f.1 x
    linarith [hg f x,neg_le_abs (f.1 x)]
  have h₂ := hpos (u+(-1 : ℝ) • f) fun x => by
    change 0 ≤ (g f).1.1 x + (-1)*f.1 x
    linarith [hg f x,le_abs_self (f.1 x)]
  rw [hadd] at h₁ h₂; rw [hsm] at h₂
  have hu : L u = K f := hint _ (g f).2
  exact ⟨by linarith,by linarith⟩

private theorem states_convex : Convex ℝ states := by
  rintro L ⟨La,Ls,Lp,Li⟩ M ⟨Ma,Ms,Mp,Mi⟩ a b ha hb hab
  refine ⟨fun f g => ?_,fun c f => ?_,fun f hf => ?_, fun f hf => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,La,Ma]; ring
  · simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,Ls,Ms]; ring
  · exact add_nonneg (mul_nonneg ha (Lp f hf)) (mul_nonneg hb (Mp f hf))
  · simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,Li f hf,Mi f hf,← add_mul,hab,one_mul]

private def translate (h : ℝ) : D →ₗ[ℝ] D where
  toFun f := ⟨fun x => f.1 (x+h),BoxFn.shift h f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def push (h : ℝ) : Values →L[ℝ] Values where
  toFun L f := L (translate h f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun f => continuous_apply (translate h f)

private theorem states_push (h : ℝ) : MapsTo (push h) states states := by
  rintro L ⟨La,Ls,Lp,Li⟩
  refine ⟨fun f g => ?_,fun a f => ?_,fun f hf => ?_,fun f hf => ?_⟩
  · exact La (translate h f) (translate h g)
  · exact Ls a (translate h f)
  · exact Lp _ fun t => hf (t+h)
  · exact (Li _ (hf.comp_add_right h)).trans (integral_add_right_eq_self f.1 h)

private theorem push_commute (a b : ℝ) : Function.Commute (push a) (push b) := by
  intro L; funext f; apply congrArg L; apply Subtype.ext; funext t
  change f.1 (t+b+a) = f.1 (t+a+b); rw [add_right_comm]

/-- The construction actually agrees with the ordinary integral on *all integrable* tests
in its support-wise domain. -/
theorem exists_integrable_volume : ∃ Λ : LocalVolume, ∀ f, BoxFn f → Integrable f → Λ.L f = ∫ x, f x := by
  classical
  obtain ⟨L,⟨La,Ls,Lp,Li⟩,H⟩ := InvariantLaw.common_fixed states_compact states_convex states_nonempty
    push states_push push_commute
  let I (f : ℝ → ℝ) := if hf : BoxFn f then L ⟨f,hf⟩ else 0
  have Ieq {f : ℝ → ℝ} (hf : BoxFn f) : I f = L ⟨f,hf⟩ := dif_pos hf
  have Ii {f : ℝ → ℝ} (hf : BoxFn f) (hi : Integrable f) : I f = ∫ x, f x :=
    (Ieq hf).trans (Li _ hi)
  refine ⟨{ L := I
            add := fun hf hg => ?_
            smul := fun a {f} hf => ?_
            pos := fun hf hp => ?_
            shift := fun h {f} hf => ?_
            integral := fun hc hk => Ii (BoxFn.of_compact hc hk) (hc.integrable_of_hasCompactSupport hk)
            box := fun a b hab => ?_ },fun _ => Ii⟩
  · rw [Ieq (hf.add hg),Ieq hf,Ieq hg]; exact La ⟨_,hf⟩ ⟨_,hg⟩
  · rw [Ieq (BoxFn.smul a hf),Ieq hf]; exact Ls a ⟨_,hf⟩
  · rw [Ieq hf]; exact Lp _ hp
  · rw [Ieq (BoxFn.shift h hf),Ieq hf]; exact congrFun (H h) ⟨_,hf⟩
  · rw [Ii (BoxFn.box ..) (int_box ..)]
    exact (integral_indicator_one measurableSet_Icc).trans (Real.volume_real_Icc_of_le hab)

end VolumeConstruction

/-- A translation-invariant local Banach volume exists on the real line. -/
theorem LocalVolume.exists_volume : Nonempty LocalVolume :=
  ⟨VolumeConstruction.exists_integrable_volume.choose⟩

end HNSix
