import Submission.HNSix.Rep

/-! A support-wise interface for integration of possibly nonmeasurable bounded
functions of bounded support. No property of `L` outside this domain is used. -/

noncomputable section
namespace HNSix
open Set MeasureTheory

/-- Bounded, boundedly supported, with **no** measurability requirement. -/
def BoxFn (f : ℝ → ℝ) : Prop := ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧
  (∀ x, |f x| ≤ C) ∧ ∀ x, R < |x| → f x = 0

/-- Indicator of a closed interval (endpoints have zero Banach volume). -/
def boxInd (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator (fun _ => 1)

namespace BoxFn
variable {f g : ℝ → ℝ}

theorem zero : BoxFn (fun _ => 0) := ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩

theorem add (hf : BoxFn f) (hg : BoxFn g) : BoxFn (fun x => f x + g x) := by
  obtain ⟨R,C,hR,hC,hf,sf⟩ := hf
  obtain ⟨S,D,hS,hD,hg,sg⟩ := hg
  exact ⟨max R S,C+D,hR.trans (le_max_left ..),add_nonneg hC hD,
    fun x => (abs_add_le ..).trans (add_le_add (hf _) (hg _)), fun x hx => by
      simp only [sf x ((le_max_left ..).trans_lt hx), sg x ((le_max_right ..).trans_lt hx), add_zero]⟩

theorem smul (a : ℝ) (hf : BoxFn f) : BoxFn (fun x => a * f x) := by
  obtain ⟨R,C,hR,hC,hf,sf⟩ := hf
  exact ⟨R,|a| * C,hR,by positivity, fun x => by simpa [abs_mul] using mul_le_mul_of_nonneg_left (hf x) (abs_nonneg a), fun x hx => by simp [sf x hx]⟩

theorem sub (hf : BoxFn f) (hg : BoxFn g) : BoxFn (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (smul (-1) hg)

theorem mul_bdd (hf : BoxFn f) (C : ℝ) (hg : ∀ x, |g x| ≤ C) : BoxFn (fun x => f x * g x) := by
  obtain ⟨R,D,hR,hD,hf,sf⟩ := hf
  have hC := (abs_nonneg _).trans (hg 0)
  exact ⟨R,D*C,hR,by positivity,fun x => by simpa [abs_mul] using mul_le_mul (hf x) (hg x) (abs_nonneg _) hD,fun x hx => by simp [sf x hx]⟩

theorem mul (hf : BoxFn f) (hg : BoxFn g) : BoxFn (fun x => f x * g x) := by
  obtain ⟨_,C,_,_,hg,_⟩ := hg
  exact hf.mul_bdd C hg

theorem shift (h : ℝ) (hf : BoxFn f) : BoxFn (fun x => f (x+h)) := by
  obtain ⟨R,C,hR,hC,hf,sf⟩ := hf
  refine ⟨R+|h|,C,by positivity,hC,fun x => hf _, fun x hx => sf _ ?_⟩
  have := abs_add_le (x+h) (-h)
  simp only [add_neg_cancel_right, abs_neg] at this
  linarith

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, BoxFn (F i)) :
    BoxFn (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hF i (by simp)).add (ih fun j hj => hF j (by simp [hj]))

theorem of_compact (hf : Continuous f) (hK : HasCompactSupport f) : BoxFn f := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  refine ⟨max R 0,max C 0,le_max_right ..,le_max_right ..,fun x => ?_, fun x hx => ?_⟩
  · by_cases h : f x = 0
    · simp [h]
    · exact (hC x (subset_tsupport f h)).trans (le_max_left ..)
  · by_contra hn
    have := hR (subset_tsupport f hn)
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact (hx.not_ge (this.trans (le_max_left ..)))

theorem box (a b : ℝ) : BoxFn (boxInd a b) := by
  refine ⟨max |a| |b|,1,(abs_nonneg _).trans (le_max_left ..),by norm_num,fun x => ?_,fun x hx => ?_⟩
  · simp only [boxInd, indicator_apply]; split <;> norm_num
  · apply indicator_of_notMem
    rintro ⟨h₁,h₂⟩
    exact hx.not_ge (abs_le.mpr ⟨by have := neg_abs_le a; grind,by have := le_abs_self b; grind⟩)

end BoxFn

structure LocalVolume where
  L : (ℝ → ℝ) → ℝ
  add {f g : ℝ → ℝ} : BoxFn f → BoxFn g → L (fun x => f x + g x) = L f + L g
  smul (a : ℝ) {f : ℝ → ℝ} : BoxFn f → L (fun x => a * f x) = a * L f
  pos {f : ℝ → ℝ} : BoxFn f → (∀ x, 0 ≤ f x) → 0 ≤ L f
  shift (h : ℝ) {f : ℝ → ℝ} : BoxFn f → L (fun x => f (x+h)) = L f
  integral {w : ℝ → ℝ} : Continuous w → HasCompactSupport w → L w = ∫ x, w x
  box (a b : ℝ) : a ≤ b → L (boxInd a b) = b-a

namespace LocalVolume
variable (Λ : LocalVolume) {f g : ℝ → ℝ}

@[simp] theorem zero : Λ.L (fun _ => 0) = 0 := by simpa using Λ.smul 0 BoxFn.zero

theorem sub (hf : BoxFn f) (hg : BoxFn g) : Λ.L (fun x => f x - g x) = Λ.L f - Λ.L g := by
  have h := Λ.add hf (BoxFn.smul (-1) hg)
  rw [Λ.smul (-1) hg] at h
  simpa [sub_eq_add_neg] using h

theorem mono (hf : BoxFn f) (hg : BoxFn g) (h : ∀ x, f x ≤ g x) : Λ.L f ≤ Λ.L g := by
  have := Λ.pos (hg.sub hf) fun x => sub_nonneg.mpr (h x)
  rwa [Λ.sub hg hf, sub_nonneg] at this

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ s, BoxFn (F i)) :
    Λ.L (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, Λ.L (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h := fun j (hj : j ∈ s) => hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi, Λ.add (hF i (by simp)) (BoxFn.sum s F h), ih h]

/-- Local sup-norm bound on arbitrary (not necessarily measurable) tests. -/
theorem abs_le (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (sf : ∀ x, R < |x| → f x = 0) : |Λ.L f| ≤ (2*R)*C := by
  have bf : BoxFn f := ⟨R,C,hR,hC,hf,sf⟩
  let d := boxInd (-R) R
  have bd := BoxFn.box (-R) R
  have H (x) : |f x| ≤ C*d x := by
    by_cases hx : x ∈ Icc (-R) R
    · simpa [d,boxInd,hx] using hf x
    · have hh : R < |x| := lt_of_not_ge fun h => hx (_root_.abs_le.mp h)
      simp [d,boxInd,hx,sf x hh]
  have hup := Λ.mono bf (BoxFn.smul C bd) fun x => (le_abs_self _).trans (H x)
  have hlo := Λ.mono (BoxFn.smul (-C) bd) bf fun x => by
    change -C*d x ≤ f x
    have := neg_abs_le (f x); linarith [H x]
  rw [Λ.smul _ bd, Λ.box (-R) R (by linarith)] at hup hlo
  exact _root_.abs_le.mpr ⟨by linarith, by linarith⟩

/-- Cauchy–Schwarz for the positive local functional. -/
theorem sq_mul_le (hf : BoxFn f) (hg : BoxFn g) :
    Λ.L (fun x => f x * g x) ^ 2 ≤ Λ.L (fun x => f x * f x) * Λ.L (fun x => g x * g x) := by
  let A := Λ.L (fun x => f x * f x)
  let B := Λ.L (fun x => f x * g x)
  let D := Λ.L (fun x => g x * g x)
  have h (t : ℝ) : 0 ≤ A*(t*t) + (2*B)*t + D := by
    have h₁ := BoxFn.smul (t*t) (hf.mul hf)
    have h₂ := BoxFn.smul (2*t) (hf.mul hg)
    have hh := Λ.pos ((h₁.add h₂).add (hg.mul hg)) (fun x => by nlinarith [sq_nonneg (t*f x + g x)])
    rw [Λ.add (h₁.add h₂) (hg.mul hg), Λ.add h₁ h₂, Λ.smul _ (hf.mul hf), Λ.smul _ (hf.mul hg)] at hh
    dsimp [A,B,D]; linarith
  have H := discrim_le_zero h
  dsimp [discrim,A,B,D] at H; nlinarith

/-- Outer integration is in `y`, inner integration in `x`, always in this order. -/
def L₂ (F : ℝ → ℝ → ℝ) : ℝ := Λ.L (fun y => Λ.L (fun x => F x y))

end LocalVolume
end HNSix
