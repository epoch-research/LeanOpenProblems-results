import Submission.CollapsePattern
import Submission.GenericSnap

/-! Proper ordinary split coordinates in one pinned frame, before algebraic specialization. -/
namespace Erdos104.CoalescentFrame
open Filter Topology ComplexConjugate
noncomputable section

abbrev Pt := ℝ × ℝ
structure Split (F : Type*) where
  z : F
  w : F

def chord {F : Type*} [Ring F] (p q : Split F) := (p.z - q.z) * (p.w - q.w)

def toZ (p : Pt) : ℂ := ⟨p.1,p.2⟩
lemma toZ_injective : Function.Injective toZ := by intro a b h; exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

structure RealFamily {I J : Type*} (inc : I → J → Prop) where
  p : ℕ → I → Pt
  q : ℕ → J → Pt
  pi : ∀ t, Function.Injective (p t)
  qi : ∀ t, Function.Injective (q t)
  unit : ∀ t i j, inc i j → Collapse.circum (p t i) (q t j)
  collapse : Tendsto q atTop (𝓝 0)

/-- Applies before selecting any algebraic curve, even if no proper analytic germ has
been constructed. -/
theorem of_limit {N M : ℕ} {A : Collapse.Pattern N M} (h : Collapse.HasLimit A) :
    Nonempty (RealFamily (fun i j => i ∈ A.2 j)) := by
  obtain ⟨p,q,_,hp,hq,hu,_,hc,_⟩ := h
  exact ⟨⟨p,q,hp,hq,fun t i j h => hu t j i h,hc⟩⟩

namespace RealFamily
variable {I J I' J' : Type*} {inc : I → J → Prop}

def restrict (A : RealFamily inc) (r : I' ↪ I) (s : J' ↪ J) {inc' : I' → J' → Prop}
    (h : ∀ i j, inc' i j → inc (r i) (s j)) : RealFamily inc' where
  p t i := A.p t (r i)
  q t j := A.q t (s j)
  pi t := (A.pi t).comp r.injective
  qi t := (A.qi t).comp s.injective
  unit t i j e := A.unit t _ _ (h i j e)
  collapse := tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mp A.collapse (s j))

variable (A : RealFamily inc) (i₀ i₁ : I) (j₁ : J)

def absZ (t : ℕ) : I ⊕ J → ℂ := Sum.elim (fun i => toZ (A.p t i)) (fun j => toZ (A.q t j))

def spoke (t : ℕ) : ℂ := A.absZ t (.inl i₁) - A.absZ t (.inr j₁)

lemma conjugate_product (p q : Pt) : (toZ p - toZ q) * conj (toZ p - toZ q) =
    ((((p.1-q.1)^2 + (p.2-q.2)^2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [toZ, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

lemma spoke_unit (h : inc i₁ j₁) (t : ℕ) : A.spoke i₁ j₁ t * conj (A.spoke i₁ j₁ t) = 1 := by
  have H := conjugate_product (A.p t i₁) (A.q t j₁)
  rw [A.unit t i₁ j₁ h, Complex.ofReal_one] at H
  exact H

lemma spoke_ne (h : inc i₁ j₁) (t : ℕ) : A.spoke i₁ j₁ t ≠ 0 := by
  intro e; simpa [e] using A.spoke_unit i₁ j₁ h t

/-- Translation by a true site followed by rotation by the inverse true spoke. -/
def snap (t : ℕ) (l : I ⊕ J) : Split ℂ :=
  let a := A.absZ t l - A.absZ t (.inl i₀)
  let u := A.spoke i₁ j₁ t
  ⟨a/u,conj a*u⟩

lemma snap_real (h : inc i₁ j₁) (t : ℕ) (l : I⊕J) :
    (A.snap i₀ i₁ j₁ t l).w = conj (A.snap i₀ i₁ j₁ t l).z := by
  have hv := A.spoke_unit i₁ j₁ h t
  have hv' : conj (A.spoke i₁ j₁ t) ≠ 0 := right_ne_zero_of_mul_eq_one hv
  dsimp [snap]; rw [map_div₀, eq_div_iff hv', mul_assoc, hv, mul_one]

lemma snap_chord (h : inc i₁ j₁) (t : ℕ) (l m : I⊕J) :
    chord (A.snap i₀ i₁ j₁ t l) (A.snap i₀ i₁ j₁ t m) =
    (A.absZ t l - A.absZ t m) * conj (A.absZ t l - A.absZ t m) := by
  simp only [chord,snap,map_sub]; field_simp [A.spoke_ne i₁ j₁ h t]; ring

lemma snap_unit (h : inc i₁ j₁) (t : ℕ) {i j} (hij : inc i j) :
    chord (A.snap i₀ i₁ j₁ t (.inl i)) (A.snap i₀ i₁ j₁ t (.inr j)) = 1 := by
  rw [A.snap_chord i₀ i₁ j₁ h]; change _ = _
  exact (conjugate_product (A.p t i) (A.q t j)).trans <| congrArg Complex.ofReal (A.unit t i j hij)

@[simp] lemma pinned (t : ℕ) : A.snap i₀ i₁ j₁ t (.inl i₀) = ⟨0,0⟩ := by simp [snap]

lemma pinned_spoke (h : inc i₁ j₁) (t : ℕ) :
    (A.snap i₀ i₁ j₁ t (.inl i₁)).z - (A.snap i₀ i₁ j₁ t (.inr j₁)).z = 1 := by
  simp only [snap, ← sub_div]; apply (div_eq_iff (A.spoke_ne i₁ j₁ h t)).mpr; dsimp [spoke]; ring

lemma distinct_z (h : inc i₁ j₁) (t : ℕ) {l m : I ⊕ J} (hne : A.absZ t l ≠ A.absZ t m) :
    (A.snap i₀ i₁ j₁ t l).z ≠ (A.snap i₀ i₁ j₁ t m).z := by
  simpa [snap, div_left_inj' (A.spoke_ne i₁ j₁ h t)] using hne

lemma distinct_w (h : inc i₁ j₁) (t : ℕ) {l m : I ⊕ J} (hne : A.absZ t l ≠ A.absZ t m) :
    (A.snap i₀ i₁ j₁ t l).w ≠ (A.snap i₀ i₁ j₁ t m).w := by
  rw [snap_real A _ _ _ h,snap_real A _ _ _ h]; exact (starRingEnd ℂ).injective.ne (A.distinct_z _ _ _ h t hne)

lemma siteZ (t : ℕ) {i i' : I} (h : i ≠ i') : A.absZ t (.inl i) ≠ A.absZ t (.inl i') :=
  toZ_injective.ne ((A.pi t).ne h)
lemma centerZ (t : ℕ) {j j' : J} (h : j ≠ j') : A.absZ t (.inr j) ≠ A.absZ t (.inr j') :=
  toZ_injective.ne ((A.qi t).ne h)

/-- Every pair of distinct centers has a nonconstant chord even after anchoring. This uses
both properness (to avoid 0) and coalescence (to avoid any fixed nonzero complex number). -/
theorem chord_avoids (h : inc i₁ j₁) {j j' : J} (hj : j ≠ j') (a : ℂ) :
    ∀ᶠ t in atTop, chord (A.snap i₀ i₁ j₁ t (.inr j)) (A.snap i₀ i₁ j₁ t (.inr j')) ≠ a := by
  simp only [A.snap_chord i₀ i₁ j₁ h]
  by_cases ha : a = 0
  · subst a; apply Eventually.of_forall; intro t; have hu := sub_ne_zero.mpr (A.centerZ t hj)
    exact mul_ne_zero hu ((map_ne_zero _).mpr hu)
  · have H j : Tendsto (fun t => A.absZ t (.inr j)) atTop (𝓝 0) := by
      have hx : Continuous toZ := Complex.equivRealProdCLM.symm.continuous
      exact hx.continuousAt.tendsto.comp (tendsto_pi_nhds.mp A.collapse j)
    have Hd := (H j).sub (H j')
    have He := Hd.mul (Complex.continuous_conj.continuousAt.tendsto.comp Hd)
    simp only [sub_self,map_zero,mul_zero] at He
    exact He.eventually_ne (Ne.symm ha)

end RealFamily
end
end Erdos104.CoalescentFrame
