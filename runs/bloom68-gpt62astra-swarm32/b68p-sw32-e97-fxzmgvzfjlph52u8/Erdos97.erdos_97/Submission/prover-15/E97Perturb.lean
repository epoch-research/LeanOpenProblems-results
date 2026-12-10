import Mathlib

/-! Perturbing a parabolic incidence diagram. Each incidence is split off its site
by a small row-dependent amount. Rows are split one at a time, retaining all
strict support inequalities previously obtained. -/

namespace E97D
namespace Perturb
open Filter Set Topology

/-- Root near zero of `v² + 2bv + 2t = 0`. -/
noncomputable def vroot (b t : ℝ) : ℝ := b * (Real.sqrt (1 - 2*t/b^2) - 1)

@[simp] theorem vroot_zero (b : ℝ) : vroot b 0 = 0 := by simp [vroot]

theorem cont_vroot (b : ℝ) : Continuous (vroot b) := by unfold vroot; fun_prop

theorem good_vroot {b : ℝ} (hb : b ≠ 0) : ∀ᶠ t in 𝓝[>] (0:ℝ),
    vroot b t^2 + 2*b*vroot b t + 2*t = 0 ∧ vroot b t ≠ 0 ∧ vroot b t + b ≠ 0 := by
  have hpos : (0:ℝ) < b^2/2 := by positivity
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b^2/2 :=
    (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hct : ContinuousAt (fun t : ℝ => vroot b t + b) 0 :=
    ((cont_vroot b).add continuous_const).continuousAt
  have h3 : ∀ᶠ t in 𝓝[>] (0:ℝ), vroot b t + b ≠ 0 :=
    (hct.eventually_ne (by simpa)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2, h3] with t ht ht' hbn
  have hp : 0 < b^2 := sq_pos_of_ne_zero hb
  have he : 0 ≤ 1 - 2*t/b^2 := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hsq := Real.sq_sqrt he
  have hval : b^2 * (Real.sqrt (1 - 2*t/b^2))^2 = b^2 - 2*t := by
    rw [hsq]
    field_simp [hb]
  have hpoly : vroot b t^2 + 2*b*vroot b t + 2*t = 0 := by
    dsimp [vroot]
    nlinarith only [hval]
  refine ⟨hpoly, ?_, hbn⟩
  intro hv
  rw [hv] at hpoly
  linarith

variable {I J : Type*}

/-- Abscissas of anchors and split sites; `b` is the child/anchor map. -/
def abscissa (X : I → ℝ) (b : J → I) (v : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim X (fun e => X (b e) + v e)

/-- Heights lie on a downward parabola based at each anchor. -/
def height (U : I → ℝ) (β : ℝ) (b : J → I) (v : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim U (fun e => U (b e) - β * v e^2)

/-- Being strictly exposed in either direction in the quadratic limit. -/
def gap (x h x' h' : ℝ) : Prop := |h-h'| < (x-x')^2/2

theorem gap_comm {x h x' h' : ℝ} : gap x h x' h' ↔ gap x' h' x h := by
  simp only [gap, abs_sub_comm h' h, sub_sq_comm x' x]

theorem gap_anchor (x h : ℝ) {β v : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1/2) (hv : v ≠ 0) :
    gap (x+v) (h-β*v^2) x h := by
  simp only [gap, sub_right_comm (a := h), sub_self, zero_sub, abs_neg,
    abs_mul, abs_of_nonneg hβ, abs_sq, add_sub_cancel_left]
  nlinarith only [mul_lt_mul_of_pos_right hβ' (sq_pos_of_ne_zero hv)]

private def active (p : J → I) (s : Finset I) : I ⊕ J → Prop :=
  Sum.elim (fun _ => True) (fun e => p e ∈ s)

private def base [DecidableEq I] (p b : J → I) (i : I) : I ⊕ J → I ⊕ J :=
  Sum.elim Sum.inl (fun e => if p e = i then Sum.inl (b e) else Sum.inr e)

/-- General finite perturbation theorem. `p` is the row of an incidence and `b`
its base anchor. Distinct incidences in one row must have distinct anchors.
Given strict pairwise exposure of the unsplit anchors, row perturbations `δ`
and displacements `v` exist which simultaneously satisfy the exact quadratic
row equations and strict pairwise exposure of *all* individual sites. -/
theorem split_exists [Fintype I] [Finite J] (p b : J → I) (κ : J → ℝ)
    (hκ : ∀ e, κ e ≠ 0)
    (huniq : ∀ e f, p e = p f → b e = b f → e = f)
    (X U : I → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1/2)
    (hinit : ∀ i k, i ≠ k → gap (X i) (U i) (X k) (U k)) :
    ∃ (δ : I → ℝ) (v : J → ℝ),
      (∀ e, v e ^ 2 + 2 * κ e * v e + 2 * δ (p e) = 0 ∧ v e + κ e ≠ 0) ∧
      (∀ u w : I ⊕ J, u ≠ w → gap (abscissa X b v u) (height U β b v u)
        (abscissa X b v w) (height U β b v w)) := by
  classical
  let Good (s : Finset I) : Prop := ∃ (δ : I → ℝ) (v : J → ℝ),
      (∀ e, p e ∈ s → v e^2 + 2*κ e *v e + 2*δ (p e) = 0 ∧ v e + κ e ≠ 0) ∧
      ∀ u w : I ⊕ J, active p s u → active p s w → u ≠ w →
        gap (abscissa X b v u) (height U β b v u) (abscissa X b v w) (height U β b v w)
  have main : ∀ s : Finset I, Good s := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, 0, by simp, ?_⟩
      rintro (i|e) (j|f) hi hj hij
      · exact hinit i j (fun he => hij (congrArg Sum.inl he))
      all_goals simp [active] at *
    | @insert i s hi ih =>
      obtain ⟨δ, v, hv, hs⟩ := ih
      let D (t : ℝ) (k : I) := if k = i then t else δ k
      let V (t : ℝ) (e : J) := if p e = i then vroot (κ e) t else v e
      let xx (t : ℝ) := abscissa X b (V t)
      let hh (t : ℝ) := height U β b (V t)
      have hcV (e : J) : Continuous (fun t => V t e) := by
        by_cases he : p e = i
        · simpa [V,he] using cont_vroot (κ e)
        · simp [V,he,continuous_const]
      have hcx (u : I ⊕ J) : Continuous (fun t => xx t u) := by
        cases u with
        | inl j => exact continuous_const
        | inr e => exact continuous_const.add (hcV e)
      have hch (u : I ⊕ J) : Continuous (fun t => hh t u) := by
        cases u with
        | inl j => exact continuous_const
        | inr e => exact continuous_const.sub (continuous_const.mul ((hcV e).pow 2))
      have active_base (u : I ⊕ J) (hu : active p (insert i s) u) :
          active p s (base p b i u) := by
        cases u with
        | inl j => trivial
        | inr e =>
          change p e ∈ insert i s at hu
          rcases Finset.mem_insert.mp hu with h|h
          · simp [base, h, active]
          · have hne : p e ≠ i := fun h' => hi (h' ▸ h)
            simpa [base,hne,active] using h
      have base_x (u : I ⊕ J) : xx 0 u = abscissa X b v (base p b i u) := by
        cases u with
        | inl j => rfl
        | inr e => by_cases h : p e = i <;> simp [xx, V, base, abscissa, h]
      have base_h (u : I ⊕ J) : hh 0 u = height U β b v (base p b i u) := by
        cases u with
        | inl j => rfl
        | inr e => by_cases h : p e = i <;> simp [hh, V, base, height, h]
      have hev (e : J) (he : p e = i) : ∀ᶠ t in 𝓝[>] (0:ℝ), V t e ≠ 0 := by
        filter_upwards [good_vroot (hκ e)] with t ht
        simpa [V,he] using ht.2.1
      have new_anchor (e : J) (he : p e = i) : ∀ᶠ t in 𝓝[>] (0:ℝ),
          gap (xx t (.inr e)) (hh t (.inr e)) (xx t (.inl (b e))) (hh t (.inl (b e))) := by
        filter_upwards [hev e he] with t hne
        exact gap_anchor _ _ hβ hβ' hne
      have pairs (u w : I ⊕ J) (hu : active p (insert i s) u) (hw : active p (insert i s) w) (huw : u ≠ w) :
          ∀ᶠ t in 𝓝[>] (0:ℝ), gap (xx t u) (hh t u) (xx t w) (hh t w) := by
        by_cases hB : base p b i u = base p b i w
        · cases u with
          | inl j =>
            cases w with
            | inl l => exact False.elim (huw hB)
            | inr f =>
              by_cases hf : p f = i <;> simp [base,hf] at hB
              subst j
              filter_upwards [new_anchor f hf] with t ht using gap_comm.mp ht
          | inr e =>
            cases w with
            | inl l =>
              by_cases he : p e = i <;> simp [base,he] at hB
              subst l
              exact new_anchor e he
            | inr f =>
              by_cases he : p e = i <;> by_cases hf : p f = i <;> simp [base,he,hf] at hB
              · exact False.elim (huw (congrArg Sum.inr (huniq _ _ (he.trans hf.symm) hB)))
              · exact False.elim (huw (congrArg Sum.inr hB))
        · have hy := hs _ _ (active_base u hu) (active_base w hw) hB
          rw [← base_x, ← base_h, ← base_x, ← base_h] at hy
          exact (ContinuousAt.eventually_lt (((hch u).sub (hch w)).abs.continuousAt)
            ((((hcx u).sub (hcx w)).pow 2).div_const 2).continuousAt hy).filter_mono nhdsWithin_le_nhds
      have allpairs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u w : I ⊕ J,
          active p (insert i s) u → active p (insert i s) w → u ≠ w →
          gap (xx t u) (hh t u) (xx t w) (hh t w) := by
        apply eventually_all.mpr
        intro u
        apply eventually_all.mpr
        intro w
        by_cases hu : active p (insert i s) u <;> by_cases hw : active p (insert i s) w <;>
          by_cases huw : u ≠ w <;> simp [hu,hw,huw,pairs]
      have alle : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e, p e ∈ insert i s →
          V t e^2 + 2*κ e*V t e+2*D t (p e)=0 ∧ V t e + κ e ≠ 0 := by
        apply eventually_all.mpr
        intro e
        by_cases he : p e = i
        · filter_upwards [good_vroot (hκ e)] with t ht
          simp only [V,D,if_pos he,he,Finset.mem_insert_self,true_implies,↓reduceIte]
          exact ⟨ht.1,ht.2.2⟩
        · exact Eventually.of_forall (fun t ht => by
            simpa [V,D,he] using hv e ((Finset.mem_insert.mp ht).resolve_left he))
      obtain ⟨t,h1,h2⟩ := (alle.and allpairs).exists
      exact ⟨D t, V t, h1,h2⟩
  obtain ⟨δ,v,h1,h2⟩ := main Finset.univ
  have hu (u : I ⊕ J) : active p Finset.univ u := by cases u <;> simp [active]
  exact ⟨δ,v, fun e => h1 e (Finset.mem_univ _), fun u w => h2 u w (hu u) (hu w)⟩

end Perturb
end E97D
