import Submission.AngularFieldRank
import Submission.PlaneCurveTests
import Submission.PlaneCISelectors
import Submission.RadialForms

/-! # From the endpoint cone cap at a good pin to plane direction selectors

The input cap can count arbitrary tagged endpoints in an extension field. The
resulting tests have coefficients in the ground field and distinguish values of
its affine direction chart. No endpoint-to-direction injectivity is needed.
-/

noncomputable section
open MvPolynomial Finset
open scoped Classical

namespace Erdos1083.PlaneRadialMarginal
open AngularFieldRank RadialForms

variable {K L α ι : Type*} [Field K] [Field L]

/-- Every value in a finite plane set satisfying the curve cap can be singled out
in degree `16*(B+1)`, uniformly over the ground field. -/
theorem marginal_on_plane (Y : Finset (Fin 2 → K)) (B : ℕ)
    (hc : ∀ p : MvPolynomial (Fin 2) K, p ≠ 0 →
      (Y.filter fun z => eval z p = 0).card ≤ B*p.totalDegree)
    (x : ι → Fin 2 → K) (hx : ∀ i, x i ∈ Y) : Marginal x (16*(B+1)) := by
  obtain ⟨f,g,hf,_,hD,hE,hfg,hcop⟩ := PlaneCurveTests.exists_complete_intersection Y B hc
  intro i
  obtain ⟨F,hdeg,h1,h0⟩ := PlaneCISelectors.exists_selector f g hf hcop hD hE
    (hfg _ (hx i)).1 (hfg _ (hx i)).2
  exact ⟨F,by omega,h1,fun j => h0 _ (hfg _ (hx j)).1 (hfg _ (hx j)).2⟩

/-- Exact denominator-open incidence predicate returned by `RadialForms` (and
by `RadialLine.finite_radial` on a cloud of coordinate points). -/
def Cap (P : Finset α) (u : α → Fin 3 → L) (B : ℕ) : Prop :=
  ∀ p : MvPolynomial (Fin 2) L, p ≠ 0 →
    (P.filter fun x => u x 0 ≠ 0 ∧ eval (affineDir (u x)) p = 0).card ≤ B*p.totalDegree

theorem affineDir_map {d : ℕ} (ρ : K →+* L) (x : Fin (d+1) → K) :
    affineDir (ρ ∘ x) = ρ ∘ affineDir x := by
  ext j
  exact (map_div₀ ρ _ _).symm

/-- Exact real (in general, base-field) selectors on an arbitrary family of
open directions found in the capped endpoint list. Repeated endpoints are fine
and the family being tested need not itself be finite. -/
theorem marginal_of_embedded (ρ : K →+* L) {P : Finset α} {u : α → Fin 3 → L}
    {B : ℕ} (hc : Cap P u B) (x : ι → Fin 2 → K)
    (hx : ∀ i, ∃ a ∈ P, u a 0 ≠ 0 ∧ affineDir (u a) = ρ ∘ x i) :
    Marginal x (16*(B+1)) := by
  classical
  let v (a : α) : Fin 2 → K := Function.invFun ρ ∘ affineDir (u a)
  let A := P.filter fun a => u a 0 ≠ 0 ∧ affineDir (u a) = ρ ∘ v a
  let Y := A.image v
  apply marginal_on_plane Y B ?_ x ?_
  · intro p hp
    let g := map ρ p
    have hg : g ≠ 0 := fun h => hp (map_injective ρ ρ.injective (h.trans (map_zero _).symm))
    let F := P.filter fun a => u a 0 ≠ 0 ∧ eval (affineDir (u a)) g = 0
    calc
      _ ≤ (F.image v).card := by
        apply card_le_card
        intro z hz
        obtain ⟨hzY,hzP⟩ := mem_filter.mp hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hzY
        obtain ⟨haP,ha0,haρ⟩ := mem_filter.mp ha
        refine mem_image.mpr ⟨a, mem_filter.mpr ⟨haP,ha0,?_⟩, rfl⟩
        rw [haρ, ← map_eval, hzP, map_zero]
      _ ≤ F.card := card_image_le
      _ ≤ B*g.totalDegree := hc g hg
      _ ≤ B*p.totalDegree := Nat.mul_le_mul_left _ (ProjectiveTransport.totalDegree_map_le ρ p)
  · intro i
    obtain ⟨a,ha,ha0,haρ⟩ := hx i
    have hv : v a = x i := by
      ext j
      exact (congrArg (Function.invFun ρ) (congrFun haρ j)).trans (Function.leftInverse_invFun ρ.injective _)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,ha0,hv.symm ▸ haρ⟩,hv⟩

/-- Input with the original homogeneous vectors rather than their ratios. -/
theorem marginal_of_displacements (ρ : K →+* L) {P : Finset α} {u : α → Fin 3 → L}
    {B : ℕ} (hc : Cap P u B) (x : ι → Fin 3 → K) (hopen : ∀ i, x i 0 ≠ 0)
    (hx : ∀ i, ∃ a ∈ P, u a = ρ ∘ x i) :
    Marginal (fun i => affineDir (x i)) (16*(B+1)) := by
  apply marginal_of_embedded ρ hc
  intro i
  obtain ⟨a,ha,hu⟩ := hx i
  refine ⟨a,ha,by rw [hu]; exact (map_ne_zero ρ).mpr (hopen i),?_⟩
  rw [hu,affineDir_map]

end Erdos1083.PlaneRadialMarginal
