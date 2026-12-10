import Submission.RowField
import Submission.GainRectangle

/-! # Varying-field height data produce ordinary differential-record pairs

Only the original field of each row carries a height. We adjoin algebraic closures
after taking the ultraproduct and forming the relatively closed height cut.
-/

open Filter
namespace Erdos104.RowField
variable {I : Type*} (U : Ultrafilter I) {K : I → Type*} [∀ i, Field (K i)]

abbrev Ext (U : Ultrafilter I) (K : I → Type*) [∀ i, Field (K i)] := AlgebraicClosure (Ring U K)

/-- Lift entire coordinate arrays to the common ambient field. -/
noncomputable abbrev lift : (∀ i,K i) →+* Ext U K :=
  (algebraMap (Ring U K) (Ext U K)).comp (mk U)

lemma lift_eq {x y : ∀ i,K i} : lift U x = lift U y ↔ ∀ᶠ i in U, x i = y i := by
  unfold lift
  exact (algebraMap (Ring U K) (Ext U K)).injective.eq_iff.trans (mk_eq U)

lemma lift_inv (x : ∀ i,K i) : lift U x⁻¹ = (lift U x)⁻¹ := by
  simp only [lift,RingHom.comp_apply,mk_inv,map_inv₀]

lemma lift_div (x y : ∀ i,K i) : lift U (x / y) = lift U x / lift U y := by
  simp only [div_eq_mul_inv,map_mul,lift_inv]

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  (h : ∀ i, K i → G) (rh : ∀ i, HeightCut.Rules (h i))
  (H : I → G) (hH : ∀ᶠ i in U, 0 ≤ H i)

/-- Algebraic closure of the low-height field in the enlarged ambient field. -/
noncomputable abbrev base := algebraicClosure (small U h rh H hH) (Ext U K)

theorem algebraicClosure_closed (F E : Type*) [Field F] [Field E] [Algebra F E] [IsAlgClosed E] :
    IsAlgClosed (algebraicClosure F E) :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff (algebraicClosure F E) E).mp
    (algebraicClosure.algebraicClosure_eq_bot F E)

instance base_closed : IsAlgClosed (base U h rh H hH) :=
  algebraicClosure_closed (small U h rh H hH) (Ext U K)

lemma low_lift {x : ∀ i,K i} (hx : ∀ n : ℕ, ∀ᶠ i in U, n • h i (x i) ≤ H i) :
    lift U x ∈ base U h rh H hH := by
  let S := small U h rh H hH
  let t : S := ⟨mk U x, (mem_small_mk U h rh H hH x).mpr hx⟩
  exact IntermediateField.algebraMap_mem _ t

lemma high_lift {x : ∀ i,K i} (n : ℕ) (hx : ∀ᶠ i in U, H i < n • h i (x i)) :
    lift U x ∉ base U h rh H hH := by
  intro hm
  have ha := mem_algebraicClosure_iff.mp hm
  exact high_trans U h rh H hH x n hx <| (isAlgebraic_algebraMap_iff
    (R:=small U h rh H hH) (algebraMap (Ring U K) (Ext U K)).injective).mp ha

open GainDerivative

/-- An orientated actual marked pair with a high chord and negligible-height residual
gain becomes an exact `Good` mark in the ordinary pair of fields. Both limits can have
arbitrarily large transcendence degree. -/
theorem good (p q : Site (∀ i,K i)) (t : ∀ i,K i) (n : ℕ)
    (hp : ∀ᶠ i in U, p.g i ≠ 0) (hq : ∀ᶠ i in U, q.g i ≠ 0) (ht : ∀ᶠ i in U, t i ≠ 0)
    (low : ∀ m : ℕ, ∀ᶠ i in U, m • h i (t i) ≤ H i)
    (high : ∀ᶠ i in U, H i < n • h i ((p.z i-q.z i)*(p.w i-q.w i)))
    (he : ∀ᶠ i in U, let u := p.g i/q.g i * t i
          (p.z i-q.z i)*(p.w i-q.w i)=2-u-u⁻¹) :
    Good (base U h rh H hH) (p.map (lift U)) (q.map (lift U)) := by
  let S := base U h rh H hH
  let s : S := ⟨lift U t,low_lift U h rh H hH low⟩
  let d := (p.z-q.z)*(p.w-q.w)
  have det : (lift U p.z - lift U q.z) * (lift U p.w - lift U q.w) = lift U d := by
    simp [d]
  have ne (g : ∀ i,K i) (hg : ∀ᶠ i in U, g i ≠ 0) : lift U g ≠ 0 := by
    rw [← (lift U).map_zero,ne_eq,lift_eq]
    intro ha
    obtain ⟨i,hi,hi'⟩ := (ha.and hg).exists
    exact hi' hi
  refine ⟨ne _ hp,ne _ hq,?_,s,?_,?_⟩
  · intro c hc
    apply high_lift U h rh H hH (x:=d) n high
    exact (hc.trans det) ▸ c.prop
  · exact fun hs ↦ ne t ht (congrArg (fun a : S ↦ (a : Ext U K)) hs)
  · let u := p.g/q.g*t
    have h0 : lift U d = lift U (2-u-u⁻¹) := (lift_eq U).mpr he
    change (lift U p.z - lift U q.z)*(lift U p.w - lift U q.w) = 2-(lift U p.g/lift U q.g*lift U t)-(lift U p.g/lift U q.g*lift U t)⁻¹
    simpa only [det,u,map_sub,map_mul,lift_inv,lift_div,map_ofNat] using h0

end Erdos104.RowField
