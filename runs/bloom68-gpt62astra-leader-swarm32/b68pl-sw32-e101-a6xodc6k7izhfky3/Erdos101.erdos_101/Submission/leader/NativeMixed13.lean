import Submission.NativeTrace13
import Submission.Mixed29.Upper


namespace Erdos101.NativeTrace13
open Finset Matrix Mixed29
open scoped Classical
universe v j u


theorem finite_residual (ht:TightUpper) (ha:NoBalanced) (s:ℕ) :
    ∃ N, ∀ {K:Type u} {Γ:Type v} {J:Type j} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
      [Fintype J] [DecidableEq J] [Nonempty J] (v:Valuation K Γ) [CharZero (IsLocalRing.ResidueField v.integer)],
      ∀ (M:Matrix J J K), IsUnit M → ∀ w:J→IsLocalRing.ResidueField v.integer, w≠0 →
        FinTest (fun x:J→K=>decide (w ⬝ᵥ LocalGauge26.reduced v (M *ᵥ x)=0)) N s := by
  classical
  obtain ⟨N,U⟩ := Mixed29.sparse.{u,v,j} ht ha s
  refine ⟨N,?_⟩
  intro K Γ J _ _ _ _ _ _ v _ M hM w hw n l p q tr z hn hi hc hl nz
  have h := U univ p q tr z (by simpa) hi hc (fun a _=>hl a) nz v M hM w hw
  simpa only [Fintype.card_fin,mixed] using h

end Erdos101.NativeTrace13

namespace Erdos101.LiftData12.Stages
open NativeTrace13 FourLift CurveChange13 Filter Finset Matrix TauCeti Mixed29
open scoped Classical
universe u
variable {E L:Type*} [Field E] [CharZero E] {p:L→Fin 3→E} {κ ρ:ℕ→Type*}
  [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] [∀n,DecidableEq (κ n)] [∀n,DecidableEq (ρ n)]
  {D:LiftData12 p κ ρ} {e:E→+*ℝ} {T:Test e} (R:Stages D T)


theorem residual_eventually [Nonempty L] (ht:TightUpper) (ha:NoBalanced) (s:ℕ) :
    ∀ᶠ j in atTop, ∀ {J:Type u} [Fintype J] [DecidableEq J] [Nonempty J],
      ∀ (A:(R.core j).H.Space≃ₗ[T.F](J→T.F)) (σ:(R.core j).V→T.Fˣ)
      (P:Place T.k T.F) (M:Matrix J J T.F), IsUnit M →
      ∀ w:J→IsLocalRing.ResidueField P.valuation.integer, w≠0 →
      s*(mixed univ (fun i a=>(R.core j).point a i) (fun a=>decide
        (w ⬝ᵥ LocalGauge26.reduced P.valuation (M *ᵥ R.raw j A σ a)=0))).card ≤
        (Fintype.card (R.core j).V)^2 := by
  obtain ⟨N,H⟩ := finite_residual.{0,u,0} ht ha s
  filter_upwards [R.size_tends.eventually_ge_atTop N] with j hj
  intro J _ _ _ A σ P M hM w hw
  let _ : CharZero (IsLocalRing.ResidueField P.valuation.integer) := by
    change CharZero P.ResidueField
    exact (RingHom.charZero_iff (algebraMap T.k P.ResidueField).injective).mp inferInstance
  exact R.native_mask j hj A σ _ (H P.valuation M hM w hw)

end Erdos101.LiftData12.Stages


