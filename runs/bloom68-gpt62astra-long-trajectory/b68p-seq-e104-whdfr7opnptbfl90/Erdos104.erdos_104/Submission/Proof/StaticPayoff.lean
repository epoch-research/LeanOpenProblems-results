import Submission.Proof.StaticPayoffOrdinary
import Submission.Proof.StaticPayoffChartAssigned
import Submission.Proof.StaticPayoffPoolChart
import Submission.Proof.StaticPayoffCount

/-! # Static Seven and its physical payoffs

* `static_seven`, `few_bad`, `rational_core`: absolute price at the given
  physical table and at each induced table's own scale.
* `poor_carriers`, `ordinary_sparse`: two arbitrary real walls, free third pin.
* `label_power`, `pool_power`, `pool_chart_count`, `chart_assigned_small`:
  auxiliary alphabets in either assignment direction, charged on actual sites.
* `first_jet_blocks`, `first_jet_power`, `captured_power`, `captured_density`:
  nonstationary site pairs suffice. `degree_thresholds` allows changing the
  wall degrees after choosing the local parameter.
-/
namespace StaticPayoff
noncomputable section
open Finset MateGate Audit104.VelocityReflect
open scoped Classical ComplexConjugate
variable {T : MesoPack.Table}

/-- A convenient adapter when the three genuine bars were verified in the
pivot/left/right ordering rather than in the numerical table's wire order. -/
def Jet.ofLayout (M : Layout T) (v u : ℂ → ℂ) (hn : RadialNe u T.sites) (bars : ∀ z ∈ T.sites,
    Bar z (u z) (M.pivot z) (v (M.pivot z)) ∧ Bar z (u z) (M.left z) (v (M.left z)) ∧ Bar z (u z) (M.right z) (v (M.right z))) : Jet T where
  pinVel := v
  siteVel := u
  radial := hn
  tangent z hz i := by
    have mem : T.w z i ∈ T.key z := mem_image_of_mem _ (mem_univ i)
    rw [M.key_eq z hz,mem_insert,mem_insert,mem_singleton] at mem
    rcases mem with e|e|e <;> rw [e]
    · exact (bars z hz).1.2
    · exact (bars z hz).2.1.2
    · exact (bars z hz).2.2.2

/-- Unbundled relative estimate on the original doubly filtered sites. There
is no extra agreement condition between the auxiliary `v,u` away from bars. -/
theorem density_of_bars {D : ℕ} (M : Layout T) (hn : 0<T.pins.card) (v u : ℂ → ℂ) (moving : RadialNe u T.sites)
    (bars : ∀ z ∈ T.sites, Bar z (u z) (M.pivot z) (v (M.pivot z)) ∧ Bar z (u z) (M.left z) (v (M.left z)) ∧
      Bar z (u z) (M.right z) (v (M.right z))) (F G : Input) (hF : F ≠ 0) (hG : G ≠ 0) (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D) :
    ((T.sites.filter (fun z ↦ MvPolynomial.eval ![M.left z,v (M.left z)] F=0 ∧
      MvPolynomial.eval ![M.right z,v (M.right z)] G=0)).card:ℝ)/(T.pins.card:ℝ)^2 ≤
      ((degreeConstant*(D+1)^degreeExponent:ℕ):ℝ)*(T.pins.card:ℝ)^(-sigma) :=
  captured_density M (Jet.ofLayout M v u moving bars) hn F G hF hG df dg

end
end StaticPayoff
