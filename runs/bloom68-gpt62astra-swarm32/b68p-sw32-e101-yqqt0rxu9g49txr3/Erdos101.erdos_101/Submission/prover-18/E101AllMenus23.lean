import Submission.E101OrdinaryPack23
import Submission.FiberGauge24

/-! A single norm-pack extension serves every later finite menu. An index bears its
menu as part of its type, so restriction is literal evaluation, also on kernels and
after the projective action. No equality of independently chosen stationary laws is used. -/
noncomputable section
namespace Erdos101.PackModel
open NumberField Function MeasureTheory
open E101Minimal24 E101Kernel24 E101QuotChart24 E101Fiber24 E101Gauge24 E101FiberGauge24
open scoped E101Minimal24 MatrixGroups
open Erdos101.Ordinary29 Erdos101.PackBridge
variable {K : Type*} [Field K] [NumberField K]

def MenuIndex (K : Type*) [Field K] [NumberField K] :=
  (S : Finset (FinitePlace K)) × (InfinitePlace K ⊕ ↥S)

instance menuIndex_countable : Countable (MenuIndex K) := by
  let := countable_allPlaces K
  let : Countable (FinitePlace K) := (Sum.inr_injective (α := InfinitePlace K)).countable
  unfold MenuIndex
  infer_instance

def allMenuPlace (i : MenuIndex K) : AbsoluteValue K ℝ := placeValue i.2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restrictMenu (S : Finset (FinitePlace K)) (N : NormPack (allMenuPlace (K := K)) ι) :
    ChartFiber K ι S := fun p ↦ N ⟨S,p⟩

theorem restrictMenu_measurable (S : Finset (FinitePlace K)) :
    Measurable (restrictMenu (ι := ι) S) := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (⟨S,p⟩ : MenuIndex K)

theorem restrictMenu_cov (S : Finset (FinitePlace K)) (B : PGL(ι,K)) (N : NormPack allMenuPlace ι) :
    restrictMenu S (packAction allMenuPlace B N) = packAction (placeValue (S := S)) B (restrictMenu S N) := rfl

variable {X Y : Type*} [AddAction Site X] [MeasurableSpace Y] {d : ℕ}
variable {ν : ProbabilityMeasure Y} {S : Site → Y → Y} {M : Site → X → PGL(ι,K)}
    {loc : Y → X × Flat K ι d} {frame : Y → PGL(d,K)} {H : Y → Prop}
variable (E : Extension allMenuPlace ν S M loc frame H)

/-- Read any eventually chosen finite menu on the **same** strict measured state. -/
def Extension.menu (P : Finset (FinitePlace K)) (z : E.State) : ChartFiber K (Fin d) P :=
  restrictMenu P z.val.2

theorem Extension.measurable_menu (P : Finset (FinitePlace K)) : Measurable (E.menu P) :=
  (restrictMenu_measurable P).comp (measurable_snd.comp measurable_subtype_coe)

theorem Extension.menu_cov (P : Finset (FinitePlace K)) (g : Site) (z : E.State) :
    E.menu P (g +ᵥ z) = packAction (placeValue (S := P)) (rechartChange S M loc frame g z.val.1) (E.menu P z) := rfl

theorem Extension.menu_notMem_ker (P : Finset (FinitePlace K)) (z : E.State) {v : Fin d → K} (hv : v ≠ 0) :
    ∀ p, v ∉ E101Fiber24.ker (E.menu P z p) := fun p ↦ (E.positive z ⟨P,p⟩ v hv).ne'

end Erdos101.PackModel
