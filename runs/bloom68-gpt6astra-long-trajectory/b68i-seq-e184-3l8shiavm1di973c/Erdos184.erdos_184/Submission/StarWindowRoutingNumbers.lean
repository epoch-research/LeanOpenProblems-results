import Submission.StarWindowRoutingData
import Submission.StarWindowLocalNumbers

/-! # Exact generic S* and fixed-cutoff numerical adapters -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting
open StarWindowCutoff

/-- The generic local audited cap. -/
def kStar (N d : ℝ) : ℕ := ⌈32 * N / d⌉₊

/-- Generic local numbers: no particular global scale regime is needed,
provided BOTH actual reservoir gates and the full taboo inequality hold. -/
theorem canonicalNumbers {N d gamma g : ℝ} (hgates : StarWindowReservoir.Gates N g)
    (hdegree : g ≤ d / 2) (hgap : g ≤ gamma / 2)
    (htaboo : (kStar N d : ℝ) * (ell N g d + 1) ≤ g / 32768) :
    Numbers N d gamma g (kStar N d) :=
  ⟨hgates,hdegree,hgap,Nat.le_ceil _,htaboo⟩

lemma ell_cutoff (S : ScaleData) : ell S.N S.g S.dStar = S.ell := by
  unfold ell StarWindowMixing.windowTime ScaleData.ell ScaleData.mixArgument
  norm_num

lemma kStar_cutoff (S : ScaleData) : kStar S.N S.dStar = S.kStar := by
  unfold kStar ScaleData.kStar ScaleData.dStar
  congr 1
  ring

/-- The complete Cutoff owner's gates discharge every local numeric premise,
including the NEW xi/4 reservoir M6 gate. -/
theorem numbers_of_cutoff {S : ScaleData} (h : StarWindowCutoff.Gates S) :
    Numbers S.N S.dStar S.lambdaStar S.g S.kStar where
  reservoir := StarWindowLocal.reservoirGates h
  degree := h.local_gap.trans (min_le_right _ _)
  gap := h.local_gap.trans (min_le_left _ _)
  cap := by
    rw [← kStar_cutoff S]
    exact Nat.le_ceil _
  taboo := by
    rw [ell_cutoff]
    simpa only [show (2 ^ 15 : ℝ) = 32768 by norm_num] using h.taboo

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R J : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel J.Adj]

/-- The generic reference envelope is exactly the existing whole-palette bill. -/
lemma edgeRate_cutoff (S : ScaleData) (T : Finset V) (a b : V) :
    edgeRate R T S.N S.dStar S.g S.kStar a b =
      StarWindowSweep.endpointTariff R T (StarWindowLocal.bridgeBulk S) a b := by
  unfold edgeRate
  rw [ell_cutoff]
  congr 1
  unfold StarWindowLocal.bridgeBulk
  ring

/-- A convenient cutoff specialization with only the actual local graph,
mask, column and committed-energy facts remaining for preprocessing. -/
theorem localData_of_cutoff {S : ScaleData} (hgates : StarWindowCutoff.Gates S)
    (T D : Finset V) (hconn : R.Connected) (horder : (Fintype.card V : ℝ) ≤ S.N)
    (hminimum : ∀ v, S.dStar ≤ (R.degree v : ℝ)) (hgap : StarWindow.HasGap R S.lambdaStar)
    (hdisjoint : Disjoint T D)
    (hrow : ∀ v, StarWindow.maskDegree R (T ∪ D) v ≤ (1 / 64 : ℝ) * (R.degree v : ℝ))
    (hmask : ∀ f, StarWindow.smoothedMask R (T ∪ D) f ≤ (1 / 64 : ℝ) * StarWindow.energy R f)
    (hcolumn : ∀ u, terminalColumn R T u ≤ (1 / 256 : ℝ))
    (hcommitted : ∀ f, StarWindow.energy J f ≤ (1 / 8 : ℝ) * StarWindow.energy R f) :
    LocalData R J T D S.N S.dStar S.lambdaStar S.g S.kStar :=
  ⟨numbers_of_cutoff hgates,hconn,horder,hminimum,hgap,hdisjoint,hrow,hmask,hcolumn,hcommitted⟩
end StarWindowRouting
