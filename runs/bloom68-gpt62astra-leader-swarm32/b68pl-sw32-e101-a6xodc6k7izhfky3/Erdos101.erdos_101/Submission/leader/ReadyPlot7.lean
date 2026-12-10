import Submission.Prepared21
import Submission.RetainedPlot14

/-! The full (precomponent) plot of a fixed `Pointer.Ready` sample. The web and
its labels are unchanged. We only reindex its retained events by their ranks;
no choice of a default point, label, or retained event is needed. -/
namespace Erdos101.Seed.Ordinal
open Function MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : Pointer Ω (Fin 4) μ} {ω : Ω} {K : Set Ω} {E : Type*} {Row : Fin 4 → Type*}

namespace OrbitBase
variable (O : OrbitBase P ω E Row) (hKh : K ⊆ P.hot)
local notation "M" => Pointer.orbitFrame O
local notation "old" => fun z : Rank => P.shift z ω ∈ K

/-- `O.site` is a bijection from the original events retained by `K` to
all ranks retained by that very same `K`, including in empty samples. -/
def rankEquiv : ↥((M).mask K) ≃ Subtype old :=
  Equiv.ofBijective (fun e => ⟨O.site e.val, e.property⟩) ⟨
    fun _ _ h => Subtype.ext (O.inj (congrArg Subtype.val h)), by
      intro z
      obtain ⟨e, he⟩ := O.covers z.val (hKh z.property)
      have hk : P.shift (O.site e) ω ∈ K := by rw [he]; exact z.property
      exact ⟨⟨e, hk⟩, Subtype.ext he⟩⟩

@[simp] lemma rankEquiv_val (e : (M).mask K) : (O.rankEquiv hKh e).val = O.site e.val := rfl

@[simp] lemma site_rankEquiv_symm (z : Subtype old) :
    O.site ((O.rankEquiv hKh).symm z).val = z.val :=
  congrArg Subtype.val ((O.rankEquiv hKh).apply_symm_apply z)

/-- Equality test for any external coding of the four slots. The right-hand
side uses the original role and the original decoder's row at the unique event;
it is not equality in a newly constructed quotient. -/
abbrev CodesPoints {X : Type*} (pt : Retained14.Slot old → X) : Prop :=
  ∀ z w i j, pt (z,i) = pt (w,j) ↔
    Sigma.mk i (O.row i ((O.rankEquiv hKh).symm z).val) =
    Sigma.mk j (O.row j ((O.rankEquiv hKh).symm w).val)

/-- Same compatibility, but with event-indexed `occurs`; in particular there
are no choices of representatives to align between the Plot and Telescope APIs. -/
theorem codesPoints_iff_occurs {X : Type*} (pt : Retained14.Slot old → X) :
    O.CodesPoints hKh pt ↔ ∀ (e f : (M).mask K) (i j : Fin 4),
      (M).occurs (e,i) = (M).occurs (f,j) ↔
      pt (O.rankEquiv hKh e,i) = pt (O.rankEquiv hKh f,j) := by
  constructor
  · intro h e f i j
    apply ((M).occurs_same (e,i) (f,j)).trans
    change Sigma.mk i (O.row i e.val) = Sigma.mk j (O.row j f.val) ↔ _
    simpa only [Equiv.symm_apply_apply] using (h (O.rankEquiv hKh e) (O.rankEquiv hKh f) i j).symm
  · intro h z w i j
    let q := O.rankEquiv hKh
    have hh := (h (q.symm z) (q.symm w) i j).symm.trans ((M).occurs_same _ _)
    change pt (z,i) = pt (w,j) ↔ (M).name (q.symm z).val i = (M).name (q.symm w).val j
    simpa only [q, Equiv.apply_symm_apply] using hh
end OrbitBase

namespace Pointer.Ready
variable {U : P.Cut K} {O : OrbitBase P ω E Row} (R : P.Ready U O) (hKh : K ⊆ P.hot)
local notation "M" => orbitFrame O
local notation "old" => fun z : Rank => P.shift z ω ∈ K
local notation "Ev" => Subtype (Frame.mask (orbitFrame O) K)
local notation "Lab" => Subtype (Web.Retained (Frame.web (orbitFrame O)) (Frame.mask (orbitFrame O) K))
local notation "q" => O.rankEquiv hKh
variable {X : Type*} (pt : Retained14.Slot (fun z => P.shift z ω ∈ K) → X) (hpt : O.CodesPoints hKh pt)

/-- All retained events, before choosing a connected component. The positions,
incidence, parameters, tails and `36*R²` count are those of the actual Ready. -/
def plot : Retained14.Plot old pt Lab Ev where
  W := R.data.web
  param := R.parameters
  tails := R.tails
  size := R.occupancy
  ev := (q).symm
  loc z := congrArg Retained14.lattice (O.site_rankEquiv_symm hKh z)
  name a := (M).occurs ((q).symm a.1, a.2)
  mem _z i := ((M).occurs_listed R.data _ _).2 ⟨i, rfl⟩
  same a b := ((M).occurs_same _ _).trans (hpt a.1 b.1 a.2 b.2).symm

local notation "Z" => R.plot hKh pt hpt

lemma plot_ev (z : Subtype old) : (Z).ev z = (q).symm z := rfl

lemma plot_name (z : Subtype old) (i : Fin 4) : (Z).name (z,i) = (M).occurs ((q).symm z,i) := rfl

theorem plot_ev_surj : Surjective (Z).ev := (q).symm.surjective

theorem plot_simple : PairLinear (fun l e => l ∈ (Z).W.rows e) := R.simple

/-- Distinct roles are distinct even across different events (sigma first projection). -/
theorem plot_roles {z w : Subtype old} {i j : Fin 4} (h : (Z).name (z,i) = (Z).name (w,j)) : i = j :=
  congrArg (fun l : Lab => l.val.1) h

theorem plot_role_inj (z : Subtype old) : Injective (fun i : Fin 4 => (Z).name (z,i)) :=
  fun _ _ h => R.plot_roles hKh pt hpt h

/-- Exact incidence, both on the rank-indexed sample and at any original retained event. -/
theorem plot_rows_at (z : Subtype old) (l : Lab) :
    l ∈ (Z).W.rows ((Z).ev z) ↔ ∃ i, (Z).name (z,i) = l :=
  (M).occurs_listed R.data l ((q).symm z)

theorem plot_rows (e : Ev) (l : Lab) : l ∈ (Z).W.rows e ↔ ∃ i, l = (Z).name ((q) e,i) := by
  change l ∈ R.data.web.rows e ↔ ∃ i, l = (M).occurs ((q).symm ((q) e),i)
  rw [Equiv.symm_apply_apply]
  exact ((M).occurs_listed R.data l e).trans (exists_congr fun _ => eq_comm)

/-- The equivalence required when a downstream realization asks for the *whole*
row finset at an event, rather than just four names known to belong to it. -/
def plotRowEquiv (e : Ev) : Fin 4 ≃ ↥((Z).W.rows e) :=
  Equiv.ofBijective (fun i => ⟨(Z).name ((q) e,i), (R.plot_rows hKh pt hpt e _).2 ⟨i,rfl⟩⟩) ⟨
    fun _ _ h => R.plot_role_inj hKh pt hpt _ (congrArg Subtype.val h), by
      intro l
      obtain ⟨i, hi⟩ := (R.plot_rows hKh pt hpt e l.val).1 l.property
      exact ⟨i, Subtype.ext hi.symm⟩⟩

@[simp] lemma plotRowEquiv_val (e : Ev) (i : Fin 4) :
    (R.plotRowEquiv hKh pt hpt e i).val = (Z).name ((q) e,i) := rfl

/-- Unlike a later restriction, the full plot represents every retained label. -/
theorem plot_name_surj : Surjective (Z).name := by
  intro l
  obtain ⟨⟨e,i⟩, h⟩ := (M).occurs_onto ((M).mask K) l
  refine ⟨((q) e,i), ?_⟩
  change (M).occurs ((q).symm ((q) e),i) = l
  rwa [Equiv.symm_apply_apply]
end Pointer.Ready
end
end Erdos101.Seed.Ordinal
