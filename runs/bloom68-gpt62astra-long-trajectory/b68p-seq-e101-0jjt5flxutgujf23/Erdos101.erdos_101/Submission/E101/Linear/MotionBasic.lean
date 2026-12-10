import Mathlib

/-!
# Extendible motions of a sparse row system

Only the *tests* are finitely supported. A motion is an arbitrary real-valued
function on the slots, satisfying every row of the parent simultaneously. The
quotient is algebraic: we take no closure of the row span and impose no
continuity on the dual. No countability is needed until the Borel tests.
-/

namespace E101.Motion

open Module Submodule LinearMap

noncomputable section

abbrev Sparse (X : Type*) := X →₀ ℝ
abbrev System (J X : Type*) := J → Sparse X

variable {J X T : Type*} (R : System J X)

/-- A single evaluation slot, regarded as a test. -/
def coord (i : X) : Sparse X := Finsupp.single i 1

/-- Pair an unrestricted profile with a finitely supported test. -/
abbrev pairing (w : X → ℝ) : Dual ℝ (Sparse X) := Finsupp.linearCombination ℝ w

@[simp] theorem pairing_coord (w : X → ℝ) (i : X) : pairing w (coord i) = w i := by
  simp [pairing, coord]

/-- Only finite linear combinations of the parent rows. -/
def rowSpan : Submodule ℝ (Sparse X) := span ℝ (Set.range R)

abbrev Presented := Sparse X ⧸ rowSpan R

/-- Every profile killing the parent rows, in the original function coordinates. -/
def full : Submodule ℝ (X → ℝ) :=
  (rowSpan R).dualAnnihilator.comap (Finsupp.llift ℝ ℝ ℝ X).toLinearMap

theorem mem_full_iff (w : X → ℝ) : w ∈ full R ↔ ∀ j, pairing w (R j) = 0 := by
  change (Finsupp.llift ℝ ℝ ℝ X w) ∈ (span ℝ (Set.range R)).dualAnnihilator ↔ _
  rw [← SetLike.mem_coe, coe_dualAnnihilator_span]
  exact Set.forall_mem_range

/-- In particular the dual parameterizes *all* compatible profiles, with no
boundedness, summability, or extension condition left to impose. -/
def fullEquivDual : full R ≃ₗ[ℝ] Dual ℝ (Presented R) :=
  ((Finsupp.llift ℝ ℝ ℝ X).ofSubmodules _ _
    (map_comap_eq_of_surjective (Finsupp.llift ℝ ℝ ℝ X).surjective _)).trans
    (rowSpan R).dualQuotEquivDualAnnihilator.symm

@[simp] theorem fullEquivDual_mkQ (w : full R) (b : Sparse X) :
    fullEquivDual R w ((rowSpan R).mkQ b) = pairing w.val b := rfl

theorem mem_rowSpan_iff (b : Sparse X) : b ∈ rowSpan R ↔
    ∃ d : J →₀ ℝ, Finsupp.linearCombination ℝ R d = b := by
  rw [rowSpan, ← Finsupp.range_linearCombination]; rfl

/-- An identity on all full parent motions always has a finite row certificate. -/
theorem vanishes_iff_certificate (b : Sparse X) : (∀ w : full R, pairing w.val b = 0) ↔
    ∃ d : J →₀ ℝ, Finsupp.linearCombination ℝ R d = b := by
  rw [← mem_rowSpan_iff, ← Quotient.mk_eq_zero (rowSpan R), ← Module.forall_dual_apply_eq_zero_iff ℝ]
  exact ((fullEquivDual R).surjective.forall (p := fun f => f ((rowSpan R).mkQ b) = 0)).symm

/-- Simultaneous restrictions/readings of full motions; an evaluation may itself
be any sparse real linear combination of literal slots. -/
def read (a : T → Sparse X) : full R →ₗ[ℝ] (T → ℝ) :=
  (Finsupp.llift ℝ ℝ ℝ T).symm.toLinearMap ∘ₗ
    (Finsupp.linearCombination ℝ ((rowSpan R).mkQ ∘ a)).dualMap ∘ₗ (fullEquivDual R).toLinearMap

@[simp] theorem read_apply (a : T → Sparse X) (w : full R) (i : T) :
    read R a w i = pairing w.val (a i) := by
  change fullEquivDual R w (Finsupp.linearCombination ℝ _ (Finsupp.single i 1)) = _
  rw [Finsupp.linearCombination_single, one_smul]; rfl

def readRank (a : T → Sparse X) := finrank ℝ (range (read R a))

/-- For finite `T` these are ordinary finite dimensions. No finite-dimensionality
hypothesis on the parent or the presented quotient is used. -/
theorem readRank_eq (a : T → Sparse X) : readRank R a =
    finrank ℝ (span ℝ (Set.range ((rowSpan R).mkQ ∘ a))) := by
  rw [readRank, read, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, finrank_range_dualMap_eq_finrank_range,
    Finsupp.range_linearCombination]

/-- Dependence in the presented space has both a nonzero finitely supported
relation on the evaluations and a finite list of parent rows paying for it. -/
theorem dependent_iff_certificate (a : T → Sparse X) :
    ¬ LinearIndependent ℝ ((rowSpan R).mkQ ∘ a) ↔ ∃ c : T →₀ ℝ, c ≠ 0 ∧
      ∃ d : J →₀ ℝ, Finsupp.linearCombination ℝ R d = Finsupp.linearCombination ℝ a c := by
  simp only [linearIndependent_iff, ← Finsupp.apply_linearCombination, mkQ_apply,
    Quotient.mk_eq_zero, mem_rowSpan_iff, not_forall, exists_prop]
  exact exists_congr fun _ => and_comm

/-- Coordinate restriction, allowing repeated slots, arbitrary order and the empty list. -/
abbrev restrictSlots (i : T → X) := read R (coord ∘ i)

@[simp] theorem restrictSlots_apply (i : T → X) (w : full R) (j : T) :
    restrictSlots R i w j = w.val (i j) := by simp [restrictSlots]

abbrev restrictionRank (i : T → X) := readRank R (coord ∘ i)

end

end E101.Motion
