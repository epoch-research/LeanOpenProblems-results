import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
Exact connected-shadow facts for the dense-open unit-distance problem.
This file does not import or prove either statement in `Submission.Spec`.
-/

open Set

namespace HNOpenTopology

section Shadow

variable {X : Type*} [NormedAddCommGroup X]

def UnitIndependent (U : Set X) : Prop :=
  ∀ ⦃x y⦄, x ∈ U → y ∈ U → dist x y ≠ 1

/-- The strict part of the unit shadow, defined by opposite signs of the distances. -/
def straddling (K : Set X) : Set X :=
  {x | ∃ a ∈ K, ∃ b ∈ K, dist x a < 1 ∧ 1 < dist x b}

/-- Actual unit witnesses in the set, not in its closure. -/
def unitShadow (U : Set X) : Set X := {x | ∃ y ∈ U, dist x y = 1}

theorem isOpen_unitShadow {U : Set X} (hU : IsOpen U) : IsOpen (unitShadow U) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  intro x hx
  obtain ⟨y, hy, hd⟩ := hx
  let V := (fun z : X => y + (z - x)) ⁻¹' U
  refine ⟨V, ?_, hU.preimage (continuous_const.add (continuous_id.sub continuous_const)), ?_⟩
  · intro z hz
    refine ⟨y + (z - x), hz, ?_⟩
    have h := calc
      dist (x + (z - x)) (y + (z - x)) = dist x y := dist_add_right _ _ _
      _ = 1 := hd
    rwa [show x + (z - x) = z by abel] at h
  · simpa [V] using hy

theorem unitShadow_closure_subset_closure_unitShadow (U : Set X) :
    unitShadow (closure U) ⊆ closure (unitShadow U) := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := hx
  refine mem_closure_iff.2 ?_
  intro O hO hxO
  let V := (fun z : X => x + (z - y)) ⁻¹' O
  have hVo : IsOpen V := hO.preimage (continuous_const.add (continuous_id.sub continuous_const))
  have hyV : y ∈ V := by simpa [V] using hxO
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.1 hy V hVo hyV
  refine ⟨x + (z - y), hzV, z, hzU, ?_⟩
  have h := calc
    dist (x + (z - y)) (y + (z - y)) = dist x y := dist_add_right _ _ _
    _ = 1 := hd
  rwa [show y + (z - y) = z by abel] at h

theorem isOpen_straddling (K : Set X) : IsOpen (straddling K) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  intro x hx
  obtain ⟨a, ha, b, hb, hxa, hxb⟩ := hx
  refine ⟨{z | dist z a < 1} ∩ {z | 1 < dist z b}, ?_, ?_, ⟨hxa, hxb⟩⟩
  · intro z hz
    exact ⟨a, ha, b, hb, hz.1, hz.2⟩
  · exact (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (continuous_id.dist continuous_const))

theorem exists_exact_unit_of_straddling {K : Set X} (hK : IsPreconnected K)
    {x : X} (hx : x ∈ straddling K) : ∃ y ∈ K, dist x y = 1 := by
  obtain ⟨a, ha, b, hb, hxa, hxb⟩ := hx
  have hc : IsPreconnected ((fun y => dist x y) '' K) :=
    hK.image _ ((continuous_const.dist continuous_id).continuousOn)
  exact hc.ordConnected.out (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) ⟨hxa.le, hxb.le⟩

/-- In a strict-shadow window, the literal open-set shadow is relatively dense. -/
theorem straddling_subset_closure_unitShadow {U K : Set X} (hK : IsPreconnected K)
    (hsub : K ⊆ closure U) : straddling K ⊆ closure (unitShadow U) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_exact_unit_of_straddling hK hx
  exact unitShadow_closure_subset_closure_unitShadow U ⟨y, hsub hy, hxy⟩

/-- A unit contact of an open independent set with its support is impossible at an open endpoint. -/
theorem no_contact_open_support {U : Set X} (hU : IsOpen U) (hI : UnitIndependent U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ closure U) : dist x y ≠ 1 := by
  intro h
  let W := (fun z : X => x + (z - y)) ⁻¹' U
  have hWo : IsOpen W := hU.preimage (continuous_const.add (continuous_id.sub continuous_const))
  have hyW : y ∈ W := by simpa [W] using hx
  obtain ⟨z, hzW, hzU⟩ := mem_closure_iff.1 hy W hWo hyW
  have hd : dist (x + (z - y)) (y + (z - y)) = 1 := by
    simpa only [dist_add_right] using h
  rw [show y + (z - y) = z by abel] at hd
  exact hI hzW hzU hd

/-- In fact the open endpoint can be in the interior of the support. -/
theorem no_contact_interior_support {U : Set X} (hU : IsOpen U) (hI : UnitIndependent U)
    {x y : X} (hx : x ∈ interior (closure U)) (hy : y ∈ closure U) : dist x y ≠ 1 := by
  intro h
  let W := (fun z : X => x + (z - y)) ⁻¹' interior (closure U)
  have hWo : IsOpen W := isOpen_interior.preimage
    (continuous_const.add (continuous_id.sub continuous_const))
  have hyW : y ∈ W := by simpa [W] using hx
  obtain ⟨z, hzW, hzU⟩ := mem_closure_iff.1 hy W hWo hyW
  have hd : dist (x + (z - y)) (y + (z - y)) = 1 := by
    simpa only [dist_add_right] using h
  rw [show y + (z - y) = z by abel, dist_comm] at hd
  exact no_contact_open_support hU hI hzU (interior_subset hzW) hd

/-- Strict straddling of a connected subset of a support excludes the *whole* support. -/
theorem straddling_disjoint_support {U K : Set X} (hU : IsOpen U) (hI : UnitIndependent U)
    (hK : IsPreconnected K) (hsub : K ⊆ closure U) : Disjoint (straddling K) (closure U) := by
  refine Set.disjoint_left.2 ?_
  intro x hx hxc
  obtain ⟨z, hz, hzU⟩ := mem_closure_iff.1 hxc (straddling K) (isOpen_straddling K) hx
  obtain ⟨w, hw, hzw⟩ := exists_exact_unit_of_straddling hK hz
  exact no_contact_open_support hU hI hzU (hsub hw) hzw

/-- All connected parts of the closed support have diameter at most one, not just the open regions. -/
theorem support_connected_dist_le_one {U K : Set X} (hU : IsOpen U) (hI : UnitIndependent U)
    (hK : IsPreconnected K) (hsub : K ⊆ closure U) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    dist x y ≤ 1 := by
  by_contra! hd
  have hstr : x ∈ straddling K := ⟨x, hx, y, hy, by simp, hd⟩
  exact Set.disjoint_left.1 (straddling_disjoint_support hU hI hK hsub) hstr (hsub hx)

end Shadow

section SupportCover

variable {X κ : Type*} [NormedAddCommGroup X] [Finite κ]

theorem cover_by_closed_supports (U : κ → Set X) (hd : Dense (⋃ i, U i)) :
    (⋃ i, closure (U i)) = univ := by
  have hclosed : IsClosed (⋃ i, closure (U i)) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hsub : (⋃ i, U i) ⊆ ⋃ i, closure (U i) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, subset_closure hi⟩
  exact eq_univ_of_univ_subset (hd.closure_eq ▸ closure_minimal hsub hclosed)

/-- If an open window omits all but one support, it is unit-independent. -/
theorem one_support_window_independent (U : κ → Set X) (hd : Dense (⋃ i, U i))
    (j : κ) (hU : IsOpen (U j)) (hI : UnitIndependent (U j))
    {W : Set X} (hW : IsOpen W) (havoid : ∀ i, i ≠ j → Disjoint W (closure (U i))) :
    UnitIndependent W := by
  have hsub : W ⊆ closure (U j) := by
    intro x hx
    have hcov : x ∈ ⋃ i, closure (U i) := by simp [cover_by_closed_supports U hd]
    obtain ⟨i, hi⟩ := mem_iUnion.1 hcov
    by_cases hij : i = j
    · simpa [hij] using hi
    · exact (Set.disjoint_left.1 (havoid i hij) hx hi).elim
  intro x y hx hy
  exact no_contact_interior_support hU hI (interior_maximal hsub hW hx) (hsub hy)

/-- A strict shadow from the four other supports leaves a unit-independent window in a five-palette.
The statement also works for any finite palette size with all but one label excluded. -/
theorem simultaneous_straddling_independent (U K : κ → Set X) (hd : Dense (⋃ i, U i))
    (hU : ∀ i, IsOpen (U i)) (hI : ∀ i, UnitIndependent (U i))
    (hK : ∀ i, IsPreconnected (K i)) (hsub : ∀ i, K i ⊆ closure (U i)) (j : κ) :
    UnitIndependent (⋂ i : {i : κ // i ≠ j}, straddling (K i.1)) := by
  apply one_support_window_independent U hd j (hU j) (hI j)
  · exact isOpen_iInter_of_finite fun _ => isOpen_straddling _
  · intro i hij
    refine (straddling_disjoint_support (hU i) (hI i) (hK i) (hsub i)).mono_left ?_
    exact iInter_subset (fun a : {a : κ // a ≠ j} => straddling (K a.1)) ⟨i, hij⟩

end SupportCover

abbrev Plane := EuclideanSpace ℝ (Fin 2)


end HNOpenTopology
