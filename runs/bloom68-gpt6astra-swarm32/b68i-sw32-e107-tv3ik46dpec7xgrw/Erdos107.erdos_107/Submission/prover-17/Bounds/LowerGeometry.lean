import Submission.Bounds.LowerHighShift

/-! Geometry of finite profiles, adapted from prover-31's shared development. -/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.LowerGeometry

/-- Distinct points have distinct horizontal coordinates. -/
def XDistinct (S : Finset ℝ²) : Prop :=
  Set.InjOn (fun p : ℝ² => p 0) (S : Set ℝ²)

/-- General position, tested on horizontally increasing triples. -/
def OrderedGeneral (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → orient a b c ≠ 0

/-- A horizontally increasing cup. -/
def Cup (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → 0 < orient a b c

/-- A horizontally increasing cap. -/
def Cap (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → orient a b c < 0

/-- Convex independence, with a finite-set argument. -/
def ConvexSet (S : Finset ℝ²) : Prop := ConvexIndep (S : Set ℝ²)

/-- Every subset satisfying `P` has cardinality at most `m`. -/
def SizeBound (P : Finset ℝ² → Prop) (m : ℕ) (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, P T → T.card ≤ m

/-- A realizable finite configuration with bounded cups, caps, and convex subsets. -/
def Realizable (N a b c : ℕ) : Prop :=
  ∃ S : Finset ℝ², S.card = N ∧ XDistinct S ∧ OrderedGeneral S ∧
    SizeBound Cup a S ∧ SizeBound Cap b S ∧ SizeBound ConvexSet c S

/-- Conditions for the right-hand set to lie high above the left-hand set. -/
structure HighSeparated (A B : Finset ℝ²) : Prop where
  left : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0
  left_turn : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B,
    a₁ 0 < a₂ 0 → 0 < orient a₁ a₂ b
  right_turn : ∀ a ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
    b₁ 0 < b₂ 0 → orient a b₁ b₂ < 0

lemma SizeBound.mono_bound {P : Finset ℝ² → Prop} {m n : ℕ} {S : Finset ℝ²}
    (h : SizeBound P m S) (hmn : m ≤ n) : SizeBound P n S := by
  intro T hT hP
  exact (h T hT hP).trans hmn

lemma Realizable.mono {N a b c a' b' c' : ℕ} (h : Realizable N a b c)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : Realizable N a' b' c' := by
  obtain ⟨S, hS, hX, hG, hA, hB, hC⟩ := h
  exact ⟨S, hS, hX, hG, hA.mono_bound ha, hB.mono_bound hb, hC.mono_bound hc⟩

lemma realizable_singleton : Realizable 1 1 1 1 := by
  classical
  refine ⟨{0}, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb _
    simpa using (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · intro a ha b hb c hc hab _
    simp only [Finset.mem_singleton] at ha hb hc
    subst a; subst b; subst c
    exact (lt_irrefl _ hab).elim
  all_goals
    intro T hT _
    simpa using Finset.card_le_card hT

lemma ConvexSet.mono {S T : Finset ℝ²} (h : ConvexSet S) (hTS : T ⊆ S) :
    ConvexSet T := by
  intro a ha hHull
  apply h a (hTS ha)
  apply convexHull_mono _ hHull
  exact Set.sdiff_subset_sdiff_left (show (T : Set ℝ²) ⊆ S from hTS)

/- The next three lemmas are the finite strict-separation argument supplied by
prover-22, adapted to this namespace and orientation definition. -/
lemma linear_apply_coordinates (L : ℝ² →L[ℝ] ℝ) (p : ℝ²) :
    L p = p 0 * L (EuclideanSpace.single 0 1) +
      p 1 * L (EuclideanSpace.single 1 1) := by
  have h : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  calc
    L p = L (p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1) :=
      congrArg L h
    _ = _ := by simp

lemma strict_max_orient {L : ℝ² →L[ℝ] ℝ} {a b c : ℝ²}
    (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (ha : L a < L b) (hc : L c < L b) :
    L (EuclideanSpace.single 1 1) * orient a b c < 0 := by
  have h₁ : (c 0 - b 0) * (L a - L b) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hbc) (sub_neg.mpr ha)
  have h₂ : (b 0 - a 0) * (L c - L b) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hab) (sub_neg.mpr hc)
  have heq : L (EuclideanSpace.single 1 1) * orient a b c =
      (c 0 - b 0) * (L a - L b) + (b 0 - a 0) * (L c - L b) := by
    rw [linear_apply_coordinates L a, linear_apply_coordinates L b,
      linear_apply_coordinates L c]
    unfold orient
    ring
  rw [heq]
  exact add_neg h₁ h₂

lemma ConvexSet.exists_strict_max {S : Finset ℝ²}
    (hS : ConvexSet S) {p : ℝ²} (hp : p ∈ S) :
    ∃ L : ℝ² →L[ℝ] ℝ, ∀ q ∈ S, q ≠ p → L q < L p := by
  obtain ⟨L, u, hL, hu⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((S : Set ℝ²) \ {p}))
    ((S.finite_toSet.sdiff (t := {p})).isClosed_convexHull ℝ) (hS p hp)
  refine ⟨L, fun q hq hqp => ?_⟩
  exact (hL q (subset_convexHull ℝ _ ⟨hq, hqp⟩)).trans hu

/-- All ordered triples with the same middle point have the same orientation
inside a convex-independent finite set. -/
lemma ConvexSet.orient_middle {S : Finset ℝ²}
    (hS : ConvexSet S) {a b c d e : ℝ²}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hdb : d 0 < b 0) (hbe : b 0 < e 0) :
    0 < orient a b c * orient d b e := by
  obtain ⟨L, hL⟩ := ConvexSet.exists_strict_max hS hb
  have h₁ := strict_max_orient hab hbc
    (hL a ha (ne_of_apply_ne (fun p : ℝ² => p 0) hab.ne))
    (hL c hc (ne_of_apply_ne (fun p : ℝ² => p 0) hbc.ne.symm))
  have h₂ := strict_max_orient hdb hbe
    (hL d hd (ne_of_apply_ne (fun p : ℝ² => p 0) hdb.ne))
    (hL e he (ne_of_apply_ne (fun p : ℝ² => p 0) hbe.ne.symm))
  rcases mul_neg_iff.mp h₁ with h₁ | h₁
  · have h₂' : orient d b e < 0 :=
      ((mul_neg_iff.mp h₂).resolve_right (by rintro ⟨h, _⟩; linarith [h₁.1])).2
    exact mul_pos_of_neg_of_neg h₁.2 h₂'
  · have h₂' : 0 < orient d b e :=
      ((mul_neg_iff.mp h₂).resolve_left (by rintro ⟨h, _⟩; linarith [h₁.1])).2
    exact mul_pos h₁.2 h₂'

end Erdos107.LowerGeometry
