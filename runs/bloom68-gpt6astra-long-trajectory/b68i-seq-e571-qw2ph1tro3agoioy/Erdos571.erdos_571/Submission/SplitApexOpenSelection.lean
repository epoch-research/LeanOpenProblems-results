import Submission.SplitApexOpenBasic
import Submission.SplitApexRichFinite

/-!
# Three physical roles and constant-cost global conflict removal

The role partition is a uniform finite function on PHYSICAL host vertices.
The conflict relation includes duplicate ordered branch pairs and intersection
of whole connector interiors. Its closed-neighborhood bound is global.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open SimpleGraph Finset OrientedTheta

/-- Greedy independent-set estimate, stated for the closed symmetric conflict
relation. A maximum independent subset covers every candidate by a conflict. -/
theorem select_nonconflicting {X : Type*} (C : Finset X) (r : X → X → Prop)
    (hrefl : ∀ x, r x x) (hsymm : ∀ ⦃x y⦄, r x y → r y x) (H : ℕ)
    (hbound : ∀ x ∈ C, (C.filter (r x)).card ≤ H) :
    ∃ S : Finset X, S ⊆ C ∧ (S : Set X).Pairwise (fun x y => ¬ r x y) ∧ C.card ≤ H*S.card := by
  let choices : Finset (Finset X) := C.powerset.filter (fun (S : Finset X) => (S : Set X).Pairwise (fun x y => ¬ r x y))
  have hne : choices.Nonempty := ⟨∅,by simp [choices]⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image choices Finset.card hne
  obtain ⟨hSC,hSI⟩ := mem_filter.mp hS
  have hsub : S ⊆ C := mem_powerset.mp hSC
  have hcover (p : X) (hp : p ∈ C) : ∃ q ∈ S, r q p := by
    by_contra hn
    push Not at hn
    have hpS : p ∉ S := fun h => hn p h (hrefl p)
    have hnew : insert p S ∈ choices := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hp hsub),?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haS
      · rcases mem_insert.mp hb with rfl | hbS
        · exact (hab rfl).elim
        · exact fun h => hn b hbS (hsymm h)
      · rcases mem_insert.mp hb with rfl | hbS
        · exact hn a haS
        · exact hSI haS hbS hab
    have hc := hmax _ hnew
    rw [card_insert_of_notMem hpS] at hc
    omega
  refine ⟨S,hsub,hSI,?_⟩
  have hcov : C ⊆ S.biUnion (fun q => C.filter (r q)) := by
    intro p hp
    obtain ⟨q,hq,hqp⟩ := hcover p hp
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hp,hqp⟩⟩
  calc
    C.card ≤ (S.biUnion (fun q => C.filter (r q))).card := card_le_card hcov
    _ ≤ ∑ q ∈ S, (C.filter (r q)).card := card_biUnion_le
    _ ≤ ∑ _q ∈ S, H := sum_le_sum (fun q hq => hbound q (hsub hq))
    _ = H*S.card := by simp [Nat.mul_comm]

variable {W : Type*} [Fintype W] {G : SimpleGraph W}

/-- A and B are distinct from each other and from M, even in even parity. -/
def role (n : ℕ) (i : Fin (n+2)) : Fin 3 :=
  if i.val = 0 then 0 else if i.val = n+1 then 1 else 2

def RoleGood {n : ℕ} (χ : W → Fin 3) (p : Path G (n+3)) : Prop :=
  ∀ i, χ (connector p i) = role n i

theorem role_left {n : ℕ} {χ : W → Fin 3} {p : Path G (n+3)} (hp : RoleGood χ p) :
    χ (left p) = 0 := by simpa [left,Path.first,role] using hp 0

theorem role_right {n : ℕ} {χ : W → Fin 3} {p : Path G (n+3)} (hp : RoleGood χ p) :
    χ (right p) = 1 := by simpa [right,Path.last,role] using hp (Fin.last (n+1))

theorem role_middle {n : ℕ} {χ : W → Fin 3} {p : Path G (n+3)} (hp : RoleGood χ p)
    {v : W} (hv : v ∈ middle p) : χ v = 2 := by
  change v ∈ (connector p).interior at hv
  rw [Path.interior_eq_image] at hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  have hi := i.isLt
  simpa [role,Path.inner,show i.val ≠ n by omega] using hp (Path.inner n i)

/-- Exact finite averaging: retaining connector endpoints as A/B and every
middle as M costs precisely `3^(n+2)`, with no host-size factor. -/
theorem exists_role_partition (n : ℕ) (C : Finset (Path G (n+3))) :
    ∃ χ : W → Fin 3, C.card ≤ 3^(n+2)*(C.filter (RoleGood χ)).card := by
  let score (χ : W → Fin 3) : ℝ := ((C.filter (RoleGood χ)).card : ℝ)
  have hscore (χ : W → Fin 3) : score χ = ∑ p ∈ C, Rich.indicator (RoleGood χ p) := by
    simp only [score,Rich.indicator,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have hp (p : Path G (n+3)) : Rich.average (fun χ : W → Fin 3 => Rich.indicator (RoleGood χ p)) =
      (3 : ℝ)⁻¹^(n+2) := by
    simpa only [RoleGood,Fintype.card_fin,Nat.cast_ofNat] using
      Rich.average_colour_indicator (connector p) (connector p).injective (role n)
  have hav : Rich.average score = (C.card : ℝ)*(3 : ℝ)⁻¹^(n+2) := by
    change Rich.average (fun χ => score χ) = _
    simp_rw [hscore]
    rw [Rich.average_sum]
    simp_rw [hp]
    simp
  obtain ⟨χ,hχ⟩ := Rich.exists_ge_average score
  refine ⟨χ,?_⟩
  rw [hav] at hχ
  have hmul := mul_le_mul_of_nonneg_left hχ (by positivity : (0 : ℝ) ≤ 3^(n+2))
  have hh : (C.card : ℝ) ≤ 3^(n+2)*((C.filter (RoleGood χ)).card : ℝ) := by
    dsimp only [score] at hmul
    simpa only [inv_pow,←mul_assoc,mul_left_comm (3^(n+2) : ℝ),mul_inv_cancel₀ (by positivity : (3 : ℝ)^(n+2) ≠ 0),mul_one] using hmul
  exact_mod_cast hh

/-- Closed conflicts: multiplicity and ANY physical middle intersection. -/
def Conflict {n : ℕ} (p q : Path G (n+3)) : Prop :=
  (left p = left q ∧ right p = right q) ∨ ¬ Disjoint (middle p) (middle q)

theorem conflict_refl {n : ℕ} (p : Path G (n+3)) : Conflict p p := Or.inl ⟨rfl,rfl⟩
theorem conflict_symm {n : ℕ} : ∀ ⦃p q : Path G (n+3)⦄, Conflict p q → Conflict q p := by
  intro p q h
  rcases h with h | h
  · exact Or.inl ⟨h.1.symm,h.2.symm⟩
  · exact Or.inr (fun hd => h hd.symm)

/-- The cap includes the candidate itself, so `n=0` needs no exception. -/
theorem conflict_card_le (G : SimpleGraph W) (F : ℕ → ℕ) (hF : 1 ≤ F 1) (n : ℕ)
    (C : Finset (Path G (n+3))) (z w : W)
    (hc : ∀ p ∈ C, Clean G F n p ∧ p.first = z ∧ p.last = w)
    (p : Path G (n+3)) : (C.filter (Conflict p)).card ≤ conflictBound F n := by
  let A := C.filter (fun q => left q = left p ∧ right q = right p)
  let E (v : W) := C.filter (fun q => v ∈ middle q)
  have hcover : C.filter (Conflict p) ⊆ A ∪ (middle p).biUnion E := by
    intro q hq
    obtain ⟨hqC,hq⟩ := mem_filter.mp hq
    rcases hq with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hqC,h.1.symm,h.2.symm⟩)
    · obtain ⟨v,hvp,hvq⟩ := Finset.not_disjoint_iff.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hvp,mem_filter.mpr ⟨hqC,hvq⟩⟩)
  calc
    _ ≤ (A ∪ (middle p).biUnion E).card := card_le_card hcover
    _ ≤ A.card+((middle p).biUnion E).card := card_union_le _ _
    _ ≤ F (n+1)+∑ v ∈ middle p, (E v).card := Nat.add_le_add
      (branch_pair_bound G F hF n C z w hc (left p) (right p)) card_biUnion_le
    _ ≤ F (n+1)+∑ _v ∈ middle p, middleBound F n := Nat.add_le_add_left
      (sum_le_sum (fun v _ => middle_bound G F hF n C z w hc v)) _
    _ = conflictBound F n := by simp [conflictBound]

/-- All branch/middle and middle/middle collisions are removed BEFORE the
ordinary parent extremal bound is applied. No rainbow hypothesis is used. -/
theorem select_link_paths (G : SimpleGraph W) (F : ℕ → ℕ) (hF : 1 ≤ F 1) (n : ℕ)
    (C : Finset (Path G (n+3))) (z w : W)
    (hc : ∀ p ∈ C, Clean G F n p ∧ p.first = z ∧ p.last = w) :
    ∃ χ : W → Fin 3, ∃ S : Finset (Path G (n+3)), S ⊆ C ∧
      (∀ p ∈ S, RoleGood χ p) ∧ (S : Set (Path G (n+3))).Pairwise (fun p q => ¬ Conflict p q) ∧
      C.card ≤ (3^(n+2)*conflictBound F n)*S.card := by
  obtain ⟨χ,hχ⟩ := exists_role_partition n C
  let E := C.filter (RoleGood χ)
  have hEC : E ⊆ C := filter_subset _ _
  obtain ⟨S,hSE,hSI,hcount⟩ := select_nonconflicting E Conflict conflict_refl conflict_symm
    (conflictBound F n) (fun p _ => conflict_card_le G F hF n E z w (fun q hq => hc q (hEC hq)) p)
  refine ⟨χ,S,hSE.trans hEC,fun p hp => (mem_filter.mp (hSE hp)).2,hSI,?_⟩
  calc
    C.card ≤ 3^(n+2)*E.card := hχ
    _ ≤ 3^(n+2)*(conflictBound F n*S.card) := Nat.mul_le_mul_left _ hcount
    _ = _ := by ring

end Erdos571.SplitApex.Open
