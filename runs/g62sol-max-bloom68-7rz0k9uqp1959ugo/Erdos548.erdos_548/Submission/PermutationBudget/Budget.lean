import Submission.PermutationBudget.Marker
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The rooted failure budget over ordered edges, with the leaf-extension inequality. -/

namespace BernoulliHalves
set_option linter.unusedSectionVars false
open List SimpleGraph
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]
noncomputable section
open Classical

variable (G : SimpleGraph α)

/-- The label set with both seam endpoints withheld. -/
def others (x y : α) : Finset α := (Finset.univ.erase x).erase y

lemma others_symm (x y : α) : others x y = others y x := by
  ext z
  simp [others, and_comm]

lemma insert_others {x y : α} (h : y ≠ x) : insert y (others x y) = Finset.univ.erase x := by
  apply Finset.insert_erase
  simp [h]

/-- The common number of samples when the excluded endpoint is the marker. -/
def denom (α : Type*) [Fintype α] : ℕ := (Fintype.card α - 1).factorial

lemma card_orders_erase (x : α) : (orders (Finset.univ.erase x)).card = denom α := by
  rw [orders_card, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, denom]

/-- The unnormalized degree-weighted failure budget. -/
def budget (F : α → Finset α → Prop) : ℕ :=
  ∑ x, ∑ y ∈ G.neighborFinset x, charge (F x) (others x y)

lemma budget_fusion {A B C : α → Finset α → Prop}
    (hC : ∀ x {u v}, A x u → B x v → Disjoint u v → C x (u ∪ v)) :
    budget G C ≤ budget G B + budget G A := by
  simp only [budget, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => charge_fusion (hC x) _

lemma sum_neighbors_swap (f : α → α → ℕ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f y x) = ∑ x, ∑ y ∈ G.neighborFinset x, f x y := by
  classical
  simp only [neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [G.adj_comm y x]

lemma mem_before_subset_others {x y : α} {l : List α} (hl : l ∈ orders (Finset.univ.erase x)) :
    before y l ⊆ others x y := by
  intro z hz
  obtain ⟨hzm, hi⟩ := mem_before.mp hz
  have hmem : z ∈ Finset.univ.erase x := by
    rw [← (mem_orders.mp hl).2]
    exact List.mem_toFinset.mpr hzm
  apply Finset.mem_erase.mpr
  refine ⟨?_, hmem⟩
  intro hh
  subst z
  exact (Nat.lt_irrefl _) hi

lemma marker_row (F : α → Finset α → Prop) (x : α) (hm : ∀ y, Monotone (F y)) :
    (∑ y ∈ G.neighborFinset x, charge (F x) (others x y)) =
    ∑ l ∈ orders (Finset.univ.erase x), ∑ y ∈ G.neighborFinset x,
      if F x (before y l) then 0 else 1 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [charge_eq_marker (hm x) (a := y) (by simp [others]),
    insert_others ((G.mem_neighborFinset x y).mp hy).ne.symm]

lemma marker_row_flip (D : α → Finset α → Prop) (x : α) (hm : ∀ y, Monotone (D y)) :
    (∑ y ∈ G.neighborFinset x, charge (D y) (others y x)) =
    ∑ l ∈ orders (Finset.univ.erase x), ∑ y ∈ G.neighborFinset x,
      if D y (before y l) then 0 else 1 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [others_symm y x, charge_eq_marker (hm y) (a := y) (by simp [others]),
    insert_others ((G.mem_neighborFinset x y).mp hy).ne.symm]

lemma leaf_order {F D : α → Finset α → Prop}
    (hF : ∀ x, Monotone (F x))
    (hstep : ∀ {x y U}, G.Adj x y → x ∉ U → D y U → F x (insert y U))
    (x : α) {l : List α} (hl : l ∈ orders (Finset.univ.erase x)) :
    (∑ y ∈ G.neighborFinset x, if F x (before y l) then 0 else 1) ≤
       1 + ∑ y ∈ G.neighborFinset x, if D y (before y l) then 0 else 1 := by
  classical
  let bad := (G.neighborFinset x).filter (fun y => ¬ F x (before y l))
  let fail := (G.neighborFinset x).filter (fun y => ¬ D y (before y l))
  have emp : x ∉ l := by
    rw [← List.mem_toFinset, (mem_orders.mp hl).2]
    simp
  have hindex (y : α) (hy : G.Adj x y) : y ∈ l := by
    rw [← List.mem_toFinset, (mem_orders.mp hl).2]
    simp [hy.ne.symm]
  have after {y z : α} (hy : G.Adj x y) (hi : l.idxOf y < l.idxOf z)
      (hw : D y (before y l)) : F x (before z l) := by
    apply hF x ?_ (hstep hy (fun hh => emp (mem_before.mp hh).1) hw)
    intro u hu
    rcases Finset.mem_insert.mp hu with he | hr
    · subst u
      exact mem_before.mpr ⟨hindex y hy, hi⟩
    · obtain ⟨hm, hi'⟩ := mem_before.mp hr
      exact mem_before.mpr ⟨hm, hi'.trans hi⟩
  have hcard : (bad \ fail).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    have unpack {v : α} (hv : v ∈ bad \ fail) :
        G.Adj x v ∧ ¬ F x (before v l) ∧ D v (before v l) := by
      simp only [Finset.mem_sdiff, bad, fail, Finset.mem_filter, mem_neighborFinset] at hv
      tauto
    obtain ⟨hy0, hy1, hy2⟩ := unpack hy
    obtain ⟨hz0, hz1, hz2⟩ := unpack hz
    rcases lt_trichotomy (l.idxOf y) (l.idxOf z) with h | h | h
    · exact (hz1 (after hy0 h hy2)).elim
    · have e1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hindex y hy0))
      have e2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hindex z hz0))
      grind
    · exact (hy1 (after hz0 h hz2)).elim
  have hbound : bad.card ≤ fail.card + 1 := by
    have hsum := Finset.card_sdiff_add_card_inter bad fail
    have hle : (bad ∩ fail).card ≤ fail.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have card_filter_bad (p : α → Prop) : ((G.neighborFinset x).filter (fun y => ¬ p y)).card =
      ∑ y ∈ G.neighborFinset x, if p y then 0 else 1 := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hh : p y <;> simp [hh]
  rw [show bad.card = _ from card_filter_bad (fun y => F x (before y l)),
    show fail.card = _ from card_filter_bad (fun y => D y (before y l)), Nat.add_comm] at hbound
  exact hbound

lemma budget_leaf {F D : α → Finset α → Prop}
    (hF : ∀ x, Monotone (F x)) (hD : ∀ x, Monotone (D x))
    (hstep : ∀ {x y U}, G.Adj x y → x ∉ U → D y U → F x (insert y U)) :
    budget G F ≤ Fintype.card α * denom α + budget G D := by
  have hrow (x : α) :
      (∑ y ∈ G.neighborFinset x, charge (F x) (others x y)) ≤
        denom α + ∑ y ∈ G.neighborFinset x, charge (D y) (others y x) := by
    have hc : (∑ _l ∈ orders (Finset.univ.erase x), (1 : ℕ)) = denom α := by
      simp [card_orders_erase]
    rw [marker_row G F x hF, marker_row_flip G D x hD, ← hc, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l hl => leaf_order G hF hstep x hl
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset α)) fun x _ => hrow x
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hs := sum_neighbors_swap G (fun x y => charge (D x) (others x y))
  unfold budget
  rwa [hs] at h

lemma budget_all_fail {F : α → Finset α → Prop} (hF : ∀ x, Monotone (F x))
    (hf : ∀ {x y U}, G.Adj x y → U ⊆ others x y → ¬ F x U) :
    budget G F = (2 * G.edgeFinset.card) * denom α := by
  classical
  have row (x : α) : (∑ y ∈ G.neighborFinset x, charge (F x) (others x y)) = G.degree x * denom α := by
    rw [marker_row G F x hF]
    calc
      _ = ∑ _l ∈ orders (Finset.univ.erase x), G.degree x := by
        apply Finset.sum_congr rfl
        intro l hl
        have eq : ∀ y ∈ G.neighborFinset x, (if F x (before y l) then (0 : ℕ) else 1) = 1 := by
          intro y hy
          rw [if_neg (hf ((G.mem_neighborFinset x y).mp hy) (mem_before_subset_others hl))]
        rw [Finset.sum_congr rfl eq]
        simp [card_neighborFinset_eq_degree]
      _ = G.degree x * denom α := by simp [card_orders_erase, Nat.mul_comm]
  unfold budget
  simp_rw [row]
  rw [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]

end
end BernoulliHalves
