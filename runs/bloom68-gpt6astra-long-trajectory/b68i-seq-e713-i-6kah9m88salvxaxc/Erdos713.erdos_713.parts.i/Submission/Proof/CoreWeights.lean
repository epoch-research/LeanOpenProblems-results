import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Finite nonnegative weighted-set APIs. No graph realization is assumed here. -/
open Finset
open scoped BigOperators

namespace TripleCore

variable {V : Type*} [DecidableEq V]

/-- Total mass of a finite family of distinct finite sets. -/
noncomputable def mass (F : Finset (Finset V)) (w : Finset V → ℝ) : ℝ := ∑ C ∈ F, w C

/-- Subfamily containing a set, not necessarily itself a family member. -/
def containing (F : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  F.filter (fun C => T ⊆ C)

@[simp] theorem mem_containing {F : Finset (Finset V)} {T C : Finset V} :
    C ∈ containing F T ↔ C ∈ F ∧ T ⊆ C := by simp [containing]

/-- Mass carried by a core. -/
noncomputable def coreMass (F : Finset (Finset V)) (w : Finset V → ℝ) (T : Finset V) : ℝ :=
  mass (containing F T) w

/-- Absolute triple defect, including positive diagonal defect. -/
noncomputable def gap (C D : Finset V) : ℝ := |((C ∩ D).card : ℝ) - 3|

/-- Ordered, diagonal-inclusive energy. -/
noncomputable def energy (F : Finset (Finset V)) (w : Finset V → ℝ) : ℝ :=
  ∑ C ∈ F, ∑ D ∈ F, gap C D * w C * w D

/-- Mass of partners whose intersection is not a triple. -/
noncomputable def badMass (F : Finset (Finset V)) (w : Finset V → ℝ) (C : Finset V) : ℝ :=
  mass (F.filter (fun D => (C ∩ D).card ≠ 3)) w

/-- The rank-only number of triples through a point in a rank-R set. -/
def multiplicity (R : ℕ) : ℕ := (R - 1).choose 2

variable {F S U : Finset (Finset V)} {w : Finset V → ℝ}

omit [DecidableEq V] in
theorem mass_nonneg (hw : ∀ C ∈ F, 0 ≤ w C) : 0 ≤ mass F w :=
  Finset.sum_nonneg hw

omit [DecidableEq V] in
theorem mass_mono (hw : ∀ C ∈ F, 0 ≤ w C) (hS : S ⊆ F) : mass S w ≤ mass F w :=
  Finset.sum_le_sum_of_subset_of_nonneg hS (fun C hC _ => hw C hC)

theorem coreMass_nonneg (hw : ∀ C ∈ F, 0 ≤ w C) (T : Finset V) :
    0 ≤ coreMass F w T := mass_nonneg (fun C hC => hw C (mem_containing.mp hC).1)

theorem coreMass_le_mass (hw : ∀ C ∈ F, 0 ≤ w C) (T : Finset V) :
    coreMass F w T ≤ mass F w := mass_mono hw (filter_subset _ _)

theorem coreMass_antitone (hw : ∀ C ∈ F, 0 ≤ w C) {T T' : Finset V} (h : T ⊆ T') :
    coreMass F w T' ≤ coreMass F w T := by
  apply mass_mono (fun C hC => hw C (mem_containing.mp hC).1)
  intro C hC
  exact mem_containing.mpr ⟨(mem_containing.mp hC).1, h.trans (mem_containing.mp hC).2⟩

omit [DecidableEq V] in
theorem mass_filter_add_compl (p : Finset V → Prop) [DecidablePred p] :
    mass (F.filter p) w + mass (F.filter (fun C => ¬ p C)) w = mass F w := by
  exact Finset.sum_filter_add_sum_filter_not F p w

@[simp] theorem containing_containing (T T' : Finset V) :
    containing (containing F T) T' = containing F (T ∪ T') := by
  ext C
  simp [union_subset_iff, and_assoc]

omit [DecidableEq V] in
theorem mass_pair (S U : Finset (Finset V)) (w : Finset V → ℝ) :
    mass S w * mass U w = ∑ C ∈ S, ∑ D ∈ U, w C * w D := by
  exact Finset.sum_mul_sum ..

theorem gap_nonneg (C D : Finset V) : 0 ≤ gap C D := abs_nonneg _

theorem gap_symm (C D : Finset V) : gap C D = gap D C := by rw [gap, gap, inter_comm]

theorem gap_zero {C D : Finset V} (h : (C ∩ D).card = 3) : gap C D = 0 := by
  simp [gap, h]

theorem one_le_gap {C D : Finset V} (h : (C ∩ D).card ≠ 3) : 1 ≤ gap C D := by
  unfold gap
  by_cases hl : (C ∩ D).card < 3
  · have hn : (C ∩ D).card ≤ 2 := by omega
    have hr : ((C ∩ D).card : ℝ) ≤ 2 := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hn : 4 ≤ (C ∩ D).card := by omega
    have hr : (4 : ℝ) ≤ (C ∩ D).card := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem gap_eq_truncated (C D : Finset V) :
    gap C D = ((C ∩ D).card - 3 : ℕ) + (3 - (C ∩ D).card : ℕ) := by
  unfold gap
  by_cases h : 3 ≤ (C ∩ D).card
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h]
    have hr : (3 : ℝ) ≤ (C ∩ D).card := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    norm_num
  · have h' : (C ∩ D).card ≤ 3 := by omega
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, zero_add, Nat.cast_sub h']
    have hr : ((C ∩ D).card : ℝ) ≤ 3 := by exact_mod_cast h'
    rw [abs_of_nonpos (by linarith)]
    norm_num

theorem energy_nonneg (hw : ∀ C ∈ F, 0 ≤ w C) : 0 ≤ energy F w := by
  apply sum_nonneg
  intro C hC
  exact sum_nonneg (fun D hD => mul_nonneg (mul_nonneg (gap_nonneg _ _) (hw C hC)) (hw D hD))

theorem energy_mono (hw : ∀ C ∈ F, 0 ≤ w C) (hS : S ⊆ F) :
    energy S w ≤ energy F w := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hS ?_)
  · apply sum_le_sum
    intro C hC
    exact sum_le_sum_of_subset_of_nonneg hS (fun D hD _ =>
      mul_nonneg (mul_nonneg (gap_nonneg _ _) (hw C (hS hC))) (hw D hD))
  · intro C hC _
    exact sum_nonneg (fun D hD => mul_nonneg (mul_nonneg (gap_nonneg _ _) (hw C hC)) (hw D hD))

theorem badMass_nonneg (hw : ∀ C ∈ F, 0 ≤ w C) (C : Finset V) : 0 ≤ badMass F w C :=
  mass_nonneg (fun D hD => hw D (mem_filter.mp hD).1)

theorem badMass_le (hw : ∀ C ∈ F, 0 ≤ w C) (C : Finset V) :
    badMass F w C ≤ ∑ D ∈ F, gap C D * w D := by
  rw [badMass, mass, sum_filter]
  apply sum_le_sum
  intro D hD
  by_cases h : (C ∩ D).card = 3
  · simp [h, gap_zero h]
  · simp only [h, ne_eq, not_false_eq_true, if_true]
    nlinarith [one_le_gap h, hw D hD]

theorem weighted_badMass_le_energy (hw : ∀ C ∈ F, 0 ≤ w C) :
    (∑ C ∈ F, w C * badMass F w C) ≤ energy F w := by
  apply sum_le_sum
  intro C hC
  calc
    _ ≤ w C * ∑ D ∈ F, gap C D * w D := mul_le_mul_of_nonneg_left (badMass_le hw C) (hw C hC)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro D _; ring

omit [DecidableEq V] in
theorem mass_nonempty (hd : 0 < mass F w) : F.Nonempty := by
  by_contra h
  have : F = ∅ := not_nonempty_iff_eq_empty.mp h
  simp [this, mass] at hd

omit [DecidableEq V] in
/-- A weighted averaging witness; zero individual weights cause no difficulty. -/
theorem exists_le_weighted_average (hw : ∀ C ∈ F, 0 ≤ w C) (hd : 0 < mass F w)
    (f : Finset V → ℝ) : ∃ C ∈ F, mass F w * f C ≤ ∑ D ∈ F, w D * f D := by
  obtain ⟨C, hC, hmin⟩ := F.exists_min_image f (mass_nonempty hd)
  refine ⟨C, hC, ?_⟩
  calc
    _ = ∑ D ∈ F, w D * f C := by rw [mass, sum_mul]
    _ ≤ _ := sum_le_sum (fun D hD => mul_le_mul_of_nonneg_left (hmin D hD) (hw D hD))

theorem multiplicity_pos {R : ℕ} (hR : 3 ≤ R) : 0 < multiplicity R :=
  Nat.choose_pos (by omega)

theorem multiplicity_one_le {R : ℕ} (hR : 3 ≤ R) : 1 ≤ multiplicity R := multiplicity_pos hR

/-- All triples of a set through a specified point; the triple need not be a context. -/
def triplesAt (C : Finset V) (x : V) : Finset (Finset V) :=
  (C.powersetCard 3).filter (fun T => x ∈ T)

@[simp] theorem mem_triplesAt {C T : Finset V} {x : V} :
    T ∈ triplesAt C x ↔ T ⊆ C ∧ T.card = 3 ∧ x ∈ T := by
  simp [triplesAt, and_assoc]

theorem card_triplesAt (C : Finset V) (x : V) (hx : x ∈ C) :
    (triplesAt C x).card = (C.card - 1).choose 2 := by
  have he : triplesAt C x = ((C.erase x).powersetCard 2).image (insert x) := by
    ext T
    constructor
    · intro ht
      obtain ⟨hTC, hcard, hxT⟩ := mem_triplesAt.mp ht
      refine mem_image.mpr ⟨T.erase x, mem_powersetCard.mpr ⟨erase_subset_erase x hTC, ?_⟩,
        insert_erase hxT⟩
      rw [card_erase_of_mem hxT, hcard]
    · intro ht
      obtain ⟨S, hS, rfl⟩ := mem_image.mp ht
      obtain ⟨hSC, hcard⟩ := mem_powersetCard.mp hS
      have hxS : x ∉ S := fun hxS => (mem_erase.mp (hSC hxS)).1 rfl
      exact mem_triplesAt.mpr ⟨insert_subset hx (hSC.trans (erase_subset _ _)),
        by simp [card_insert_of_notMem hxS, hcard], mem_insert_self _ _⟩
  rw [he, card_image_iff.mpr, card_powersetCard, card_erase_of_mem hx]
  intro S hS U hU heq
  have hS' := (mem_powersetCard.mp hS).1
  have hU' := (mem_powersetCard.mp hU).1
  have hxS : x ∉ S := fun hs => (mem_erase.mp (hS' hs)).1 rfl
  have hxU : x ∉ U := fun hu => (mem_erase.mp (hU' hu)).1 rfl
  simpa [erase_insert hxS, erase_insert hxU] using congrArg (fun A : Finset V => A.erase x) heq

theorem card_triplesAt_le {C : Finset V} {x : V} {R : ℕ} (hx : x ∈ C) (hC : C.card ≤ R) :
    (triplesAt C x).card ≤ multiplicity R := by
  rw [card_triplesAt C x hx]
  exact Nat.choose_le_choose 2 (Nat.sub_le_sub_right hC 1)

end TripleCore
