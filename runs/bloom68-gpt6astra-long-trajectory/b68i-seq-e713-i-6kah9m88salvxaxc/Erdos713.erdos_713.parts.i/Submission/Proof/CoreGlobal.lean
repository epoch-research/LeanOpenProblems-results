import Submission.Proof.CoreSunflower

/-! Global weighted incidence, overlap consistency, and the rank-only petal bill. -/
open Finset
open scoped BigOperators

namespace TripleCore
variable {V : Type*} [DecidableEq V]

noncomputable def load (F : Finset (Finset V)) (w : Finset V → ℝ) (x : V) : ℝ :=
  coreMass F w {x}

noncomputable def localEnergy (F : Finset (Finset V)) (w : Finset V → ℝ) (x : V) : ℝ :=
  energy (containing F {x}) w

/-- Absolute defect restricted to nonempty intersections (N₃+P₃ in a graph). -/
noncomputable def unsignedEnergy (F : Finset (Finset V)) (w : Finset V → ℝ) : ℝ :=
  ∑ C ∈ F, ∑ D ∈ F, if (C ∩ D).Nonempty then gap C D * w C * w D else 0

variable {F : Finset (Finset V)} {w : Finset V → ℝ}

theorem load_nonneg (hw : ∀ C ∈ F, 0 ≤ w C) (x : V) : 0 ≤ load F w x :=
  coreMass_nonneg hw _

theorem localEnergy_nonneg (hw : ∀ C ∈ F, 0 ≤ w C) (x : V) : 0 ≤ localEnergy F w x :=
  energy_nonneg (fun C hC => hw C (mem_containing.mp hC).1)

theorem unsignedEnergy_nonneg (hw : ∀ C ∈ F, 0 ≤ w C) : 0 ≤ unsignedEnergy F w := by
  apply sum_nonneg
  intro C hC
  apply sum_nonneg
  intro D hD
  split_ifs
  · exact mul_nonneg (mul_nonneg (gap_nonneg _ _) (hw C hC)) (hw D hD)
  · exact le_rfl

theorem coreMass_le_load (hw : ∀ C ∈ F, 0 ≤ w C) {T : Finset V} {x : V} (hx : x ∈ T) :
    coreMass F w T ≤ load F w x := coreMass_antitone hw (singleton_subset_iff.mpr hx)

theorem coreMass_local {T : Finset V} {x : V} (hx : x ∈ T) :
    coreMass (containing F {x}) w T = coreMass F w T := by
  simp only [coreMass, containing_containing]
  rw [union_eq_right.mpr (singleton_subset_iff.mpr hx)]

/-- Exact finite incidence Fubini, on any finite subset of original vertices. -/
theorem sum_load (A : Finset V) :
    (∑ x ∈ A, load F w x) = ∑ C ∈ F, ((A ∩ C).card : ℝ) * w C := by
  simp only [load, coreMass, mass, containing, sum_filter, singleton_subset_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  rw [← sum_filter]
  have he : A.filter (fun x => x ∈ C) = A ∩ C := by ext; simp
  rw [he]
  simp

/-- Inclusion-exclusion lower bound for two candidate core masses through z. -/
theorem coreMass_union_lower (hw : ∀ C ∈ F, 0 ≤ w C) {T U : Finset V} {z : V}
    (hzT : z ∈ T) (hzU : z ∈ U) :
    coreMass F w T + coreMass F w U ≤ load F w z + coreMass F w (T ∪ U) := by
  simp only [coreMass, load, mass, containing, sum_filter, singleton_subset_iff,
    union_subset_iff, ← sum_add_distrib]
  apply sum_le_sum
  intro C hC
  have hwC := hw C hC
  by_cases ht : T ⊆ C <;> by_cases hu : U ⊆ C
  · simp [ht, hu, ht hzT]
  · simp [ht, hu, ht hzT]
  · simp [ht, hu, hu hzU]
  · simp only [ht, hu, and_self, if_false, add_zero]
    split_ifs <;> positivity

/-- A core of size ≥4 through z pays its entire squared mass in local energy. -/
theorem large_core_sq_le_localEnergy (hw : ∀ C ∈ F, 0 ≤ w C)
    {T : Finset V} {z : V} (hz : z ∈ T) (hT : 4 ≤ T.card) :
    (coreMass F w T)^2 ≤ localEnergy F w z := by
  have hsub : containing F T ⊆ containing F {z} := by
    intro C hC
    exact mem_containing.mpr ⟨(mem_containing.mp hC).1,
      singleton_subset_iff.mpr ((mem_containing.mp hC).2 hz)⟩
  have hm := energy_mono (fun C hC => hw C (mem_containing.mp hC).1) hsub
  apply le_trans _ hm
  rw [coreMass, pow_two, mass_pair]
  apply sum_le_sum
  intro C hC
  apply sum_le_sum
  intro D hD
  have hh : 4 ≤ (C ∩ D).card := hT.trans
    (card_le_card (subset_inter (mem_containing.mp hC).2 (mem_containing.mp hD).2))
  have hg := one_le_gap (show (C ∩ D).card ≠ 3 by omega)
  have hc := hw C (mem_containing.mp hC).1
  have hd := hw D (mem_containing.mp hD).1
  calc
    _ = 1 * w C * w D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hc) hd

theorem four_le_union_of_distinct_triples {T U : Finset V}
    (hT : T.card = 3) (hU : U.card = 3) (hne : T ≠ U) : 4 ≤ (T ∪ U).card := by
  by_contra h
  have heT : T = T ∪ U := eq_of_subset_of_card_le subset_union_left (by omega)
  have heU : U = T ∪ U := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hne (heT.trans heU.symm)

/-- Exceptional petals are charged to actual-vertex load, never to context multiplicity. -/
theorem petal_incidence_charge (hw : ∀ C ∈ F, 0 ≤ w C) {R : ℕ}
    (hr : ∀ C ∈ F, C.card ≤ R) (W B : Finset V) (τ : V → Finset V)
    (hx : ∀ x ∈ W, x ∈ τ x) (hmeets : ∀ x ∈ W, (τ x ∩ B).Nonempty) :
    (∑ x ∈ W, coreMass F w (τ x)) ≤ (R : ℝ) * ∑ z ∈ B, load F w z := by
  rw [sum_load, mul_sum]
  simp only [coreMass, mass, containing, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro C hC
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  have hc : (W.filter (fun x => τ x ⊆ C)).card ≤ R := by
    apply le_trans _ (hr C hC)
    apply card_le_card
    intro x hx'
    exact (mem_filter.mp hx').2 (hx x (mem_filter.mp hx').1)
  have hnum : ((W.filter (fun x => τ x ⊆ C)).card : ℝ) ≤ (R : ℝ) * (B ∩ C).card := by
    by_cases hn : (W.filter (fun x => τ x ⊆ C)).Nonempty
    · obtain ⟨x, hxc⟩ := hn
      obtain ⟨z, hz⟩ := hmeets x (mem_filter.mp hxc).1
      have hzBC : z ∈ B ∩ C := mem_inter.mpr ⟨(mem_inter.mp hz).2,
        (mem_filter.mp hxc).2 (mem_inter.mp hz).1⟩
      have hcR : ((W.filter (fun x => τ x ⊆ C)).card : ℝ) ≤ R := by exact_mod_cast hc
      have hcB : (1 : ℝ) ≤ (B ∩ C).card := by exact_mod_cast (card_pos.mpr ⟨z, hzBC⟩)
      have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      nlinarith
    · simp only [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
      positivity
  calc
    _ ≤ ((R : ℝ) * (B ∩ C).card) * w C := mul_le_mul_of_nonneg_right hnum (hw C hC)
    _ = _ := by ring

section FiniteVertices
variable [Fintype V]

/-- Original-vertex variance; no removal of isolates. -/
noncomputable def variance (F : Finset (Finset V)) (w : Finset V → ℝ) (μ : ℝ) : ℝ :=
  ∑ x : V, (load F w x - μ)^2

/-- The precise good set of R97 §4, including both near-regularity bounds. -/
noncomputable def goodVertices (F : Finset (Finset V)) (w : Finset V → ℝ) (R : ℕ) (μ : ℝ) : Finset V :=
  univ.filter (fun x => 7 * μ / 8 ≤ load F w x ∧ load F w x ≤ 9 * μ / 8 ∧
    localEnergy F w x ≤ μ^2 / (24 * R * (multiplicity R : ℝ)^2))

@[simp] theorem mem_goodVertices {R : ℕ} {μ : ℝ} {x : V} :
    x ∈ goodVertices F w R μ ↔ 7 * μ / 8 ≤ load F w x ∧ load F w x ≤ 9 * μ / 8 ∧
      localEnergy F w x ≤ μ^2 / (24 * R * (multiplicity R : ℝ)^2) := by
  classical
  simp [goodVertices]

/-- Counting each intersection point, with the original diagonal terms. -/
theorem sum_localEnergy :
    (∑ x : V, localEnergy F w x) =
      ∑ C ∈ F, ∑ D ∈ F, ((C ∩ D).card : ℝ) * (gap C D * w C * w D) := by
  simp only [localEnergy, energy, containing, sum_filter, singleton_subset_iff]
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  have hexpand (x : V) :
      (if x ∈ C then ∑ D ∈ F, if x ∈ D then gap C D * w C * w D else 0 else 0) =
        ∑ D ∈ F, if x ∈ C ∧ x ∈ D then gap C D * w C * w D else 0 := by
    by_cases hx : x ∈ C <;> simp [hx]
  simp_rw [hexpand]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [← sum_filter]
  have he : univ.filter (fun x => x ∈ C ∧ x ∈ D) = C ∩ D := by ext; simp
  rw [he]
  simp

/-- Sum of local energies ≤ R times the unsigned ordered overlap energy. -/
theorem sum_localEnergy_le (hw : ∀ C ∈ F, 0 ≤ w C) {R : ℕ}
    (hr : ∀ C ∈ F, C.card ≤ R) :
    (∑ x : V, localEnergy F w x) ≤ (R : ℝ) * unsignedEnergy F w := by
  rw [sum_localEnergy, unsignedEnergy, mul_sum]
  apply sum_le_sum
  intro C hC
  rw [mul_sum]
  apply sum_le_sum
  intro D hD
  by_cases hn : (C ∩ D).Nonempty
  · rw [if_pos hn]
    have hc : ((C ∩ D).card : ℝ) ≤ R := by exact_mod_cast (card_le_card inter_subset_left).trans (hr C hC)
    exact mul_le_mul_of_nonneg_right hc
      (mul_nonneg (mul_nonneg (gap_nonneg _ _) (hw C hC)) (hw D hD))
  · rw [if_neg hn]
    simp [not_nonempty_iff_eq_empty.mp hn]

end FiniteVertices
end TripleCore
