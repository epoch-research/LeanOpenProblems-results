import Submission.HN.RepairCircle

/-! # Canonical independent palette

First disjoint the positive supports in label order, then take their density-one
representatives. The order of these operations makes the resulting palette
already disjoint and invariant under changes to the weights on area-null sets.
It will also let the total coloring preserve every palette point.
-/

namespace HN.Repair
open Metric Set Filter MeasureTheory
open scoped Topology ENNReal

lemma densityOne_mono {A B : Set Plane} (hab : A ⊆ B) : densityOne A ⊆ densityOne B := by
  intro x hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hx tendsto_const_nhds
    (mass_mono hab x) (mass_le_one B x)

lemma densityOne_congr {A B : Set Plane} (h : A =ᵐ[volume] B) : densityOne A = densityOne B := by
  have he : mass A = mass B := funext fun x ↦ funext (mass_congr_ae h x)
  simp only [densityOne, he]

lemma densityOne_idem {A : Set Plane} (hm : NullMeasurableSet A volume) :
    densityOne (densityOne A) = densityOne A := densityOne_congr (densityOne_ae_eq hm)

lemma disjoint_densityOne {A B : Set Plane} (ha : NullMeasurableSet A volume) (hd : Disjoint A B) :
    Disjoint (densityOne A) (densityOne B) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h : x ∈ densityOne Aᶜ := densityOne_mono (fun z hz hz' ↦ disjoint_left.mp hd hz' hz) hy
  exact zero_ne_one (tendsto_nhds_unique (tendsto_mass_compl_zero ha hx) h)

/-- Least positive label, no arbitrary label assigned when all weights vanish. -/
noncomputable def leastPositive (w : Ink → Plane → ℝ) : Ink → Set Plane :=
  disjointed (fun i ↦ {x | 0 < w i x})

lemma leastPositive_subset (w : Ink → Plane → ℝ) (i : Ink) : leastPositive w i ⊆ {x | 0 < w i x} :=
  disjointed_subset _ _

lemma measurableSet_leastPositive {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i)) (i : Ink) :
    MeasurableSet (leastPositive w i) := by
  rw [leastPositive, disjointed_eq_inter_compl]
  exact (measurableSet_lt measurable_const (hm i)).inter (.iInter fun j ↦
    .iInter fun _ ↦ (measurableSet_lt measurable_const (hm j)).compl)

lemma ae_mem_leastPositive {w : Ink → Plane → ℝ} (hs : ∀ᵐ x ∂volume, ∑ i, w i x = 1) :
    ∀ᵐ x ∂volume, ∃ i, x ∈ leastPositive w i := by
  filter_upwards [hs] with x hx
  have hpos : ∃ i, 0 < w i x := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ hn i)
    linarith
  apply mem_iUnion.mp
  rw [leastPositive, iUnion_disjointed]
  exact mem_iUnion.mpr hpos

/-- Canonical disjoint density-one sets. -/
noncomputable def palette (w : Ink → Plane → ℝ) (i : Ink) := densityOne (leastPositive w i)

/-- A Borel proper partial coloring, covering conull; each class has the same
area in every disk as the corresponding least-positive class. -/
theorem palette_spec {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∀ᵐ x ∂volume, w i x ∈ Icc 0 1) (hs : ∀ᵐ x ∂volume, ∑ i, w i x = 1)
    (hz : ∀ i, ∀ᵐ x ∂volume, w i x * circ (w i) 1 x = 0) :
    (∀ i, MeasurableSet (palette w i)) ∧ Pairwise (fun i j ↦ Disjoint (palette w i) (palette w j)) ∧
    (∀ i, Independent (palette w i)) ∧ (∀ᵐ x ∂volume, ∃ i, x ∈ palette w i) ∧
    (∀ i, palette w i =ᵐ[volume] leastPositive w i) := by
  have hm' (i) := (measurableSet_leastPositive hm i).nullMeasurableSet (μ := volume)
  have heq (i) : palette w i =ᵐ[volume] leastPositive w i := densityOne_ae_eq (hm' i)
  refine ⟨fun i ↦ measurableSet_densityOne _, fun i j hij ↦ disjoint_densityOne (hm' i)
    (disjoint_disjointed _ hij), ?_, ?_, heq⟩
  · intro i x hx y hy
    have hsub := densityOne_mono (leastPositive_subset w i)
    exact independent_positive_densityOne (hm i) (hb i) (hz i) (hsub hx) (hsub hy)
  · filter_upwards [ae_all_iff.mpr heq, ae_mem_leastPositive hs] with x hx hx'
    obtain ⟨i, hi⟩ := hx'
    exact ⟨i, (hx i).mpr hi⟩

end HN.Repair
