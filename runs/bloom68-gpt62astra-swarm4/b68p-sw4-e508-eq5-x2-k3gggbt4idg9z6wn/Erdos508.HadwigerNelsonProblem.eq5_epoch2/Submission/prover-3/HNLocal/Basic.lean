import Mathlib

namespace HNLocal
open Set MeasureTheory Filter Metric Complex
open scoped ENNReal Topology
abbrev Ink := Fin 5
abbrev Slot := Fin 6
noncomputable def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
noncomputable def step : ℝ := Real.pi / 3
noncomputable def mass (C : Set ℂ) (p : ℂ) : ℝ := Real.circleAverage (C.indicator (fun _ => (1:ℝ))) p 1
noncomputable def lists (C : Ink → Set ℂ) (p : ℂ) (t : ℝ) : Finset Ink :=
  open Classical in Finset.univ.filter (fun i => mass (C i) (p + phase t) = 0)
def Independent (s : Set ℂ) := ∀ x ∈ s, ∀ y ∈ s, dist x y ≠ 1
structure Core (C : Ink → Set ℂ) : Prop where
  meas : ∀ i, MeasurableSet (C i)
  indep : ∀ i, Independent (C i)
  cover : ∀ᵐ x : ℂ, ∃ i, x ∈ C i
  disj : ∀ i j, i ≠ j → Disjoint (C i) (C j)

def Active (C : Ink → Set ℂ) (p : ℂ) (i : Ink) :=
  ∀ r > 0, ∀ δ > 0, 0 < volume (ball p r ∩ {x | mass (C i) x < δ})
def graph (C : Ink → Set ℂ) (p : ℂ) : SimpleGraph Ink where
  Adj i j := i ≠ j ∧ ∀ r > 0, ∀ δ > 0, 0 < volume (ball p r ∩ {x | mass (C i) x + mass (C j) x < δ})
  symm.symm := by rintro i j ⟨a,b⟩; exact ⟨a.symm, by simpa only [add_comm] using b⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Word (L : ℝ → Finset Ink) (t : ℝ) (w : Slot → Ink) :=
  (∀ j, w j ∈ L (t + (j.val : ℝ) * step)) ∧ ∀ j, w j ≠ w (j+1)
def CanOmit (L : ℝ → Finset Ink) (s : Finset Ink) :=
  ∀ᵐ t : ℝ, ∃ w : Slot → Ink, Word L t w ∧ ∀ j, w j ∉ s

def NoAlt (L : ℝ → Finset Ink) := ∀ a b : Ink, a ≠ b →
  ¬ (∀ᵐ t : ℝ, ∃ w : Slot → Ink, Word L t w ∧ ∀ j, w j = a ∨ w j = b)
def Expose (L : ℝ → Finset Ink) (V : Ink → Prop) (t : ℝ) (i : Ink) :=
  i ∈ L t ∧ ∀ j ∈ L t, j ≠ i → V j
end HNLocal
