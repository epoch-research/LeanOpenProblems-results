import Submission.HN12.CycleShapes
import Submission.HNTemp.SelfGap15

/-! # Exact angle masks of a stabilized cycle shape

`HNShape.select` uses canonical labels, while `P` and the sampled color use actual hues.
The fibers below live on the original angle space; no measurable representative, change of
coordinates, or limit of the physical coloring is taken here. -/

namespace HNC4Shape
open HNShape Set MeasureTheory Function Filter
open scoped Topology

variable {α ι : Type*}

def quadLabel : Fin 3 → Palette := ![{0, 2}, {1, 3}, {4}]

def triRep : Bool → Hue | false => 3 | true => 4

def state (k : Kind) (σ : Equiv.Perm Hue) (P : ℕ → α → Palette) (q : Palette) (n : ℕ) : Set α :=
  {t | select k σ (P n t) = q}

/-- Opposite doublets (indices 0,1) and outside singleton (index 2), in that order. -/
def Qs (σ : Equiv.Perm Hue) (P : ℕ → α → Palette) (i : Fin 3) (n : ℕ) : Set α :=
  state .quad σ P (quadLabel i) n

/-- The triangle has two outside singleton states, false = 3 and true = 4 before applying σ. -/
def Ts (σ : Equiv.Perm Hue) (P : ℕ → α → Palette) (b : Bool) (n : ℕ) : Set α :=
  state .tri σ P {triRep b} n

variable {k : Kind} {σ : Equiv.Perm Hue} {P : ℕ → α → Palette} {n : ℕ} {q : Palette}

/-- This implication is pointwise on the unmodified palette, even when it has extra hues. -/
theorem actual_mem_of_state {t : α} {a : Hue} (ht : t ∈ state k σ P q n) (ha : a ∈ q) :
    σ a ∈ P n t := by
  apply label_select_subset k σ (P n t)
  rw [mem_label, Equiv.symm_apply_apply, show select k σ (P n t) = q from ht]
  exact ha

theorem state_pairwise {l : ι → Palette} (hl : Injective l) :
    Pairwise fun i j => Disjoint (state k σ P (l i) n) (state k σ P (l j) n) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (hl (Eq.trans (Eq.symm hi) hj))

private theorem state_holes {l : ι → Palette} (hl : ∀ p, (∃ i, p = l i) ↔ permits k p) :
    (⋃ i, state k σ P (l i) n)ᶜ = errors k σ (P n) := by
  ext t
  simp only [mem_compl_iff, mem_iUnion, state, errors, mem_ofPred_eq, hl]

theorem Qs_holes (σ : Equiv.Perm Hue) (P : ℕ → α → Palette) (n : ℕ) :
    (⋃ i, Qs σ P i n)ᶜ = errors .quad σ (P n) :=
  state_holes (l := quadLabel) (by decide)

theorem Ts_holes (σ : Equiv.Perm Hue) (P : ℕ → α → Palette) (n : ℕ) :
    (⋃ b, Ts σ P b n)ᶜ = errors .tri σ (P n) :=
  state_holes (l := fun b => {triRep b}) (by decide)

/-- In the triangle case missing *both actual outside hues* is exactly the original shape error. -/
theorem tri_misses (σ : Equiv.Perm Hue) (P : ℕ → α → Palette) (n : ℕ) :
    {t | σ 3 ∉ P n t ∧ σ 4 ∉ P n t} = errors .tri σ (P n) := by
  ext t
  have h : ∀ p : Palette, (3 ∉ p ∧ 4 ∉ p) ↔ ¬ permits .tri (pick .tri p) := by decide
  simpa only [errors, mem_ofPred_eq, select, mem_canon] using h (canon σ (P n t))

/-- For `j = 0,1` retain doublet `j` (false) and the outside singleton (true). -/
def keepIndex (j : Fin 2) : Bool → Fin 3 | false => j.castSucc | true => 2

def quadRep : Fin 3 → Hue := ![0, 1, 4]

def keepHue (σ : Equiv.Perm Hue) (j : Fin 2) (b : Bool) : Hue := σ (quadRep (keepIndex j b))

theorem keepHue_injective (σ : Equiv.Perm Hue) (j : Fin 2) : Injective (keepHue σ j) :=
  σ.injective.comp (show Injective (fun b => quadRep (keepIndex j b)) by decide +revert)

theorem triHue_injective (σ : Equiv.Perm Hue) : Injective (σ ∘ triRep) :=
  σ.injective.comp (show Injective triRep by decide)

theorem keep_mem (j : Fin 2) (b : Bool) {t : α} (ht : t ∈ Qs σ P (keepIndex j b) n) :
    keepHue σ j b ∈ P n t :=
  actual_mem_of_state ht ((by decide : ∀ i, quadRep i ∈ quadLabel i) _)

theorem tri_mem (b : Bool) {t : α} (ht : t ∈ Ts σ P b n) : σ (triRep b) ∈ P n t :=
  actual_mem_of_state ht (Finset.mem_singleton_self _)

variable [MeasurableSpace α] {μ : Measure α}

theorem state_null (hP : AEMeasurable (P n) μ) : NullMeasurableSet (state k σ P q n) μ :=
  (aemeasurable_select μ hP k σ).nullMeasurableSet_preimage (measurableSet_singleton q)

/-- Disjoint mask fibers on the original space, with vanishing measure of the uncovered set. -/
structure Partition (μ : Measure α) (A : ι → ℕ → Set α) : Prop where
  nullMeasurable : ∀ i n, NullMeasurableSet (A i n) μ
  pairwise : ∀ n, Pairwise fun i j => Disjoint (A i n) (A j n)
  holes : Tendsto (fun n => μ.real (⋃ i, A i n)ᶜ) atTop (𝓝 0)

theorem quad_partition (hP : ∀ n, AEMeasurable (P n) μ)
    (he : Tendsto (fun n => μ.real (errors .quad σ (P n))) atTop (𝓝 0)) :
    Partition μ (Qs σ P) :=
  ⟨fun _ n => state_null (hP n), fun _ => state_pairwise (l := quadLabel) (by decide),
   by simpa only [Qs_holes] using he⟩

theorem tri_partition (hP : ∀ n, AEMeasurable (P n) μ)
    (he : Tendsto (fun n => μ.real (errors .tri σ (P n))) atTop (𝓝 0)) :
    Partition μ (Ts σ P) :=
  ⟨fun _ n => state_null (hP n), fun _ => state_pairwise (l := fun b => {triRep b}) (by decide),
   by simpa only [Ts_holes] using he⟩

variable {R : α → α}

private theorem state_rotate (hq : q.Nonempty) (hR : ∀ᵐ t ∂μ, Disjoint (P n t) (P n (R t))) :
    ∀ᵐ t ∂μ, t ∈ state k σ P q n → R t ∉ state k σ P q n := by
  obtain ⟨a, ha⟩ := hq
  filter_upwards [hR] with t ht h₁ h₂
  have hd := disjoint_select (k := k) (σ := σ) ht
  rw [show select k σ (P n t) = q from h₁, show select k σ (P n (R t)) = q from h₂] at hd
  exact Finset.disjoint_left.mp hd ha ha

theorem Qs_rotate (i : Fin 3) (hR : ∀ᵐ t ∂μ, Disjoint (P n t) (P n (R t))) :
    ∀ᵐ t ∂μ, t ∈ Qs σ P i n → R t ∉ Qs σ P i n :=
  state_rotate (q := quadLabel i) (by decide +revert) hR

theorem Ts_rotate (b : Bool) (hR : ∀ᵐ t ∂μ, Disjoint (P n t) (P n (R t))) :
    ∀ᵐ t ∂μ, t ∈ Ts σ P b n → R t ∉ Ts σ P b n :=
  state_rotate (Finset.singleton_nonempty _) hR

variable {F : α × α → Hue}

/-- For a symmetric physical sample, first-endpoint exclusion already gives the second one.
No measurability of `F` is required. -/
theorem avoid_snd_of_swap [SFinite μ] (hs : ∀ p, F p.swap = F p)
    (h : ∀ᵐ p ∂μ.prod μ, F p ∉ P n p.1) : ∀ᵐ p ∂μ.prod μ, F p ∉ P n p.2 := by
  have h' : ∀ᵐ p ∂μ.prod μ, F p.swap ∉ P n p.swap.1 :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.tendsto_ae h
  exact h'.mono fun p hp => (hs p) ▸ hp

/-- On the product of the unlike doublets the actual physical color has to be the fifth. -/
theorem Qs_force_fifth (h₁ : ∀ᵐ p ∂μ.prod μ, F p ∉ P n p.1)
    (h₂ : ∀ᵐ p ∂μ.prod μ, F p ∉ P n p.2) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ Qs σ P 0 n → p.2 ∈ Qs σ P 1 n → F p = σ 4 := by
  have fifth : ∀ a : Hue, a ∉ quadLabel 0 → a ∉ quadLabel 1 → a = 4 := by decide
  filter_upwards [h₁, h₂] with p hp₁ hp₂ hA hB
  have h : σ.symm (F p) = 4 := fifth _
    (fun ha => hp₁ (by simpa only [Equiv.apply_symm_apply] using actual_mem_of_state hA ha))
    (fun hb => hp₂ (by simpa only [Equiv.apply_symm_apply] using actual_mem_of_state hB hb))
  simpa only [Equiv.apply_symm_apply] using congrArg σ h

/-- A single *fixed actual hue* is avoided per retained binary type. -/
theorem keep_avoid (j : Fin 2) (b : Bool) (h : ∀ᵐ p ∂μ.prod μ, F p ∉ P n p.1) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ Qs σ P (keepIndex j b) n → F p ≠ keepHue σ j b :=
  h.mono fun _ hp ht he => hp (he ▸ keep_mem j b ht)

theorem tri_avoid (b : Bool) (h : ∀ᵐ p ∂μ.prod μ, F p ∉ P n p.1) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ts σ P b n → F p ≠ σ (triRep b) :=
  h.mono fun _ hp ht he => hp (he ▸ tri_mem b ht)

/-- Adapter for a binary consumer stated in terms of hits of the *original* palettes.
Use `keep_mem` and the surviving two-state cover, or `tri_mem` and the triangle cover. -/
theorem tendsto_missed_hues [IsFiniteMeasure μ] {B : Bool → ℕ → Set α} {hue : Bool → Hue}
    (hmem : ∀ b n t, t ∈ B b n → hue b ∈ P n t)
    (hc : Tendsto (fun n => μ.real (B false n ∪ B true n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {t | hue false ∉ P n t ∧ hue true ∉ P n t}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) _ hc
  intro n
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro t ht h
  exact h.elim (fun h₁ => ht.1 (hmem false n t h₁)) (fun h₂ => ht.2 (hmem true n t h₂))

/-- Direct hit-mass input for the surviving doublet plus the fifth, after binary collapse. -/
theorem keep_hits [IsFiniteMeasure μ] (j : Fin 2)
    (hc : Tendsto (fun n => μ.real (Qs σ P j.castSucc n ∪ Qs σ P 2 n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {t | keepHue σ j false ∉ P n t ∧ keepHue σ j true ∉ P n t})
      atTop (𝓝 0) :=
  tendsto_missed_hues (B := fun b => Qs σ P (keepIndex j b)) (fun b _ _ => keep_mem j b) hc

end HNC4Shape
