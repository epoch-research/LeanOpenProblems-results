import Submission.E101.Linear.MotionMeasurable

/-! # Borel membership in the range of full-parent restrictions

Homogenize a prescribed reading `z` with one extra scalar slot. It extends
if and only if the extra coordinate is *not* in the augmented row span. Thus
even for countably many simultaneous readings, failure of extension has a
finite row obstruction and the restricted space has a measurable graph.
-/

namespace E101.Motion

open LinearMap

noncomputable section

variable {J X T : Type*}

/-- Old slots are `some i`; `none` carries the common homogenizing scalar. -/
def augmentedRows (R : System J X) (a : T → Sparse X) (z : T → ℝ) : System (J ⊕ T) (Option X) :=
  Sum.elim (fun j => (R j).embDomain .some) (fun i => (a i).embDomain .some - z i • coord none)

private theorem pairing_some (w : Option X → ℝ) (b : Sparse X) :
    pairing w (b.embDomain .some) = pairing (w ∘ some) b :=
  Finsupp.linearCombination_embDomain ..

private theorem mem_full_augmented_iff (R : System J X) (a : T → Sparse X) (z : T → ℝ)
    (u : Option X → ℝ) : u ∈ full (augmentedRows R a z) ↔
    u ∘ some ∈ full R ∧ ∀ i, pairing (u ∘ some) (a i) = z i * u none := by
  simp only [mem_full_iff, Sum.forall, augmentedRows, Sum.elim_inl, Sum.elim_inr, pairing_some,
    map_sub, map_smul, pairing_coord, smul_eq_mul, sub_eq_zero]

theorem mem_readRange_iff (R : System J X) (a : T → Sparse X) (z : T → ℝ) :
    z ∈ range (read R a) ↔ coord none ∉ rowSpan (augmentedRows R a z) := by
  classical
  rw [mem_rowSpan_iff, ← vanishes_iff_certificate]
  simp only [pairing_coord, not_forall]
  constructor
  · rintro ⟨w, rfl⟩
    let u (i : Option X) := i.elim 1 w.val
    have hu : u ∈ full (augmentedRows R a (read R a w)) := by
      refine (mem_full_augmented_iff ..).mpr ⟨w.property, fun i => ?_⟩
      change pairing w.val (a i) = read R a w i * 1
      rw [read_apply, mul_one]
    exact ⟨⟨u, hu⟩, one_ne_zero⟩
  · rintro ⟨u, hn⟩
    obtain ⟨hu, ha⟩ := (mem_full_augmented_iff ..).mp u.property
    refine ⟨(u.val none)⁻¹ • (⟨u.val ∘ some, hu⟩ : full R), ?_⟩
    funext i
    rw [map_smul, Pi.smul_apply, read_apply, smul_eq_mul, ha i, mul_comm, mul_assoc,
      mul_inv_cancel₀ hn, mul_one]

/-- An explicit finite obstruction involving the original rows and readings. -/
theorem not_extendible_iff_certificate (R : System J X) (a : T → Sparse X) (z : T → ℝ) :
    z ∉ range (read R a) ↔ ∃ d : (J ⊕ T) →₀ ℝ,
      Finsupp.linearCombination ℝ (augmentedRows R a z) d = coord none := by
  rw [mem_readRange_iff, not_not, mem_rowSpan_iff]

variable {Ω : Type*} [MeasurableSpace Ω] [Countable J] [Countable X] [Countable T]

/-- No choice of an extending motion needs to be measurable. -/
theorem measurable_mem_readRange (R : Ω → System J X) (a : Ω → T → Sparse X) (z : Ω → T → ℝ)
    (hR : MeasurableRows R) (ha : MeasurableRows a) (hz : ∀ i, Measurable fun ω => z ω i) :
    Measurable fun ω => z ω ∈ range (read (R ω) (a ω)) := by
  simp_rw [mem_readRange_iff]
  apply Measurable.not <| measurable_mem_rowSpan _ _ ?_ fun _ => measurable_const
  rintro (j | i) (_ | x) <;>
    simp only [augmentedRows, Sum.elim_inl, Sum.elim_inr, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.embDomain_some_none, Finsupp.embDomain_some_some, smul_eq_mul]
  · exact measurable_const
  · exact hR j x
  · exact measurable_const.sub ((hz i).mul measurable_const)
  · exact (ha i x).sub ((hz i).mul measurable_const)

theorem measurableSet_readGraph (R : Ω → System J X) (a : Ω → T → Sparse X)
    (hR : MeasurableRows R) (ha : MeasurableRows a) :
    MeasurableSet {p : Ω × (T → ℝ) | p.2 ∈ range (read (R p.1) (a p.1))} :=
  (measurable_mem_readRange _ _ _ (fun j i => (hR j i).comp measurable_fst)
    (fun j i => (ha j i).comp measurable_fst) (fun i => (measurable_pi_apply i).comp measurable_snd)).setOf

end

end E101.Motion
