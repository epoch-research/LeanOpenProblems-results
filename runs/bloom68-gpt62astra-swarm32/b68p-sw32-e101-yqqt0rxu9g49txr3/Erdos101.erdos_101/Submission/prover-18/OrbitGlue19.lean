import Submission.GoodReduction

/-!
# Gluing local bases along a lattice orbit

A measurable root event `R` determines `saturation T R` and a measurable site
`firstHit T R` which hits `R` on the saturation. The enumeration is used only
for measurability: the site need not be equivariant. It is the `Away` class of
the selected basis that is equivariant.
-/

namespace E101OrbitGlue

open MeasureTheory Set E101GoodReduction

local notation "Site" => ℤ × ℤ

variable {Ω : Type*}

def saturation (T : Site → Ω → Ω) (R : Set Ω) : Set Ω :=
  {ω | ∃ e : Site, T e ω ∈ R}

variable {T : Site → Ω → Ω} {R : Set Ω}

theorem measurableSet_saturation [MeasurableSpace Ω]
    (hT : ∀ g, Measurable (T g)) (hR : MeasurableSet R) : MeasurableSet (saturation T R) := by
  rw [saturation, ofPred_exists]
  exact MeasurableSet.iUnion fun g ↦ (hT g) hR

theorem subset_saturation (h0 : ∀ ω, T 0 ω = ω) : R ⊆ saturation T R :=
  fun ω hω ↦ ⟨0, by simpa only [h0] using hω⟩

theorem mem_saturation_shift (act : ∀ e s ω, T e (T s ω) = T (e + s) ω) (g : Site) (ω : Ω) :
    T g ω ∈ saturation T R ↔ ω ∈ saturation T R := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e + g, (act e g ω) ▸ he⟩
  · rintro ⟨d, hd⟩
    exact ⟨d - g, by simpa only [act, sub_add_cancel] using hd⟩

private theorem exists_hitIndex (T : Site → Ω → Ω) (R : Set Ω) (ω : Ω) :
    ∃ n : ℕ, T (Denumerable.ofNat Site n) ω ∈ R ∨ ω ∉ saturation T R := by
  by_cases h : ω ∈ saturation T R
  · obtain ⟨e, he⟩ := h
    exact ⟨Encodable.encode e, Or.inl (by simpa only [Denumerable.ofNat_encode] using he)⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
noncomputable def firstHit (T : Site → Ω → Ω) (R : Set Ω) (ω : Ω) : Site :=
  Denumerable.ofNat Site (Nat.find (exists_hitIndex T R ω))

theorem firstHit_mem {ω : Ω} (hω : ω ∈ saturation T R) : T (firstHit T R ω) ω ∈ R := by
  classical
  exact (Nat.find_spec (exists_hitIndex T R ω)).resolve_right (not_not_intro hω)

theorem measurable_firstHit [MeasurableSpace Ω] (hT : ∀ g, Measurable (T g))
    (hR : MeasurableSet R) : Measurable (firstHit T R) := by
  classical
  apply (measurable_of_countable (Denumerable.ofNat Site)).comp
  exact measurable_find (exists_hitIndex T R) fun n ↦
    ((hT (Denumerable.ofNat Site n)) hR).union (measurableSet_saturation hT hR).compl

noncomputable def selectedChart {C : Type*} (T : Site → Ω → Ω) (R : Set Ω) (B : Ω → Site → C)
    (ω : Ω) : C := B ω (firstHit T R ω)

theorem measurable_selectedChart [MeasurableSpace Ω] {C : Type*} [MeasurableSpace C]
    {B : Ω → Site → C} (hT : ∀ g, Measurable (T g)) (hR : MeasurableSet R)
    (hB : ∀ e, Measurable fun ω ↦ B ω e) : Measurable (selectedChart T R B) := by
  have h : Measurable (Function.uncurry B) := measurable_from_prod_countable_left hB
  exact h.comp (measurable_id.prodMk (measurable_firstHit hT hR))

section Bases

variable [MeasurableSpace Ω] {μ : Measure Ω} {P K Γ ι V : Type*}
  [Field K] [LinearOrderedCommGroupWithZero Γ] [AddCommGroup V] [Module K V]

theorem selectedChart_spec (v : P → Valuation K Γ) (S : Finset P)
    (act : ∀ e s ω, T e (T s ω) = T (e + s) ω)
    (B : Ω → Site → Module.Basis ι K V) (A : Site → Ω → V ≃ₗ[K] V)
    (move : ∀ g e, ∀ᵐ ω ∂μ, Away v S (B (T g ω) e) ((B ω (e + g)).map (A g ω)))
    (pair : ∀ᵐ ω ∂μ, ∀ e d, T e ω ∈ R → T d ω ∈ R → Away v S (B ω e) (B ω d)) :
    (∀ᵐ ω ∂μ, ∀ e, T e ω ∈ R → Away v S (selectedChart T R B ω) (B ω e)) ∧
    (∀ g, ∀ᵐ ω ∂μ, ω ∈ saturation T R →
      Away v S ((selectedChart T R B ω).map (A g ω)) (selectedChart T R B (T g ω))) := by
  have atRoot : ∀ᵐ ω ∂μ, ∀ e, T e ω ∈ R → Away v S (selectedChart T R B ω) (B ω e) := by
    filter_upwards [pair] with ω hp e he
    exact hp _ e (firstHit_mem (show ω ∈ saturation T R from ⟨e, he⟩)) he
  refine ⟨atRoot, fun g ↦ ?_⟩
  filter_upwards [atRoot, ae_all_iff.2 (move g)] with ω hc hm hω
  let d := firstHit T R (T g ω)
  have hd : T d (T g ω) ∈ R := firstHit_mem ((mem_saturation_shift act g ω).2 hω)
  have hcomp := hc (d + g) ((act d g ω) ▸ hd)
  have rel : Equivalence (Away (ι := ι) (V := V) v S) := (awaySetoid v S).iseqv
  exact rel.trans ((away_map v S (A g ω) _ _).2 hcomp) (rel.symm (hm d))

theorem orbit_glue [MeasurableSpace (Module.Basis ι K V)]
    (v : P → Valuation K Γ) (S : Finset P)
    (h0 : ∀ ω, T 0 ω = ω) (act : ∀ e s ω, T e (T s ω) = T (e + s) ω)
    (hT : ∀ g, MeasurePreserving (T g) μ μ) (hR : MeasurableSet R)
    (B : Ω → Site → Module.Basis ι K V) (hB : ∀ e, Measurable fun ω ↦ B ω e)
    (A : Site → Ω → V ≃ₗ[K] V)
    (move : ∀ g e, ∀ᵐ ω ∂μ, Away v S (B (T g ω) e) ((B ω (e + g)).map (A g ω)))
    (pair : ∀ᵐ ω ∂μ, ∀ e d, T e ω ∈ R → T d ω ∈ R → Away v S (B ω e) (B ω d)) :
    ∃ X : Set Ω, MeasurableSet X ∧ R ⊆ X ∧ (∀ g ω, T g ω ∈ X ↔ ω ∈ X) ∧
      ∃ chart : Ω → Module.Basis ι K V, Measurable chart ∧
        (∀ᵐ ω ∂μ, ∀ e, T e ω ∈ R → Away v S (chart ω) (B ω e)) ∧
        (∀ g, ∀ᵐ ω ∂μ, ω ∈ X → Away v S ((chart ω).map (A g ω)) (chart (T g ω))) := by
  have hm g := (hT g).measurable
  exact ⟨saturation T R, measurableSet_saturation hm hR, subset_saturation h0,
    mem_saturation_shift act, selectedChart T R B, measurable_selectedChart hm hR hB,
    selectedChart_spec v S act B A move pair⟩

end Bases

section Law

variable [MeasurableSpace Ω] {μ : Measure Ω}

end Law

end E101OrbitGlue
