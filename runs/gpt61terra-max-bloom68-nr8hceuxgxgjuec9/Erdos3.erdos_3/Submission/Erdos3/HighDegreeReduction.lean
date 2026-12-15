import Submission.Erdos3.Equivalence

/-!
# A conditional high-3-AP-degree reduction for the fixed-4 problem

The analytic/colouring estimate that bounds the low-degree error is an
external hypothesis here; no summable error is proved in this file. The
maximum counts high-degree vertices in the ORIGINAL 4-free set, not in the
induced high-degree subset. No declaration in `Submission.Spec` is imported.
-/

namespace Erdos3HighDegree

open Erdos3Reduction

/-- The pair `(a,b)` represents the unique increasing 3-AP
`a, b, b+(b-a)` contained in `F`. -/
def threeAPPairs (F : Finset ℕ) : Finset (ℕ × ℕ) :=
  (F ×ˢ F).filter (fun z => z.1 < z.2 ∧ z.2 + (z.2-z.1) ∈ F)

/-- Every positive-step 3-AP contributes its first two points to the pair set. -/
theorem threeAPPairs_of_ap (F : Finset ℕ) (a d : ℕ) (hd : 0 < d)
    (h0 : a ∈ F) (h1 : a+d ∈ F) (h2 : a+2*d ∈ F) :
    (a, a+d) ∈ threeAPPairs F := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨h0,h1⟩, ?_, ?_⟩
  · omega
  · have heq : a+d + (a+d-a) = a+2*d := by omega
    rwa [heq]

/-- Every enumerated pair determines a positive-step 3-AP in `F`. -/
theorem threeAPPairs_to_ap (F : Finset ℕ) (a b : ℕ)
    (h : (a,b) ∈ threeAPPairs F) :
    0 < b-a ∧ a ∈ F ∧ a+(b-a) ∈ F ∧ a+2*(b-a) ∈ F := by
  obtain ⟨hprod, hab, hc⟩ := Finset.mem_filter.mp h
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  have heq1 : a+(b-a) = b := by omega
  have heq2 : a+2*(b-a) = b+(b-a) := by omega
  exact ⟨by omega, ha, by rwa [heq1], by rwa [heq2]⟩

/-- Number of nontrivial 3-APs of `F` containing `x` in any of the three roles. -/
def threeAPDegree (F : Finset ℕ) (x : ℕ) : ℕ :=
  ((threeAPPairs F).filter (fun z =>
    x = z.1 ∨ x = z.2 ∨ x = z.2 + (z.2-z.1))).card

def lowVertices (F : Finset ℕ) (D : ℕ) : Finset ℕ :=
  F.filter (fun x => threeAPDegree F x ≤ D)

def highVertices (F : Finset ℕ) (D : ℕ) : Finset ℕ :=
  F.filter (fun x => D < threeAPDegree F x)

/-- The low/high classification partitions `F`, with degree measured in `F`. -/
theorem low_high_card (F : Finset ℕ) (D : ℕ) :
    (lowVertices F D).card + (highVertices F D).card = F.card := by
  simpa [lowVertices, highVertices, not_le] using
    (Finset.card_filter_add_card_filter_not (s := F)
      (fun x => threeAPDegree F x ≤ D))

open Classical in
/-- Maximum number of high-degree vertices over 4-AP-free subsets of `[1,N]`. -/
noncomputable def highExtremal (N D : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powerset).filter
    (fun F : Finset ℕ => ¬ standardAP (F : Set ℕ) 4)).sup
      (fun F => (highVertices F D).card)

/-- Any particular 4-free set's high-degree cardinality is below the maximum. -/
theorem high_card_le_extremal (F : Finset ℕ) (N D : ℕ)
    (hsub : F ⊆ Finset.Icc 1 N) (hfree : ¬ standardAP (F : Set ℕ) 4) :
    (highVertices F D).card ≤ highExtremal N D := by
  classical
  unfold highExtremal
  exact Finset.le_sup (f := fun G : Finset ℕ => (highVertices G D).card)
    (b := F) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfree⟩)

/-- The high-degree extremum is at most the full 4-free extremum. -/
theorem highExtremal_le_extremal (N D : ℕ) :
    highExtremal N D ≤ Harmonic.extremal 4 N := by
  classical
  unfold highExtremal
  apply Finset.sup_le
  intro F hF
  have hF' := Finset.mem_filter.mp hF
  have hcard : (highVertices F D).card ≤ F.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact hcard.trans (Harmonic.card_le_extremal F 4 N
    (Finset.mem_powerset.mp hF'.1) hF'.2)

/-- An upper bound for low-degree vertices produces the complementary finite
extremal inequality. The analytic bound on those vertices is not assumed here
without an explicit hypothesis. -/
theorem extremal_le_high_add_error (N D : ℕ) (e : ℝ)
    (hLow : ∀ F : Finset ℕ, F ⊆ Finset.Icc 1 N →
      ¬ standardAP (F : Set ℕ) 4 → (lowVertices F D).card ≤ e) :
    (Harmonic.extremal 4 N : ℝ) ≤ (highExtremal N D : ℝ) + e := by
  obtain ⟨F, hsub, hfree, hcard⟩ := Harmonic.extremal_achieved 4 N (by decide)
  have hh : ((highVertices F D).card : ℝ) ≤ (highExtremal N D : ℝ) := by
    exact_mod_cast high_card_le_extremal F N D hsub hfree
  have hl : ((lowVertices F D).card : ℝ) ≤ e := hLow F hsub hfree
  have hpartition : ((lowVertices F D).card : ℝ) +
      ((highVertices F D).card : ℝ) = (Harmonic.extremal 4 N : ℝ) := by
    exact_mod_cast (low_high_card F D).trans hcard
  linarith

/-- A normalized high-degree extremum at each dyadic scale. -/
noncomputable def highDensity (D : ℕ → ℕ) (j : ℕ) : ℝ :=
  (highExtremal (2^j) (D j) : ℝ) / ((2^j : ℕ) : ℝ)

/-- The high-degree series is pointwise no larger than the 4-free series. -/
theorem highDensity_le_extremalDensity (D : ℕ → ℕ) (j : ℕ) :
    highDensity D j ≤ Harmonic.extremalDensity 4 j := by
  unfold highDensity Harmonic.extremalDensity
  apply div_le_div_of_nonneg_right
  · exact_mod_cast highExtremal_le_extremal (2^j) (D j)
  · positivity

/-- Abstract nonnegative series with a summable one-sided error converge together. -/
theorem summable_iff_of_summable_error (u v e : ℕ → ℝ)
    (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (hlo : ∀ j, u j ≤ v j) (hhi : ∀ j, v j ≤ u j + e j)
    (he : Summable e) : Summable u ↔ Summable v := by
  constructor
  · intro hu
    exact (hu.add he).of_nonneg_of_le hv0 hhi
  · intro hv
    exact hv.of_nonneg_of_le hu0 hlo

/-- If low-degree shell densities have a summable bound, then the fixed-4
harmonic assertion is equivalent to summability of the high-degree extrema.
The existence of such a bound is the separate analytic input. -/
theorem fixedFour_harmonic_iff_highDensity (D : ℕ → ℕ) (error : ℕ → ℝ)
    (herror : Summable error)
    (hLow : ∀ j (F : Finset ℕ), F ⊆ Finset.Icc 1 (2^j) →
      ¬ standardAP (F : Set ℕ) 4 →
      ((lowVertices F (D j)).card : ℝ) / ((2^j : ℕ) : ℝ) ≤ error j) :
    (∀ A : Set ℕ, ¬ standardAP A 4 → Summable (fun a : A => 1 / (a : ℝ))) ↔
      Summable (highDensity D) := by
  have hhi (j : ℕ) : Harmonic.extremalDensity 4 j ≤ highDensity D j + error j := by
    obtain ⟨F, hsub, hfree, hcard⟩ :=
      Harmonic.extremal_achieved 4 (2^j) (by decide)
    have hh : ((highVertices F (D j)).card : ℝ) ≤
        (highExtremal (2^j) (D j) : ℝ) := by
      exact_mod_cast high_card_le_extremal F (2^j) (D j) hsub hfree
    have hpartition : ((lowVertices F (D j)).card : ℝ) +
        ((highVertices F (D j)).card : ℝ) =
          (Harmonic.extremal 4 (2^j) : ℝ) := by
      exact_mod_cast (low_high_card F (D j)).trans hcard
    have hp : (0 : ℝ) ≤ ((2^j : ℕ) : ℝ) := by positivity
    unfold Harmonic.extremalDensity highDensity
    calc
      _ = (((lowVertices F (D j)).card : ℝ) +
            ((highVertices F (D j)).card : ℝ)) / ((2^j : ℕ) : ℝ) := by rw [hpartition]
      _ = ((highVertices F (D j)).card : ℝ) / ((2^j : ℕ) : ℝ) +
            ((lowVertices F (D j)).card : ℝ) / ((2^j : ℕ) : ℝ) := by ring
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hh hp)
        (hLow j F hsub hfree)
  have hseries : Summable (highDensity D) ↔ Summable (Harmonic.extremalDensity 4) :=
    summable_iff_of_summable_error (highDensity D) (Harmonic.extremalDensity 4) error
      (fun j => by unfold highDensity; positivity)
      (fun j => by unfold Harmonic.extremalDensity; positivity)
      (highDensity_le_extremalDensity D) hhi herror
  exact (extremal_density_iff_free_summable 4 (by decide)).symm.trans hseries.symm

#print axioms threeAPPairs_of_ap
#print axioms threeAPPairs_to_ap
#print axioms low_high_card
#print axioms high_card_le_extremal
#print axioms highExtremal_le_extremal
#print axioms extremal_le_high_add_error
#print axioms highDensity_le_extremalDensity
#print axioms summable_iff_of_summable_error
#print axioms fixedFour_harmonic_iff_highDensity

end Erdos3HighDegree
