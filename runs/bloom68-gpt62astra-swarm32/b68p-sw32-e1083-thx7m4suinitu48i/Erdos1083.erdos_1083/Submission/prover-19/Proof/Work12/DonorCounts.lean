import Submission.Proof.Work.WeightPrice13

/-! # Counts on the original spans of disjoint donor blocks

When several blocks have the same span, keep that span just once, with weight the
number of donors in all those blocks. Restricting to spans contained in a test flat
then charges only distinct original donors contained in that same flat.
-/

namespace Erdos1083.Pad12.Donor
open PolarClaims5 Finset
open Module (finrank)

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Sum the populations of disjoint blocks inside a single finite reservoir. -/
theorem sum_card_le {α : Type*} {I : Finset ι} {F : ι → Finset α} {A : Finset α}
    (hd : (I : Set ι).PairwiseDisjoint F) (hA : ∀ i ∈ I, F i ⊆ A) :
    ∑ i ∈ I, (F i).card ≤ A.card := by
  classical
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr hA)

open Classical in
/-- Number of original donors at a coalesced span. -/
noncomputable def mass (I : Finset ι) (F : ι → Finset (Space V)) (T : Space V) : ℕ :=
  ∑ i ∈ I with (F i).sup id = T, (F i).card

/-- A set of coalesced spans can charge only the donors in its contributing blocks. -/
private theorem sum_mass_le (I : Finset ι) (F : ι → Finset (Space V))
    (hd : (I : Set ι).PairwiseDisjoint F) (S A : Finset (Space V))
    (ha : ∀ i ∈ I, (F i).sup id ∈ S → F i ⊆ A) :
    ∑ T ∈ S, mass I F T ≤ A.card := by
  classical
  unfold mass
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_card_le (hd.subset (filter_subset _ _)) fun i hi =>
    ha i (mem_filter.mp hi).1 (mem_filter.mp hi).2

open Classical in
/-- Coalescing preserves the total with any span-dependent incidence cost. -/
theorem sum_mass_mul (I : Finset ι) (F : ι → Finset (Space V)) (cost : Space V → ℕ) :
    ∑ T ∈ I.image (fun i => (F i).sup id), mass I F T * cost T =
      ∑ i ∈ I, (F i).card * cost ((F i).sup id) := by
  classical
  let g (i : ι) := (F i).sup id
  change ∑ T ∈ I.image g, (∑ i ∈ I with g i = T, (F i).card) * cost T = _
  simp_rw [sum_mul]
  refine (sum_congr rfl fun T _ => sum_congr rfl fun i hi =>
    congrArg ((F i).card * ·) (congrArg cost (mem_filter.mp hi).2.symm)).trans ?_
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi)
    (fun i => (F i).card * cost (g i))

/-- Admissibility in either terminal mode passes from a donor to any larger span. -/
theorem admissible_above {m : Mode} {P B : ℕ} {Q : QuadraticForm ℝ V}
    {X Z : Finset (Space (Dual V))} (hA : Admissible m P B Q X)
    (hZ : ∀ T ∈ Z, ∃ U ∈ X, U ≤ T) : Admissible m P B Q Z := by
  cases m with
  | witt =>
    refine ⟨hA.1, hA.2.imp_right ?_⟩
    intro h T hT hle
    obtain ⟨U, hU, hu⟩ := hZ T hT
    exact h U hU (hu.trans hle)
  | neg =>
    refine ⟨hA.1, hA.2.1, ?_⟩
    intro T hT
    obtain ⟨U, hU, hu⟩ := hZ T hT
    obtain ⟨v, hv, hvU⟩ := hA.2.2 U hU
    exact ⟨v, hv, hu hvU⟩

variable [FiniteDimensional ℝ V]

/-- Two distinct equal-rank donors force a genuine strict rank increase. -/
theorem span_rank_gt {D : Finset (Space V)} {e : ℕ} (hD : 2 ≤ D.card)
    (hlin : ∀ U ∈ D, LinearCarrier e U) : e + 1 < finrank ℝ (D.sup id : Space V) := by
  obtain ⟨U, hU, W, hW, hne⟩ := one_lt_card.mp hD
  by_contra! h
  have eq (A : Space V) (ha : A ∈ D) : A = D.sup id := by
    apply Submodule.eq_of_le_of_finrank_le (Finset.le_sup (f := id) ha)
    exact h.trans_eq (show finrank ℝ A = e + 1 from hlin A ha).symm
  exact hne ((eq U hU).trans (eq W hW).symm)

open Classical in
/-- Normalize at the rank increment `t-e`. Every positive-exponent cap for the
weighted sites is the corresponding parent cap, divided by this one normalizer.
The exponent-zero cap instead counts distinct equal-rank spans. -/
theorem weighted_spans {P e t R : ℕ} {X : Finset (Space V)} (het : e < t) (ht : t < P)
    (hR : 1 ≤ R) (hX : Good LinearCarrier P e R X)
    (I : Finset ι) (F : ι → Finset (Space V)) (hsub : ∀ i ∈ I, F i ⊆ X)
    (hpop : ∀ i ∈ I, 1 ≤ (F i).card) (hd : (I : Set ι).PairwiseDisjoint F)
    (hr : ∀ i ∈ I, LinearCarrier t ((F i).sup id)) :
    GoodSample13.WeightedGood LinearCarrier P t R 1 P (I.image fun i => (F i).sup id)
      (fun T => (mass I F T : ℝ) / (R ^ (t-e) : ℕ)) := by
  classical
  let Z := I.image fun i => (F i).sup id
  have hlin (T) (hT : T ∈ Z) : finrank ℝ T = t + 1 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hT
    exact hr i hi
  have htotal := sum_card_le hd hsub
  have hraw : Z.card ≤ R^P := calc
    Z.card ≤ I.card := card_image_le
    _ = ∑ _i ∈ I, 1 := by simp
    _ ≤ ∑ i ∈ I, (F i).card := sum_le_sum hpop
    _ ≤ X.card := htotal
    _ ≤ R^(P-e) := hX.size
    _ ≤ R^P := Nat.pow_le_pow_right hR (Nat.sub_le P e)
  have hlocal (J : Space V) : (∑ T ∈ inside Z J, mass I F T) ≤ (inside X J).card := by
    apply sum_mass_le I F hd
    intro i hi hT U hU
    exact mem_inside.mpr ⟨hsub i hi hU,
      (Finset.le_sup (f := id) hU).trans (mem_inside.mp hT).2⟩
  apply WeightPrice13.of_counts (R^(t-e)) (pow_pos hR _) (mass I F) _ _ _ hraw
  · calc
      (∑ T ∈ Z, mass I F T) ≤ X.card := sum_mass_le I F hd Z X (fun i hi _ => hsub i hi)
      _ ≤ R^(P-e) := hX.size
      _ = _ := by rw [mul_one, ← pow_add, show t-e+(P-t) = P-e by omega]
  · intro l htl hl J hJ
    calc
      (∑ T ∈ inside Z J, mass I F T) ≤ (inside X J).card := hlocal J
      _ ≤ R^(l-e) := hX.cap l (het.trans htl).le hl J hJ
      _ = _ := by rw [mul_one, ← pow_add, show t-e+(l-t) = l-e by omega]
  · intro T hT
    calc
      mass I F T ≤ ∑ U ∈ inside Z T, mass I F U :=
        single_le_sum (fun i _ => Nat.zero_le (mass I F i)) (mem_inside.mpr ⟨hT, le_rfl⟩)
      _ ≤ (inside X T).card := hlocal T
      _ ≤ R^(t-e) := hX.cap t het.le ht T (hlin T hT)
  · exact hlin
  · intro J hJ
    have eq (T) (hT : T ∈ inside Z J) : T = J :=
      Submodule.eq_of_le_of_finrank_eq (mem_inside.mp hT).2
        ((hlin T (mem_inside.mp hT).1).trans (show finrank ℝ J = t+1 from hJ).symm)
    exact card_le_one.mpr fun U hU W hW => (eq U hU).trans (eq W hW).symm

end Erdos1083.Pad12.Donor
