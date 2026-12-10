import FormalConjecturesUtil

/-! # Finite counting of exceptional rectangles with small same-color overlaps

This file is independent of the geometric constructions. It analyzes one merge, including
separately colored classes of exceptional generators and a mask on actual edges.
-/

open Finset

namespace Erdos1083.CliqueMerge

variable {ι X Y : Type*} [DecidableEq ι] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq ι] in
private theorem sum_degree (I : Finset ι) (P : Finset X) (C : ι → Finset X)
    (hCP : ∀ i ∈ I, C i ⊆ P) :
    (∑ x ∈ P, (I.filter fun i => x ∈ C i).card) = ∑ i ∈ I, (C i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (hCP i hi)]

omit [DecidableEq ι] in
private theorem sum_sq_degree (I : Finset ι) (P : Finset X) (C : ι → Finset X)
    (hCP : ∀ i ∈ I, C i ⊆ P) :
    (∑ x ∈ P, (I.filter fun i => x ∈ C i).card ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, (C i ∩ C j).card := by
  simp_rw [card_filter, sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ x ∈ P, if x ∈ C i ∩ C j then 1 else (0:ℕ) := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ C i <;> simp [hx]
    _ = (C i ∩ C j).card := by
      rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr ((Finset.inter_subset_left).trans (hCP i hi))]

/-- Cauchy--Schwarz in the incidence matrix, separating its diagonal from the overlap cap. -/
theorem packing_moment (I : Finset ι) (P : Finset X) (C : ι → Finset X) (q : ℕ)
    (hP : ∀ i ∈ I, C i ⊆ P) (hq : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (C i ∩ C j).card ≤ q) :
    (∑ i ∈ I, (C i).card)^2 ≤ P.card * ((∑ i ∈ I, (C i).card) + I.card^2 * q) := by
  have h := sq_sum_le_card_mul_sum_sq (s := P) (f := fun x => (I.filter fun i => x ∈ C i).card)
  rw [sum_degree I P C hP, sum_sq_degree I P C hP, Nat.cast_id] at h
  refine h.trans <| Nat.mul_le_mul_left _ ?_
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if j = i then (C i).card else 0) + q) := by
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
        by_cases hij : i = j
        · subst j; simp
        · simpa [Ne.symm hij] using hq i hi j hj hij
    _ = _ := by
      simp [sum_add_distrib, sq, mul_assoc]

/-- Rich sets with pair intersections at most `q` have total mass at most `2 * |P|`, once
`k^2 ≥ 2 * |P| * q`. Together with the lower richness this bounds the list length. -/
theorem packing (I : Finset ι) (P : Finset X) (C : ι → Finset X) (q k : ℕ)
    (hP : ∀ i ∈ I, C i ⊆ P) (hq : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (C i ∩ C j).card ≤ q)
    (hk : ∀ i ∈ I, k ≤ (C i).card) (hs : 2 * P.card * q ≤ k^2) :
    (∑ i ∈ I, (C i).card) ≤ 2 * P.card ∧ I.card * k ≤ 2 * P.card := by
  have h := packing_moment I P C q hP hq
  set S := ∑ i ∈ I, (C i).card
  have h₁ : I.card * k ≤ S := by simpa [S] using Finset.sum_le_sum hk
  have h₂ : (2 * P.card * q) * I.card^2 ≤ S^2 := calc
    _ ≤ k^2 * I.card^2 := Nat.mul_le_mul_right _ hs
    _ = (I.card * k)^2 := by ring
    _ ≤ S^2 := Nat.pow_le_pow_left h₁ _
  have h₃ : S * S ≤ 2 * P.card * S := by nlinarith only [h, h₂]
  have h₄ : S ≤ 2 * P.card := by
    rcases Nat.eq_zero_or_pos S with hs0|hs0
    · simp [hs0]
    · exact Nat.le_of_mul_le_mul_right h₃ hs0
  exact ⟨h₄, h₁.trans h₄⟩


variable {κ : Type*} [DecidableEq κ]

/-- One overlap cap within each of a finite list of colors is enough. -/
theorem colored_packing (J : Finset ι) (P : Finset X) (A : ι → Finset X)
    (color : ι → κ) (colors : Finset κ) (q k : ℕ)
    (hcol : ∀ i ∈ J, color i ∈ colors) (hP : ∀ i ∈ J, A i ⊆ P)
    (hq : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → color i = color j → (A i ∩ A j).card ≤ q)
    (hk : ∀ i ∈ J, k ≤ (A i).card) (hs : 2 * P.card * q ≤ k ^ 2) :
    (∑ i ∈ J, (A i).card) ≤ colors.card * (2 * P.card) ∧
      J.card * k ≤ colors.card * (2 * P.card) := by
  have h₁ : (∑ i ∈ J, (A i).card) ≤ colors.card * (2 * P.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to hcol]
    calc
      _ ≤ ∑ _c ∈ colors, 2 * P.card := by
        refine sum_le_sum fun c _ => (packing _ P A q k ?_ ?_ ?_ hs).1
        · exact fun i hi => hP i (mem_filter.mp hi).1
        · exact fun i hi j hj hij => hq i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
            ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
        · exact fun i hi => hk i (mem_filter.mp hi).1
      _ = _ := by simp
  exact ⟨h₁, (show J.card * k ≤ ∑ i ∈ J, (A i).card by simpa using sum_le_sum hk).trans h₁⟩

/-- The list returned to the parent keeps only rectangles that are rich on both sides. -/
def bothRich (J : Finset ι) (A : ι → Finset X) (B : ι → Finset Y) (k l : ℕ) : Finset ι :=
  J.filter fun i => k ≤ (A i).card ∧ l ≤ (B i).card

omit [DecidableEq ι] [DecidableEq X] [DecidableEq Y] in
@[simp] theorem mem_bothRich {J : Finset ι} {A : ι → Finset X} {B : ι → Finset Y} {k l : ℕ} {i : ι} :
    i ∈ bothRich J A B k l ↔ i ∈ J ∧ k ≤ (A i).card ∧ l ≤ (B i).card := mem_filter

omit [DecidableEq X] [DecidableEq Y] in
/-- If either richness test fails, the areas can be charged just to list length and the
separately packed total masses of the rich sides. This allows heavily overlapping rectangles. -/
theorem light_area (J : Finset ι) (A : ι → Finset X) (B : ι → Finset Y)
    (k l u v : ℕ) (hu : (∑ i ∈ J with k ≤ (A i).card, (A i).card) ≤ u)
    (hv : (∑ i ∈ J with l ≤ (B i).card, (B i).card) ≤ v) :
    (∑ i ∈ J \ bothRich J A B k l, (A i).card * (B i).card) ≤
      J.card * (k * l) + u * l + v * k := by
  let f := fun i => k * l + (if k ≤ (A i).card then (A i).card * l else 0) +
    (if l ≤ (B i).card then (B i).card * k else 0)
  calc
    _ ≤ ∑ i ∈ J \ bothRich J A B k l, f i := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hij, hi'⟩ := mem_sdiff.mp hi
      rw [mem_bothRich] at hi'
      by_cases hi1 : k ≤ (A i).card
      · have hi2 : ¬l ≤ (B i).card := fun h => hi' ⟨hij, hi1, h⟩
        have := Nat.mul_le_mul_left (A i).card (le_of_not_ge hi2)
        simpa [f, hi1, hi2] using this.trans (Nat.le_add_left _ (k*l))
      · by_cases hi2 : l ≤ (B i).card
        · have := Nat.mul_le_mul_right (B i).card (le_of_not_ge hi1)
          calc
            _ ≤ (B i).card * k := by simpa [mul_comm] using this
            _ ≤ _ := by simp [f, hi1, hi2]
        · exact (Nat.mul_le_mul (le_of_not_ge hi1) (le_of_not_ge hi2)).trans (by simp [f, hi1, hi2])
    _ ≤ ∑ i ∈ J, f i := sum_le_sum_of_subset sdiff_subset
    _ = J.card * (k * l) + (∑ i ∈ J with k ≤ (A i).card, (A i).card) * l +
        (∑ i ∈ J with l ≤ (B i).card, (B i).card) * k := by
      simp [f, sum_add_distrib, Finset.sum_mul, sum_filter]
    _ ≤ _ := by gcongr

/-- Edges in a selected mask need not form rectangles. The part covered by the incoming list
but not covered by the returned list is bounded by the sum of light areas. -/
theorem masked_union (E : Finset (X × Y)) (J H : Finset ι) (A : ι → Finset X) (B : ι → Finset Y) :
    ((E ∩ J.biUnion (fun i => A i ×ˢ B i)) \ H.biUnion (fun i => A i ×ˢ B i)).card ≤
      ∑ i ∈ J \ H, (A i).card * (B i).card := by
  let r := fun i => A i ×ˢ B i
  refine (card_le_card (show (E ∩ J.biUnion r) \ H.biUnion r ⊆ (J \ H).biUnion r from ?_)).trans ?_
  · intro e he
    obtain ⟨heJ, heH⟩ := mem_sdiff.mp he
    obtain ⟨i, hi, hri⟩ := mem_biUnion.mp (mem_inter.mp heJ).2
    exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi, fun h => heH <| mem_biUnion.mpr ⟨i, h, hri⟩⟩, hri⟩
  · simpa [r] using (Finset.card_biUnion_le (s := J \ H) (t := r))


/-- Parent-scale information for one color of labels. `a` is the lower-richness unit. For
labels of order `e` and dimension `d`, the application has `a = R^(d-e-1)`; when `a=1`
the same-color intersections can be empty. -/
structure SideBounds (J : Finset ι) (P : Finset X) (A : ι → Finset X) (color : ι → κ)
    (R a : ℕ) : Prop where
  subset_of_mem : ∀ i ∈ J, A i ⊆ P
  population : P.card ≤ R * a
  overlap : ∃ q : ℕ, R*q ≤ a ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → color i = color j → (A i ∩ A j).card ≤ q

omit [DecidableEq ι] [DecidableEq κ] in
theorem SideBounds.of_subset {I J : Finset ι} {P : Finset X} {A : ι → Finset X} {color : ι → κ}
    {R a : ℕ} (h : SideBounds J P A color R a) (hIJ : I ⊆ J) : SideBounds I P A color R a := by
  obtain ⟨q, hq, hq'⟩ := h.overlap
  exact ⟨fun i hi => h.subset_of_mem i (hIJ hi), h.population,
    q, hq, fun i hi j hj hij hχ => hq' i (hIJ hi) j (hIJ hj) hij hχ⟩

theorem SideBounds.of_rich {J : Finset ι} {P : Finset X} {A : ι → Finset X} {color : ι → κ}
    {R a : ℕ} (h : SideBounds J P A color R a) (colors : Finset κ)
    (hc : ∀ i ∈ J, color i ∈ colors) (hR : ∀ i ∈ J, 2*a ≤ (A i).card) :
    (∑ i ∈ J, (A i).card) ≤ 2 * colors.card * R * a ∧
      J.card * (2*a) ≤ 2 * colors.card * R * a := by
  obtain ⟨q, hq, hq'⟩ := h.overlap
  have hsq : 2 * P.card * q ≤ (2*a)^2 := calc
    _ ≤ 2 * (R*a) * q := by gcongr; exact h.population
    _ = 2 * a * (R*q) := by ring
    _ ≤ 2 * a * a := by gcongr
    _ ≤ (2*a)^2 := by nlinarith
  have hpa := colored_packing J P A color colors q _ hc h.subset_of_mem hq' hR hsq
  have help : colors.card * (2 * P.card) ≤ 2 * colors.card * R * a := calc
    _ ≤ colors.card * (2 * (R*a)) := by gcongr; exact h.population
    _ = _ := by ring
  exact ⟨hpa.1.trans help, hpa.2.trans help⟩

/-- One finite merge of a possibly redundant list of maximal-space rectangles.
The *same* doubly rich list has size `O(R)`, bounded total memberships of both colors, and
covers all but the ordinary budget of the masked edges under consideration. -/
theorem merge_at_scale (E : Finset (X × Y)) (J : Finset ι) (P : Finset X) (Q : Finset Y)
    (A : ι → Finset X) (B : ι → Finset Y) (color : ι → κ) (colors : Finset κ) (R a b : ℕ)
    (ha : 0 < a) (hc : ∀ i ∈ J, color i ∈ colors)
    (hA : SideBounds J P A color R a) (hB : SideBounds J Q B color R b) :
    let H := bothRich J A B (2*a) (2*b)
    H.card ≤ colors.card * R ∧
      (∑ i ∈ H, (A i).card) ≤ 2 * colors.card * R * a ∧
      (∑ i ∈ H, (B i).card) ≤ 2 * colors.card * R * b ∧
      ((E ∩ J.biUnion (fun i => A i ×ˢ B i)) \ H.biUnion (fun i => A i ×ˢ B i)).card ≤
        (4*J.card + 8*colors.card*R) * a * b := by
  dsimp only
  let H := bothRich J A B (2*a) (2*b)
  have hHJ : H ⊆ J := Finset.filter_subset _ _
  have hcov : ∀ i ∈ H, color i ∈ colors := fun i hi => hc i (hHJ hi)
  obtain ⟨h₁, h₂⟩ := (hA.of_subset hHJ).of_rich colors hcov (fun _ hi => (mem_bothRich.mp hi).2.1)
  have h₃ := ((hB.of_subset hHJ).of_rich colors hcov (fun _ hi => (mem_bothRich.mp hi).2.2)).1
  refine ⟨?_, h₁, h₃, ?_⟩
  · apply Nat.le_of_mul_le_mul_right (c := 2*a) _ (by omega)
    change H.card * (2*a) ≤ colors.card * R * (2*a)
    calc
      _ ≤ 2 * colors.card * R * a := h₂
      _ = _ := by ring
  · have hca := ((hA.of_subset (Finset.filter_subset (fun i => 2*a ≤ (A i).card) J)).of_rich
        colors (fun i hi => hc i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)).1
    have hcb := ((hB.of_subset (Finset.filter_subset (fun i => 2*b ≤ (B i).card) J)).of_rich
        colors (fun i hi => hc i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)).1
    refine (masked_union E J H A B).trans <| (light_area J A B _ _ _ _ hca hcb).trans ?_
    apply le_of_eq
    ring

end Erdos1083.CliqueMerge
