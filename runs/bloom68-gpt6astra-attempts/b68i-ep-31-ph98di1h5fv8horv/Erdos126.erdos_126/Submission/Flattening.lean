import Submission.AbstractHelpers

/-!
# Flattening finite ultrametric kernels

A square-sum bound on centered rows gives bounded exceptional neighborhoods.
Ultrametricity then forces the additive row offsets to be nearly maximal
outside a small exceptional set.
-/

namespace SumPrime
namespace AbstractHelpers

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- The elementary square-sum (Chebyshev) bound on a finite exceptional set. -/
theorem card_large_sq_le (f : ι → ℝ) (η : ℝ) (hη : 0 < η) (D : ℕ)
    (hrow : (∑ j, f j ^ 2) ≤ (D : ℝ) * η ^ 2) :
    (Finset.univ.filter (fun j => η < |f j|)).card ≤ D := by
  classical
  let B := Finset.univ.filter (fun j => η < |f j|)
  have h : (B.card : ℝ) * η ^ 2 ≤ (D : ℝ) * η ^ 2 := by
    calc
      (B.card : ℝ) * η ^ 2 = ∑ _j ∈ B, η ^ 2 := by simp
      _ ≤ ∑ j ∈ B, f j ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : η < |f j| := (Finset.mem_filter.mp hj).2
        nlinarith [sq_abs (f j)]
      _ ≤ ∑ j, f j ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ B) (fun j _ _ => sq_nonneg _)
      _ ≤ _ := hrow
  have hc : (B.card : ℝ) ≤ D := (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp h
  exact_mod_cast hc

/-- The additive row offset in the centered-kernel decomposition. -/
noncomputable def offset (K : ι → ι → ℝ) (i : ι) : ℝ :=
  (∑ j, K i j) / Fintype.card ι -
    (∑ j, ∑ k, K j k) / (Fintype.card ι : ℝ) ^ 2 / 2

lemma center_add_offset (K : ι → ι → ℝ) (hsym : ∀ i j, K i j = K j i)
    (i j : ι) : K i j = center K i j + offset K i + offset K j := by
  have hcol : (∑ k, K k j) = ∑ k, K j k :=
    Finset.sum_congr rfl (fun k _ => hsym k j)
  unfold center offset
  rw [hcol]
  ring

lemma sum_offset_nonneg [Nonempty ι] (K : ι → ι → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) : 0 ≤ ∑ i, offset K i := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ i, offset K i) =
      (∑ i, ∑ j, K i j) / (2 * (Fintype.card ι : ℝ)) := by
    simp only [offset, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [hsum]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK i j)
    (by positivity)

/-- A single ultrametric is flat away from a small set and its exceptional
centered entries.  Loops are counted among exceptional entries, which gives
slightly better constants than the loop-free graph formulation. -/
theorem ultra_flatten [Nonempty ι] (K : ι → ι → ℝ) (hK : Ultra K)
    (η : ℝ) (hη : 0 < η) (D : ℕ)
    (hdegree : ∀ i, (Finset.univ.filter (fun j => η < |center K i j|)).card ≤ D) :
    ∃ c : ℝ, ∃ F : Finset ι, 0 ≤ c ∧ F.card ≤ 2 * D ∧
      ∀ i, i ∉ F → ∀ j, j ∉ F → |center K i j| ≤ η → |K i j - c| ≤ 5 * η := by
  classical
  let a := offset K
  let B : ι → Finset ι := fun i => Finset.univ.filter (fun j => η < |center K i j|)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hmax : ∀ i, a i ≤ a k := fun i => hk i (Finset.mem_univ i)
  have hak : 0 ≤ a k := by
    have hsum : (∑ i, a i) ≤ (Fintype.card ι : ℝ) * a k := by
      calc
        _ ≤ ∑ _i : ι, a k := Finset.sum_le_sum (fun i _ => hmax i)
        _ = _ := by simp
    have hnonneg : 0 ≤ ∑ i, a i := sum_offset_nonneg K hK.nonneg
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    nlinarith
  let F : Finset ι := Finset.univ.filter (fun i => a i < a k - 2 * η)
  have hdecomp : ∀ i j, K i j = center K i j + a i + a j :=
    center_add_offset K hK.symm
  have hgood : ∀ i j, j ∉ B i → |center K i j| ≤ η := by
    intro i j hj
    exact le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  have hsmall : (F \ B k).card ≤ D := by
    by_cases hne : (F \ B k).Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hsub : F \ B k ⊆ B i := by
        intro j hj
        have hiF : a i < a k - 2 * η :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hjF : a j < a k - 2 * η :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        have hki := hgood k i (Finset.mem_sdiff.mp hi).2
        have hkj := hgood k j (Finset.mem_sdiff.mp hj).2
        by_contra hjB
        have hij := hgood i j hjB
        have ht := hK.triangle i j k
        have h₁ : K i j < K i k := by
          have hki' : -η ≤ center K i k := by
            rw [KernelBounds.center_symm K hK.symm i k]
            exact (abs_le.mp hki).1
          have hij' := (abs_le.mp hij).2
          rw [hdecomp i j, hdecomp i k]
          linarith
        have h₂ : K i j < K k j := by
          have hkj' := (abs_le.mp hkj).1
          have hij' := (abs_le.mp hij).2
          rw [hdecomp i j, hdecomp k j]
          linarith
        exact (not_lt_of_ge ht) (lt_min h₁ h₂)
      exact (Finset.card_le_card hsub).trans (hdegree i)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.zero_le]
  have hF : F.card ≤ 2 * D := by
    have hsub : F ⊆ B k ∪ (F \ B k) := by
      intro i hi
      by_cases hiB : i ∈ B k
      · exact Finset.mem_union_left _ hiB
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hiB⟩)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hdegree k
    change (B k).card ≤ D at hd
    omega
  refine ⟨2 * a k, F, by linarith, hF, ?_⟩
  intro i hi j hj hij
  have hi' : a k - 2 * η ≤ a i := by
    exact le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
  have hj' : a k - 2 * η ≤ a j := by
    exact le_of_not_gt (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  rw [hdecomp]
  obtain ⟨hlo, hup⟩ := abs_le.mp hij
  apply abs_le.mpr
  constructor <;> linarith [hmax i, hmax j]

/-- Simultaneous flattening of a family.  The vertices outside the independent
set are controlled by the exceptional sets and its closed neighborhoods. -/
theorem flat_subset [Nonempty ι] (Q : σ → ι → ι → ℝ) (hQ : ∀ p, Ultra (Q p))
    (η : ℝ) (hη : 0 < η) (D : ℕ)
    (hdegree : ∀ p i, (Finset.univ.filter (fun j => η < |center (Q p) i j|)).card ≤ D) :
    ∃ c : σ → ℝ, ∃ U : Finset ι, (∀ p, 0 ≤ c p) ∧
      Fintype.card ι ≤ 2 * Fintype.card σ * D + (Fintype.card σ * D + 1) * U.card ∧
      (∀ p i, i ∈ U → ∀ j, j ∈ U → i ≠ j → |Q p i j - c p| ≤ 5 * η) := by
  classical
  have hex : ∀ p, ∃ c : ℝ, ∃ F : Finset ι, 0 ≤ c ∧ F.card ≤ 2 * D ∧
      ∀ i, i ∉ F → ∀ j, j ∉ F → |center (Q p) i j| ≤ η →
        |Q p i j - c| ≤ 5 * η :=
    fun p => ultra_flatten (Q p) (hQ p) η hη D (hdegree p)
  choose c F hc hF hflat using hex
  let E : Finset ι := Finset.univ.biUnion F
  let V : Finset ι := Finset.univ \ E
  let R : ι → ι → Prop := fun i j => ∃ p, η < |center (Q p) i j|
  have hRsym : ∀ i j, R i j → R j i := by
    intro i j h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, by simpa only [KernelBounds.center_symm (Q p) (hQ p).symm j i] using hp⟩
  have hdeg : ∀ i, (Finset.univ.filter (R i)).card ≤ Fintype.card σ * D := by
    intro i
    have hsub : Finset.univ.filter (R i) ⊆
        Finset.univ.biUnion (fun p => Finset.univ.filter (fun j => η < |center (Q p) i j|)) := by
      intro j hj
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    calc
      _ ≤ (Finset.univ.biUnion (fun p =>
          Finset.univ.filter (fun j => η < |center (Q p) i j|))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p, (Finset.univ.filter (fun j => η < |center (Q p) i j|)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _p : σ, D := Finset.sum_le_sum (fun p _ => hdegree p i)
      _ = _ := by simp
  obtain ⟨U, hUV, hUi, hcard⟩ := independent_cover V R hRsym (Fintype.card σ * D) hdeg
  have hE : E.card ≤ 2 * Fintype.card σ * D := by
    calc
      E.card ≤ ∑ p, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : σ, 2 * D := Finset.sum_le_sum (fun p _ => hF p)
      _ = _ := by simp; ring
  have htotal : Fintype.card ι ≤ E.card + V.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
    simp only [Finset.card_univ] at h
    dsimp [V]
    omega
  refine ⟨c, U, hc, by omega, ?_⟩
  intro p i hi j hj hij
  have hiE : i ∉ E := (Finset.mem_sdiff.mp (hUV hi)).2
  have hjE : j ∉ E := (Finset.mem_sdiff.mp (hUV hj)).2
  apply hflat p i
  · exact fun h => hiE (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩)
  · exact fun h => hjE (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, h⟩)
  · exact le_of_not_gt (fun h => hUi i hi j hj hij ⟨p, h⟩)

end AbstractHelpers
end SumPrime
