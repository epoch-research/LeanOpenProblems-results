import Mathlib

/-! # Counting colorings that avoid prescribed binary patterns

Represent a coloring by its red set. On a constraint's support the red set is
one of its forbidden subsets if the constraint fails. Thus a failed
one-vertex extension can be recovered from the constraint index, one forbidden
subset, and a good coloring off the whole support.
-/

namespace E138.CoarseMask
open scoped BigOperators

section Counting

variable {I V : Type*} [Fintype I] [DecidableEq V]

/-- Red sets on `S` obeying every constraint whose support is contained in `S`. -/
private def good (edge : I → Finset V) (forbid : I → Finset (Finset V)) (S : Finset V) :
    Finset (Finset V) :=
  S.powerset.filter fun X => ∀ i, edge i ⊆ S → X ∩ edge i ∉ forbid i

variable {edge : I → Finset V} {forbid : I → Finset (Finset V)}

private theorem mem_good {S X : Finset V} :
    X ∈ good edge forbid S ↔ X ⊆ S ∧ ∀ i, edge i ⊆ S → X ∩ edge i ∉ forbid i := by
  simp [good]

private theorem restrict_good {S R X : Finset V} (hX : X ∈ good edge forbid S) (hRS : R ⊆ S) :
    X ∩ R ∈ good edge forbid R := by
  refine mem_good.mpr ⟨Finset.inter_subset_right, ?_⟩
  intro i hi
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hi]
  exact (mem_good.mp hX).2 i (hi.trans hRS)

/-- Before testing new constraints, each red set extends in two distinct ways. -/
private theorem card_extensions {C : Finset (Finset V)} {v : V} (hC : ∀ X ∈ C, v ∉ X) :
    (C ∪ C.image (insert v)).card = 2 * C.card := by
  have hd : Disjoint C (C.image (insert v)) := by
    apply Finset.disjoint_left.mpr
    intro X hX hnew
    obtain ⟨Y, -, rfl⟩ := Finset.mem_image.mp hnew
    exact hC _ hX (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (insert v) (C : Set (Finset V)) := by
    intro X hX Y hY heq
    simpa only [Finset.erase_insert (hC X hX), Finset.erase_insert (hC Y hY)] using
      congrArg (fun Z : Finset V => Z.erase v) heq
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hinj, two_mul]

private def incident (edge : I → Finset V) (S : Finset V) (v : V) : Finset I :=
  Finset.univ.filter fun i => edge i ⊆ S ∧ v ∈ edge i

/-- Charge each failed extension at `v` to a fully present constraint through `v`. -/
private theorem count_extensions (edge : I → Finset V) (forbid : I → Finset (Finset V))
    (S : Finset V) (v : V) (hv : v ∈ S) :
    2 * (good edge forbid (S.erase v)).card ≤ (good edge forbid S).card +
      ∑ i ∈ incident edge S v, (forbid i).card * (good edge forbid (S \ edge i)).card := by
  classical
  let R := S.erase v
  let C := good edge forbid R
  have hvR : v ∉ R := Finset.notMem_erase _ _
  have hRS : R ⊆ S := Finset.erase_subset _ _
  let rebuild (i : I) := Finset.image₂ (fun p Y : Finset V => Y ∪ p)
    (forbid i) (good edge forbid (S \ edge i))
  have cover : C ∪ C.image (insert v) ⊆ good edge forbid S ∪ (incident edge S v).biUnion rebuild := by
    intro X hX
    obtain ⟨hXS, hXR⟩ : X ⊆ S ∧ X ∩ R ∈ C := by
      rcases Finset.mem_union.mp hX with hold | hnew
      · have hsub := (mem_good.mp hold).1
        exact ⟨hsub.trans hRS, by rwa [Finset.inter_eq_left.mpr hsub]⟩
      · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hnew
        have hsub := (mem_good.mp hY).1
        exact ⟨Finset.insert_subset hv (hsub.trans hRS), by
          rwa [Finset.insert_inter_of_notMem hvR, Finset.inter_eq_left.mpr hsub]⟩
    by_cases hg : X ∈ good edge forbid S
    · exact Finset.mem_union_left _ hg
    rw [mem_good, and_iff_right hXS] at hg
    push Not at hg
    obtain ⟨i, hi, hp⟩ := hg
    have hvi : v ∈ edge i := by
      by_contra hnot
      have hiR : edge i ⊆ R := Finset.subset_erase.mpr ⟨hi, hnot⟩
      have h := (mem_good.mp hXR).2 i hiR
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hiR] at h
      exact h hp
    have hsmall : S \ edge i ⊆ R := Finset.subset_erase.mpr
      ⟨Finset.sdiff_subset, Finset.notMem_sdiff_of_mem_right hvi⟩
    have hres := restrict_good hXR hsmall
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsmall, ← Finset.inter_sdiff_assoc,
      Finset.inter_eq_left.mpr hXS] at hres
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hvi⟩,
        Finset.mem_image₂.mpr ⟨_, hp, _, hres, Finset.sdiff_union_inter X _⟩⟩)
  have hbound (i : I) : (rebuild i).card ≤ (forbid i).card * (good edge forbid (S \ edge i)).card :=
    Finset.card_image₂_le _ _ _
  calc
    _ = (C ∪ C.image (insert v)).card :=
      (card_extensions (C := C) (v := v) fun X hX hvX => hvR ((mem_good.mp hX).1 hvX)).symm
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => hbound i)) _

/-- The charge for an edge pays for its forbidden patterns *after* deleting
all but one of its vertices. The charge and the support size may depend on `i`. -/
private theorem growth {β : ℝ} {cost : I → ℝ} (hb : 0 < β) (h₀ : ∀ i, 0 ≤ cost i)
    (hpaid : ∀ i, ((forbid i).card : ℝ) ≤ cost i * β ^ ((edge i).card - 1))
    (hbudget : ∀ v, (∑ i ∈ Finset.univ.filter (fun i => v ∈ edge i), cost i) ≤ 2 - β)
    (S : Finset V) :
    ∀ A ⊆ S, β ^ (S.card - A.card) * (good edge forbid A).card ≤ (good edge forbid S).card := by
  classical
  let F (U : Finset V) : ℝ := (good edge forbid U).card
  have hF (U : Finset V) : 0 ≤ F U := Nat.cast_nonneg _
  change ∀ A ⊆ S, β ^ (S.card - A.card) * F A ≤ F S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro A hAS
    by_cases h : A = S
    · simp [h]
    have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, h⟩
    obtain ⟨v, hv, hvA⟩ := Finset.exists_of_ssubset hlt
    let R := S.erase v
    have hRS : R ⊂ S := Finset.erase_ssubset hv
    have hAR : A ⊆ R := Finset.subset_erase.mpr ⟨hAS, hvA⟩
    have hdel (i : I) (hi : i ∈ incident edge S v) :
        β ^ ((edge i).card - 1) * F (S \ edge i) ≤ F R := by
      obtain ⟨hiS, hvi⟩ := (Finset.mem_filter.mp hi).2
      have hsub : S \ edge i ⊆ R := Finset.subset_erase.mpr
        ⟨Finset.sdiff_subset, Finset.notMem_sdiff_of_mem_right hvi⟩
      have hcard : R.card - (S \ edge i).card = (edge i).card - 1 := by
        have hle := Finset.card_le_card hiS
        dsimp [R]
        rw [Finset.card_erase_of_mem hv, Finset.card_sdiff_of_subset hiS]; omega
      simpa only [hcard] using ih R hRS _ hsub
    have hinc : incident edge S v ⊆ Finset.univ.filter (fun i => v ∈ edge i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
    have hcount : 2 * F R ≤ F S + ∑ i ∈ incident edge S v, ((forbid i).card : ℝ) * F (S \ edge i) := by
      dsimp only [F, R]
      exact_mod_cast count_extensions edge forbid S v hv
    have hsum : (∑ i ∈ incident edge S v, ((forbid i).card : ℝ) * F (S \ edge i)) ≤
        (2 - β) * F R := calc
      _ ≤ ∑ i ∈ incident edge S v, cost i * F R := Finset.sum_le_sum fun i hi => calc
        _ ≤ (cost i * β ^ ((edge i).card - 1)) * F (S \ edge i) :=
          mul_le_mul_of_nonneg_right (hpaid i) (hF _)
        _ = _ := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hdel i hi) (h₀ i)
      _ = (∑ i ∈ incident edge S v, cost i) * F R := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hinc
        fun i _ _ => h₀ i).trans (hbudget v)) (hF _)
    have hstep : β * F R ≤ F S := by linarith only [hcount, hsum]
    have hexp : S.card - A.card = R.card - A.card + 1 := by
      have hlt' := Finset.card_lt_card hlt
      dsimp [R]; rw [Finset.card_erase_of_mem hv]; omega
    rw [hexp, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih R hRS A hAR) hb.le).trans hstep

end Counting

/-- Counting form of an asymmetric local lemma on injective tuples. Only the
index set of constraints must be finite; vertices outside their union are free. -/
theorem exists_avoids {I V : Type*} [Fintype I] [DecidableEq V]
    {n : I → ℕ} {β : ℝ} (hn : ∀ i, 0 < n i) (hb : 0 < β) (q : (i : I) → Fin (n i) → V)
    (hq : ∀ i, Function.Injective (q i)) (bad : (i : I) → Finset (Finset (Fin (n i))))
    (cost : I → ℝ) (h₀ : ∀ i, 0 ≤ cost i)
    (hpaid : ∀ i, ((bad i).card : ℝ) ≤ cost i * β ^ (n i - 1))
    (hbudget : ∀ v, (∑ i ∈ Finset.univ.filter (fun i => ∃ j, q i j = v), cost i) ≤ 2 - β) :
    ∃ X : Finset V, ∀ i, (Finset.univ.filter fun j => q i j ∈ X) ∉ bad i := by
  classical
  let edge (i : I) := Finset.univ.image (q i)
  let forbid (i : I) := (bad i).image (Finset.image (q i))
  let S := Finset.univ.biUnion edge
  have hS (i : I) : edge i ⊆ S := Finset.subset_biUnion_of_mem edge (Finset.mem_univ _)
  have hsize (i : I) : (edge i).card = n i := by
    simp [edge, Finset.card_image_of_injective _ (hq i)]
  have ht' (i : I) : ((forbid i).card : ℝ) ≤ cost i * β ^ ((edge i).card - 1) := by
    rw [hsize]; exact (Nat.cast_le.mpr Finset.card_image_le).trans (hpaid i)
  have hd' (v : V) : (∑ i ∈ Finset.univ.filter (fun i => v ∈ edge i), cost i) ≤ 2 - β := by
    simpa only [edge, Finset.mem_image, Finset.mem_univ, true_and] using hbudget v
  have hempty : (∅ : Finset V) ∈ good edge forbid ∅ := by
    refine mem_good.mpr ⟨by rfl, ?_⟩
    intro i hi
    have hh := Finset.card_le_card hi
    simp [hsize i, (hn i).ne'] at hh
  have hg := growth hb h₀ ht' hd' S ∅ (Finset.empty_subset _)
  have hpos : 0 < ((good edge forbid S).card : ℝ) :=
    (mul_pos (pow_pos hb _) (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hempty⟩))).trans_le hg
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨X, fun i hp => ?_⟩
  apply (mem_good.mp hX).2 i (hS i)
  refine Finset.mem_image.mpr ⟨_, hp, ?_⟩
  rw [← Finset.filter_image (p := fun x => x ∈ X), Finset.filter_mem_eq_inter, Finset.inter_comm]

end E138.CoarseMask
