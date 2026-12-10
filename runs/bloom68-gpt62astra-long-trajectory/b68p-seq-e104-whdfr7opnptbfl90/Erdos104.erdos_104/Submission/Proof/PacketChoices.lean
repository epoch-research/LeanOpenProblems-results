import Submission.Proof.PairProduct
import Mathlib.Data.Set.Card

/-! # Ambiguity of a synchronized chord packet

Different candidate common pins may use different roots of the same chord.
The list of centers assigned to **each** candidate must be injective. Any two
candidates can agree at no more than two positions, since all the centers where
they agree are common unit neighbors of the two candidates. Three candidates
exhaust at most six positions by agreement. This gives list-size bounds,
without any assumption about the field or coordinate complexity of the pins.
-/

namespace Audit104.PairRoots

open Polynomial
noncomputable section

/-- The list of the two roots, viewed as sites in the complex plane. Only used
as a list of unit choices once a common unit neighbor exists. -/
def choices (a b : ℂ) : Finset ℂ := {center a b, center b a}

@[simp] theorem mem_choices {a b z : ℂ} : z ∈ choices a b ↔ z = center a b ∨ z = center b a :=
  by simp [choices]

theorem card_choices_le (a b : ℂ) : (choices a b).card ≤ 2 := Finset.card_le_two

theorem mem_choices_of_unit {a b z : ℂ} (hab : a ≠ b) (ha : ‖a-z‖ = 1) (hb : ‖b-z‖ = 1) :
    z ∈ choices a b := by
  have ht := dist_triangle_right a b z
  have hd : ‖a-b‖ ≤ 2 := by simpa only [dist_eq_norm, ha, hb, one_add_one_eq_two] using ht
  have hr := isRoot_chord_of_unit hab ha hb
  simpa only [mem_choices, chord_factor hab hd, IsRoot, eval_mul, eval_sub, eval_X, eval_C,
    mul_eq_zero, sub_eq_zero] using hr

private lemma two_choices {z a b c d : ℂ} (hz : z ∈ choices c d) (ha : a ∈ choices c d)
    (hb : b ∈ choices c d) (hab : a ≠ b) : z = a ∨ z = b := by
  rcases mem_choices.mp hz with rfl | rfl <;>
    rcases mem_choices.mp ha with rfl | rfl <;>
    rcases mem_choices.mp hb with rfl | rfl <;> simp_all

variable {k : ℕ} {a b : Fin k → ℂ}

/-- A common pin `c` and orientation choices on all `k` paired chords. -/
structure Matching (a b : Fin k → ℂ) (c : ℂ) where
  site : Fin k ↪ ℂ
  left_unit : ∀ i, ‖a i - site i‖ = 1
  right_unit : ∀ i, ‖b i - site i‖ = 1
  common_unit : ∀ i, ‖c - site i‖ = 1

/-- The set even allows `c` to coincide with an endpoint; bounds therefore
also apply if proper triples are required. -/
def witnesses (a b : Fin k → ℂ) : Set ℂ := {c | Nonempty (Matching a b c)}

variable {c d e : ℂ}

def Matching.agree (X : Matching a b c) (Y : Matching a b d) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ X.site i = Y.site i

@[simp] theorem Matching.mem_agree (X : Matching a b c) (Y : Matching a b d) {i} :
    i ∈ X.agree Y ↔ X.site i = Y.site i := by simp [Matching.agree]

theorem Matching.card_agree_le (X : Matching a b c) (Y : Matching a b d) (hcd : c ≠ d) :
    (X.agree Y).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn X.site (t := choices c d) ?_ X.site.injective.injOn).trans
    (card_choices_le ..)
  intro i hi
  exact mem_choices_of_unit hcd (X.common_unit i) (X.mem_agree Y |>.mp hi ▸ Y.common_unit i)

private theorem Matching.cover_agree (hab : ∀ i, a i ≠ b i) (X : Matching a b c)
    (Y : Matching a b d) (Z : Matching a b e) :
    Finset.univ ⊆ X.agree Y ∪ X.agree Z ∪ Y.agree Z := by
  intro i _
  simp only [Finset.mem_union, Matching.mem_agree]
  by_cases h : X.site i = Y.site i
  · exact Or.inl (Or.inl h)
  · have hx := mem_choices_of_unit (hab i) (X.left_unit i) (X.right_unit i)
    have hy := mem_choices_of_unit (hab i) (Y.left_unit i) (Y.right_unit i)
    have hz := mem_choices_of_unit (hab i) (Z.left_unit i) (Z.right_unit i)
    exact (two_choices hz hx hy h).elim (fun h ↦ Or.inl (Or.inr h.symm)) (fun h ↦ Or.inr h.symm)

/-- Three different candidate pins force the packet to have at most six positions. -/
theorem three_matchings_le_six (hab : ∀ i, a i ≠ b i)
    (X : Matching a b c) (Y : Matching a b d) (Z : Matching a b e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : k ≤ 6 := by
  classical
  have h := Finset.card_le_card (X.cover_agree hab Y Z)
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc
    k ≤ _ := h
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (X.card_agree_le Y hcd) (X.card_agree_le Z hce))
      (Y.card_agree_le Z hde)

/-- If three candidate pins use the same root at one index then there are at most
three other indices. Here the shared agreement at that index must be counted only once. -/
theorem three_matchings_same_index (hab : ∀ i, a i ≠ b i)
    (X : Matching a b c) (Y : Matching a b d) (Z : Matching a b e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (j : Fin k)
    (hxy : X.site j = Y.site j) (hxz : X.site j = Z.site j) : k ≤ 4 := by
  classical
  let A := X.agree Y
  let B := X.agree Z
  let C := Y.agree Z
  have hjA : j ∈ A := (X.mem_agree Y).mpr hxy
  have hjB : j ∈ B := (X.mem_agree Z).mpr hxz
  have hjC : j ∈ C := (Y.mem_agree Z).mpr (hxy.symm.trans hxz)
  have hh : (Finset.univ.erase j) ⊆ A.erase j ∪ B.erase j ∪ C.erase j := by
    intro i hi
    have hi' := (X.cover_agree hab Y Z) (Finset.mem_univ i)
    have hn : i ≠ j := (Finset.mem_erase.mp hi).1
    simp only [A, B, C, Finset.mem_union, Finset.mem_erase] at hi' ⊢
    tauto
  have hc := Finset.card_le_card hh
  have hu := Finset.card_union_le (A.erase j ∪ B.erase j) (C.erase j)
  have hv := Finset.card_union_le (A.erase j) (B.erase j)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
  rw [Finset.card_erase_of_mem hjC] at hu
  rw [Finset.card_erase_of_mem hjA, Finset.card_erase_of_mem hjB] at hv
  have hA : A.card ≤ 2 := X.card_agree_le Y hcd
  have hB : B.card ≤ 2 := X.card_agree_le Z hce
  have hC : C.card ≤ 2 := Y.card_agree_le Z hde
  omega

/-- Two fixed positions suffice to put every common pin on a list of at most eight sites. -/
theorem witnesses_finite_eight (hab : ∀ i, a i ≠ b i) (hk : 2 ≤ k) :
    (witnesses a b).Finite ∧ (witnesses a b).ncard ≤ 8 := by
  classical
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := fun h ↦ (by simpa [i,j] using congrArg Fin.val h : False)
  let S := choices (a i) (b i)
  let T := choices (a j) (b j)
  let L := S.biUnion fun x ↦ T.biUnion fun y ↦ choices x y
  have hs : witnesses a b ⊆ (L : Set ℂ) := by
    rintro c ⟨X⟩
    refine Finset.mem_biUnion.mpr ⟨X.site i, mem_choices_of_unit (hab i) (X.left_unit i)
      (X.right_unit i), Finset.mem_biUnion.mpr ⟨X.site j, mem_choices_of_unit (hab j)
      (X.left_unit j) (X.right_unit j), ?_⟩⟩
    exact mem_choices_of_unit (X.site.injective.ne hij)
      ((norm_sub_rev _ _).trans (X.common_unit i)) ((norm_sub_rev _ _).trans (X.common_unit j))
  refine ⟨L.finite_toSet.subset hs, (Set.ncard_le_ncard hs L.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  have hT (x : ℂ) : (T.biUnion (choices x)).card ≤ 4 := calc
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, 2 := Finset.sum_le_sum fun y _ ↦ card_choices_le x y
    _ ≤ 4 := by simpa [T] using Nat.mul_le_mul_right 2 (card_choices_le (a j) (b j))
  calc
    L.card ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4 := Finset.sum_le_sum fun x _ ↦ hT x
    _ ≤ 8 := by simpa [S] using Nat.mul_le_mul_right 4 (card_choices_le (a i) (b i))

/-- Seven or more given chords admit at most two common pins. -/
theorem witnesses_le_two (hab : ∀ i, a i ≠ b i) (hk : 7 ≤ k) :
    (witnesses a b).ncard ≤ 2 := by
  by_contra! h
  obtain ⟨c,d,e,⟨X⟩,⟨Y⟩,⟨Z⟩,hcd,hce,hde⟩ :=
    (Set.two_lt_ncard_iff (witnesses_finite_eight hab (by omega)).1).mp h
  have := three_matchings_le_six hab X Y Z hcd hce hde
  omega

/-- Five or more given chords admit at most four common pins. -/
theorem witnesses_le_four (hab : ∀ i, a i ≠ b i) (hk : 5 ≤ k) :
    (witnesses a b).ncard ≤ 4 := by
  classical
  let i : Fin k := ⟨0, by omega⟩
  let W := (witnesses_finite_eight hab (by omega)).1.toFinset
  have hw (c) (hc : c ∈ W) : Nonempty (Matching a b c) := by
    change c ∈ witnesses a b
    simpa [W] using hc
  let X (c : ℂ) (hc : c ∈ W) := (hw c hc).some
  let S (z : ℂ) := W.filter fun c ↦ ∃ h : c ∈ W, (X c h).site i = z
  have hS (z : ℂ) : (S z).card ≤ 2 := by
    by_contra! h
    obtain ⟨c,d,e,hc,hd,he,hcd,hce,hde⟩ := Finset.two_lt_card_iff.mp h
    obtain ⟨_, ⟨hc,hcx⟩⟩ := Finset.mem_filter.mp hc
    obtain ⟨_, ⟨hd,hdx⟩⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, ⟨he,hex⟩⟩ := Finset.mem_filter.mp he
    have := three_matchings_same_index hab (X c hc) (X d hd) (X e he) hcd hce hde i
      (hcx.trans hdx.symm) (hcx.trans hex.symm)
    omega
  have hs : W ⊆ S (center (a i) (b i)) ∪ S (center (b i) (a i)) := by
    intro c hc
    let H := X c hc
    rcases mem_choices.mp (mem_choices_of_unit (hab i) (H.left_unit i) (H.right_unit i)) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc,hc,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc,hc,h⟩)
  rw [Set.ncard_eq_toFinset_card _ (witnesses_finite_eight hab (by omega)).1]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (hS _) (hS _)))

end
end Audit104.PairRoots
