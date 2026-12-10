import Submission.Collapse

/-! Edge counts for the remainder of a partial cycle packing. -/

namespace EG.ApproxPacking
open Finset

/-- Forgetting which endpoint is in `X` can only decrease the incidence count. -/
private theorem card_boundary_le_ec (E : Edges) (X Y : Vert) :
    (boundary E X Y).card ≤ ec E X Y := by
  let N (x : ℕ) := (nb E Y x).image (Sym2.mk x)
  have sub : boundary E X Y ⊆ X.biUnion N := by
    intro e he
    obtain ⟨heE, x, hx, y, hy, rfl⟩ := mem_boundary.mp he
    exact mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ (mem_filter.mpr ⟨hy, heE⟩)⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem card_inside_le (E : Edges) (A : Vert) : (inside E A).card ≤ A.card * A.card := by
  classical
  have sub : inside E A ⊆ A.sym2 := fun _ he => mem_sym2_iff.mpr (mem_filter.mp he).2
  apply (card_le_card sub).trans
  rw [sym2_eq_image, ← card_product]
  exact card_image_le

/-- Once all edges off the reserve have been packed, charge each remaining
internal edge to one ordered pair in `U × A`. -/
theorem card_residue_le {E Z : Edges} {A U : Vert} (covered : inside E (A \ U) ⊆ Z) :
    (inside E A \ Z).card ≤ U.card * A.card := by
  classical
  have sub : inside E A \ Z ⊆ boundary E U A := by
    intro e he
    obtain ⟨hin, hz⟩ := mem_sdiff.mp he
    obtain ⟨heE, hA⟩ := mem_filter.mp hin
    have ht : ∃ x ∈ e, x ∈ U := by
      by_contra! h
      exact hz (covered (mem_filter.mpr ⟨heE, fun x hx => mem_sdiff.mpr ⟨hA x hx, h x hx⟩⟩))
    obtain ⟨x, hx, hxU⟩ := ht
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact mem_boundary.mpr ⟨heE, x, hxU, y, hA y (Sym2.mem_mk_right ..), rfl⟩
  exact (card_le_card sub).trans ((card_le_card (inter_subset_left : boundary E U A ⊆ _)).trans
    (card_image_le.trans_eq (card_product U A)))

private theorem card_biUnion_real {ι : Type*} (I : Finset ι) (f : ι → Edges) :
    ((I.biUnion f).card : ℝ) ≤ ∑ i ∈ I, ((f i).card : ℝ) := by
  exact_mod_cast (card_biUnion_le (s := I) (t := f))

/-- The merge inequalities pay for all crossing edges. Summing over ordered
pairs of distinct parts is an upper bound: no orientation of `E` is needed. -/
theorem card_crossing_le {S : Vert} {E : Edges} (P : Finpartition S) (hOn : On S E)
    {a : ℝ} (ha : 0 ≤ a) (merge : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
      (ec E A B : ℝ) ≤ a * A.card * B.card) :
    ((E \ P.parts.biUnion (inside E)).card : ℝ) ≤ a * S.card * S.card := by
  classical
  let row (A : Vert) := (P.parts.erase A).biUnion (boundary E A)
  have sub : E \ P.parts.biUnion (inside E) ⊆ P.parts.biUnion row := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨he, hno⟩ := mem_sdiff.mp he
      obtain ⟨hxS, hyS⟩ := Sym2.forall_mem_pair.mp (hOn _ he).2
      obtain ⟨A, hA, hx⟩ := P.exists_mem hxS
      obtain ⟨B, hB, hy⟩ := P.exists_mem hyS
      have hn : B ≠ A := by
        rintro rfl
        exact hno (mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨he, Sym2.forall_mem_pair.mpr ⟨hx, hy⟩⟩⟩)
      exact mem_biUnion.mpr ⟨A, hA, mem_biUnion.mpr ⟨B, mem_erase.mpr ⟨hn, hB⟩,
        mem_boundary.mpr ⟨he, x, hx, y, hy, rfl⟩⟩⟩
  have hrow (A : Vert) (hA : A ∈ P.parts) : ((row A).card : ℝ) ≤ a * A.card * S.card := calc
    _ ≤ ∑ B ∈ P.parts.erase A, ((boundary E A B).card : ℝ) := card_biUnion_real ..
    _ ≤ ∑ B ∈ P.parts.erase A, a * A.card * B.card := by
      apply sum_le_sum; intro B hB
      obtain ⟨hn, hB⟩ := mem_erase.mp hB
      exact (Nat.cast_le.mpr (card_boundary_le_ec E A B)).trans (merge A hA B hB hn.symm)
    _ ≤ ∑ B ∈ P.parts, a * A.card * B.card :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity)
    _ = _ := by rw [← mul_sum, ← Nat.cast_sum, P.sum_card_parts]
  calc
    _ ≤ ((P.parts.biUnion row).card : ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ ∑ A ∈ P.parts, ((row A).card : ℝ) := card_biUnion_real ..
    _ ≤ ∑ A ∈ P.parts, a * A.card * S.card := sum_le_sum hrow
    _ = _ := by rw [← sum_mul, ← mul_sum, ← Nat.cast_sum, P.sum_card_parts]

/-- Join the disjoint packed sets. A residual edge is either a crossing edge
or an unpacked edge of some part; packed cost sums over parts with no overlap. -/
theorem join_parts {S : Vert} {E : Edges} (P : Finpartition S) (Z : Vert → Edges) {b : ℝ}
    (sub : ∀ A ∈ P.parts, Z A ⊆ inside E A) (costZ : ∀ A ∈ P.parts, cost (Z A) ≤ A.card)
    (remZ : ∀ A ∈ P.parts, ((inside E A \ Z A).card : ℝ) ≤ A.card * b) :
    ∃ F ⊆ E, (F.card : ℝ) ≤ ((E \ P.parts.biUnion (inside E)).card : ℝ) + S.card * b ∧
      cost (E \ F) ≤ S.card := by
  classical
  let T := P.parts.biUnion Z
  let C := E \ P.parts.biUnion (inside E)
  let R (A : Vert) := inside E A \ Z A
  have hTE : T ⊆ E := biUnion_subset.mpr fun A hA => (sub A hA).trans (inside_subset ..)
  have sep : (P.parts : Set Vert).PairwiseDisjoint Z := fun A hA B hB hn =>
    (disjoint_inside_of_disjoint E E (P.disjoint hA hB hn)).mono (sub A hA) (sub B hB)
  have cov : E \ T ⊆ C ∪ P.parts.biUnion R := by
    intro e he
    obtain ⟨heE, ht⟩ := mem_sdiff.mp he
    by_cases hi : e ∈ P.parts.biUnion (inside E)
    · obtain ⟨A, hA, hin⟩ := mem_biUnion.mp hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨A, hA, mem_sdiff.mpr
        ⟨hin, fun h => ht (mem_biUnion.mpr ⟨A, hA, h⟩)⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨heE, hi⟩)
  refine ⟨E \ T, sdiff_subset, ?_, ?_⟩
  · calc
      _ ≤ (C.card : ℝ) + (P.parts.biUnion R).card := by
        exact_mod_cast (card_le_card cov).trans (card_union_le ..)
      _ ≤ (C.card : ℝ) + ∑ A ∈ P.parts, ((R A).card : ℝ) := add_le_add_right (card_biUnion_real ..) _
      _ ≤ (C.card : ℝ) + ∑ A ∈ P.parts, A.card * b := add_le_add_right (sum_le_sum remZ) _
      _ = _ := by rw [← sum_mul, ← Nat.cast_sum, P.sum_card_parts]
  · rw [Finset.sdiff_sdiff_eq_self hTE]
    exact (cost_biUnion_le P.parts Z sep).trans ((sum_le_sum costZ).trans_eq P.sum_card_parts)

end EG.ApproxPacking
