import Submission.LocalDefs

/-!
# Recursive splitting along sparse cuts

The budget for a region of size `n` is `2*s*n*Nat.log 2 n`, counting both
orientations of every separated edge. Only the smaller child pays for the
new cut: its logarithm drops by at least one, while the logarithm of the
other child does not increase.
-/

namespace Weighted184.CutPartition

variable {V : Type*}

open Classical in
/-- Sum a vertex statistic by the blocks of a partition. -/
theorem sum_by_parts {U : Finset V} (P : Finpartition U) (f : V → ℕ) :
    (∑ C ∈ P.parts, ∑ x ∈ C, f x) = ∑ x ∈ U, f x := by
  calc
    _ = ∑ x ∈ P.parts.biUnion id, f x := (Finset.sum_biUnion P.disjoint).symm
    _ = _ := by rw [P.biUnion_parts]

private theorem cut_comm (R : SimpleGraph V) (A B : Finset V) : cut R A B = cut R B A := by
  classical
  calc
    _ = ∑ y ∈ B, (A.bipartiteBelow R.Adj y).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R.Adj
    _ = _ := by
      unfold cut
      refine Finset.sum_congr rfl fun y _ => congrArg Finset.card ?_
      exact Finset.filter_congr fun x _ => R.adj_comm x y

open Classical in
private theorem cut_union_right (R : SimpleGraph V) (C : Finset V) {A B : Finset V}
    (hd : Disjoint A B) : cut R C (A ∪ B) = cut R C A + cut R C B := by
  unfold cut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

open Classical in
private theorem disjoint_parts {A B : Finset V} (P : Finpartition A) (Q : Finpartition B)
    (hd : Disjoint A B) : Disjoint P.parts Q.parts :=
  Finset.disjoint_left.mpr fun _ hP hQ => P.ne_bot hP <|
    disjoint_self.mp (hd.mono (P.le hP) (Q.le hQ))

open Classical in
/-- Join partitions on opposite sides of a cut without merging any blocks. -/
private noncomputable def join {A B U : Finset V} (P : Finpartition A) (Q : Finpartition B)
    (hd : Disjoint A B) (hU : A ∪ B = U) : Finpartition U where
  parts := P.parts ∪ Q.parts
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr <| by
    rw [Finset.coe_union]
    exact P.disjoint.union Q.disjoint fun _ hP _ hQ _ => hd.mono (P.le hP) (Q.le hQ)
  sup_parts := by rw [Finset.sup_union, P.sup_parts, Q.sup_parts]; exact hU
  bot_notMem := by simp

open Classical in
/-- Enlarging the region on the right adds exactly the edges to the new side. -/
private theorem enlarge {A B : Finset V} (R : SimpleGraph V) (P : Finpartition A)
    (hd : Disjoint A B) :
    (∑ C ∈ P.parts, cut R C ((A ∪ B) \ C)) = (∑ C ∈ P.parts, cut R C (A \ C)) + cut R A B := by
  have hsum : (∑ C ∈ P.parts, cut R C B) = cut R A B := sum_by_parts P _
  rw [← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hBC : Disjoint B C := hd.symm.mono_right (P.le hC)
  rw [Finset.union_sdiff_distrib, sdiff_eq_left.mpr hBC]
  exact cut_union_right R C (hd.mono_left Finset.sdiff_subset)

open Classical in
private theorem join_cost {A B U : Finset V} (R : SimpleGraph V)
    (P : Finpartition A) (Q : Finpartition B) (hd : Disjoint A B) (hU : A ∪ B = U) :
    (∑ C ∈ (join P Q hd hU).parts, cut R C (U \ C)) =
      (∑ C ∈ P.parts, cut R C (A \ C)) + (∑ C ∈ Q.parts, cut R C (B \ C)) + 2 * cut R A B := by
  change (∑ C ∈ P.parts ∪ Q.parts, _) = _
  rw [Finset.sum_union (disjoint_parts P Q hd), ← hU, enlarge R P hd, Finset.union_comm A B,
    enlarge R Q hd.symm, cut_comm R B A]
  omega

/-- The smaller child's budget has room for one extra charge per vertex. -/
private theorem charge {a b n k : ℕ} (ha : a ≠ 0) (hhalf : 2*a ≤ n) (ht : b + a = n) :
    k*a*Nat.log 2 a + k*b*Nat.log 2 b + k*a ≤ k*n*Nat.log 2 n := by
  have h₁ : Nat.log 2 a + 1 ≤ Nat.log 2 n := by
    rw [← Nat.log_mul_base Nat.one_lt_two ha]
    exact Nat.log_mono_right (by omega)
  have h₂ : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  calc
    _ = k*a*(Nat.log 2 a + 1) + k*b*Nat.log 2 b := by ring
    _ ≤ k*a*Nat.log 2 n + k*b*Nat.log 2 n := Nat.add_le_add
      (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ = _ := by rw [← ht]; ring

open Classical in
/-- Partition any finite region into expanding blocks. The sum counts all
internal-to-region edges between distinct blocks, in both directions. -/
theorem exists_finpartition (R : SimpleGraph V) (s : ℕ) (U : Finset V) :
    ∃ P : Finpartition U, (∀ C ∈ P.parts, Expands R s C) ∧
      (∑ C ∈ P.parts, cut R C (U \ C)) ≤ 2*s*U.card*Nat.log 2 U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : Expands R s U
    · have same {C} (hC : C ∈ (⊤ : Finpartition U).parts) : C = U :=
        Finset.mem_singleton.mp (Finpartition.parts_top_subset U hC)
      refine ⟨⊤, fun C hC => (same hC) ▸ he, ?_⟩
      rw [Finset.sum_eq_zero fun C hC => by simp [same hC, cut]]
      exact Nat.zero_le _
    · simp only [Expands, not_forall, not_le] at he
      obtain ⟨A, hAU, hhalf, hcut⟩ := he
      let B := U \ A
      have hcard : B.card + A.card = U.card := Finset.card_sdiff_add_card_eq_card hAU
      have ha : A.card ≠ 0 := fun hz => by simp [hz] at hcut
      have hA : A ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hAU, fun h => by
        have := congrArg Finset.card h; omega⟩
      have hB : B ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h => by
        have := congrArg Finset.card h; omega⟩
      obtain ⟨P, hp, hpc⟩ := ih A hA
      obtain ⟨Q, hq, hqc⟩ := ih B hB
      have hd : Disjoint A B := Finset.disjoint_sdiff
      have hU : A ∪ B = U := Finset.union_sdiff_of_subset hAU
      refine ⟨join P Q hd hU, ?_, ?_⟩
      · intro C hC
        exact (Finset.mem_union.mp hC).elim (hp C) (hq C)
      · rw [join_cost]
        calc
          _ ≤ 2*s*A.card*Nat.log 2 A.card + 2*s*B.card*Nat.log 2 B.card + 2*(s*A.card) :=
            Nat.add_le_add (Nat.add_le_add hpc hqc) (Nat.mul_le_mul_left 2 hcut.le)
          _ ≤ _ := by rw [← Nat.mul_assoc 2 s A.card]; exact charge ha hhalf hcard

end Weighted184.CutPartition
