import Submission.RankTwo.BasicBound

/-!
# The complete-bipartite rank-two lower bound

For `d = k-1`, the `d^2` edges of `K_{d,d}` contain neither a `k`-star
nor a `k`-matching.  The proof works directly with `Set.ncard` and supplies
an explicit lower bound for the threshold in `Submission.Spec`.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- An edge between the two sides of `K_{d,d}`. -/
def bipEdge {d : ℕ} (ij : Fin d × Fin d) : Set (Fin d ⊕ Fin d) :=
  {Sum.inl ij.1, Sum.inr ij.2}

/-- The complete bipartite edge family. -/
def bipFamily (d : ℕ) : Set (Set (Fin d ⊕ Fin d)) := Set.range (@bipEdge d)

theorem bipEdge_injective (d : ℕ) : Function.Injective (@bipEdge d) := by
  intro i j h
  have hfirst : i.1 = j.1 := by
    have hi : Sum.inl i.1 ∈ bipEdge i := by simp [bipEdge]
    rw [h] at hi
    simpa [bipEdge] using hi
  have hsecond : i.2 = j.2 := by
    have hi : Sum.inr i.2 ∈ bipEdge i := by simp [bipEdge]
    rw [h] at hi
    simpa [bipEdge] using hi
  exact Prod.ext hfirst hsecond

theorem bipEdge_ncard {d : ℕ} (ij : Fin d × Fin d) : (bipEdge ij).ncard = 2 := by
  simp [bipEdge]

theorem bipFamily_ncard (d : ℕ) : (bipFamily d).ncard = d ^ 2 := by
  simpa [bipFamily, pow_two] using Set.ncard_range_of_injective (bipEdge_injective d)

theorem bipFamily_uniform (d : ℕ) : ∀ A ∈ bipFamily d, A.ncard = 2 := by
  rintro A ⟨ij, rfl⟩
  exact bipEdge_ncard ij

/-- A sunflower of at least two edges in `K_{d,d}` has at most `d` edges.
    If the core is empty, left endpoints are distinct.  If the core is
    nonempty, all edges share a vertex and their opposite endpoints are
    distinct. -/
theorem bipFamily_sunflower_card_le (d : ℕ) {S : Set (Set (Fin d ⊕ Fin d))}
    (hsub : S ⊆ bipFamily d) (hsize : 2 ≤ S.ncard) (hsun : IsSunflower S) :
    S.ncard ≤ d := by
  classical
  have hSfinite : S.Finite := (Set.finite_range (@bipEdge d)).subset hsub
  let : Fintype S := hSfinite.fintype
  have hcard : S.ncard = Fintype.card S := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hex (A : S) : ∃ ij : Fin d × Fin d, bipEdge ij = (A : Set (Fin d ⊕ Fin d)) :=
    hsub A.property
  let repr : S → Fin d × Fin d := fun A => Classical.choose (hex A)
  have hre (A : S) : bipEdge (repr A) = (A : Set (Fin d ⊕ Fin d)) :=
    Classical.choose_spec (hex A)
  obtain ⟨K, hK⟩ := hsun
  by_cases hKempty : K = ∅
  · have hinj : Function.Injective (fun A : S => (repr A).1) := by
      intro A B heq
      by_contra hAB
      have hAB' : (A : Set (Fin d ⊕ Fin d)) ≠ (B : Set (Fin d ⊕ Fin d)) :=
        fun h => hAB (Subtype.ext h)
      have ha : Sum.inl (repr A).1 ∈ (A : Set (Fin d ⊕ Fin d)) := by
        rw [← hre A]
        simp [bipEdge]
      have hb : Sum.inl (repr A).1 ∈ (B : Set (Fin d ⊕ Fin d)) := by
        rw [← hre B]
        simp [bipEdge, heq]
      have hmem : Sum.inl (repr A).1 ∈ (A : Set (Fin d ⊕ Fin d)) ∩ B := ⟨ha, hb⟩
      rw [hK A.property B.property hAB', hKempty] at hmem
      exact hmem
    have hh := Fintype.card_le_of_injective (fun A : S => (repr A).1) hinj
    simpa only [← hcard, Fintype.card_fin] using hh
  · obtain ⟨x, hxK⟩ := Set.nonempty_iff_ne_empty.mpr hKempty
    have hmore : 1 < hSfinite.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card S hSfinite]
      omega
    have hcommon : ∀ A ∈ S, x ∈ A := by
      intro A hA
      obtain ⟨B, hB', hBA⟩ := Finset.exists_mem_ne hmore A
      have hB : B ∈ S := hSfinite.mem_toFinset.mp hB'
      have hxI : x ∈ A ∩ B := by rw [hK hA hB hBA.symm]; exact hxK
      exact hxI.1
    cases x with
    | inl i =>
      have hfst (A : S) : (repr A).1 = i := by
        have hm : Sum.inl i ∈ bipEdge (repr A) := by
          rw [hre A]
          exact hcommon A A.property
        simpa [bipEdge, eq_comm] using hm
      have hinj : Function.Injective (fun A : S => (repr A).2) := by
        intro A B heq
        apply Subtype.ext
        calc
          (A : Set (Fin d ⊕ Fin d)) = bipEdge (repr A) := (hre A).symm
          _ = bipEdge (repr B) := by
            apply congrArg bipEdge
            exact Prod.ext ((hfst A).trans (hfst B).symm) heq
          _ = (B : Set (Fin d ⊕ Fin d)) := hre B
      have hh := Fintype.card_le_of_injective (fun A : S => (repr A).2) hinj
      simpa only [← hcard, Fintype.card_fin] using hh
    | inr j =>
      have hsnd (A : S) : (repr A).2 = j := by
        have hm : Sum.inr j ∈ bipEdge (repr A) := by
          rw [hre A]
          exact hcommon A A.property
        simpa [bipEdge, eq_comm] using hm
      have hinj : Function.Injective (fun A : S => (repr A).1) := by
        intro A B heq
        apply Subtype.ext
        calc
          (A : Set (Fin d ⊕ Fin d)) = bipEdge (repr A) := (hre A).symm
          _ = bipEdge (repr B) := by
            apply congrArg bipEdge
            exact Prod.ext heq ((hsnd A).trans (hsnd B).symm)
          _ = (B : Set (Fin d ⊕ Fin d)) := hre B
      have hh := Fintype.card_le_of_injective (fun A : S => (repr A).1) hinj
      simpa only [← hcard, Fintype.card_fin] using hh

/-- The actual target function is larger than the complete-bipartite example. -/
theorem f_two_ge_bipartite (k : ℕ) (hk : 2 ≤ k) :
    (k - 1)^2 + 1 ≤ Erdos20.f 2 k := by
  have ht : Erdos20Analysis.Threshold 2 k (Erdos20.f 2 k) :=
    Erdos20FiniteLemma.f_is_threshold 2 k (by decide)
  by_contra h
  have hle : Erdos20.f 2 k ≤ (bipFamily (k - 1)).ncard := by
    rw [bipFamily_ncard]
    omega
  obtain ⟨S, hSsub, hScard, hSsun⟩ :=
    ht (bipFamily (k - 1)) ⟨bipFamily_uniform _, hle⟩
  have hSsize : 2 ≤ S.ncard := by omega
  have hbound := bipFamily_sunflower_card_le (k - 1) hSsub hSsize hSsun
  omega

end Erdos20RankTwoAll
