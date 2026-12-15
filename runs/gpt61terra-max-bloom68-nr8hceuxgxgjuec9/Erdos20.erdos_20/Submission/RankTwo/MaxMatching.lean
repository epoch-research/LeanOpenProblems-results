import Submission.RankTwo.BasicBound

/-!
# A maximum matching and its length-three augmenting obstruction

We work with disjoint finite 2-set families, rather than introduce another
edge representation.  The augmentation lemma is graph-theoretic and does
not depend on any sunflower conjecture.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- Select a maximum-cardinality pairwise-disjoint subfamily. -/
theorem exists_maximum_packing {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) :
    ∃ P : Finset (Finset α), P ⊆ F ∧ DisjointPacking P ∧
      ∀ Q ⊆ F, DisjointPacking Q → Q.card ≤ P.card := by
  classical
  let candidates : Finset (Finset (Finset α)) := F.powerset.filter DisjointPacking
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates, DisjointPacking]
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  have hPc : P ⊆ F ∧ DisjointPacking P := by simpa [candidates] using hP
  refine ⟨P, hPc.1, hPc.2, ?_⟩
  intro Q hQF hQdisj
  apply hmax Q
  simpa [candidates] using And.intro hQF hQdisj

/-- The vertices of a maximum matching cover every nonempty edge. -/
theorem maximum_packing_cover {α : Type} [DecidableEq α]
    (F P : Finset (Finset α)) (hPF : P ⊆ F) (hPdisj : DisjointPacking P)
    (hmax : ∀ Q ⊆ F, DisjointPacking Q → Q.card ≤ P.card) :
    ∀ A ∈ F, A.Nonempty → ∃ x ∈ A, x ∈ P.biUnion id := by
  classical
  intro A hAF hAne
  by_contra hcover
  have hdisj : ∀ B ∈ P, Disjoint A B := by
    intro B hBP
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    exact hcover ⟨x, hxA, Finset.mem_biUnion.mpr ⟨B, hBP, hxB⟩⟩
  have hAnot : A ∉ P := by
    intro hAP
    obtain ⟨x, hxA⟩ := hAne
    exact (Finset.disjoint_left.mp (hdisj A hAP)) hxA hxA
  have hpnew : DisjointPacking (insert A P) := by
    dsimp [DisjointPacking] at hPdisj ⊢
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨hPdisj, ?_⟩
    intro B hBP hne
    exact ⟨hdisj B hBP, (hdisj B hBP).symm⟩
  have hsub : insert A P ⊆ F := by
    simp [Finset.insert_subset, hAF, hPF]
  have hc := hmax (insert A P) hsub hpnew
  rw [Finset.card_insert_of_notMem hAnot] at hc
  omega

/-- The standard length-three augmentation: for a maximum matching edge
    `E = ab`, if `au` and `bv` go to unmatched vertices, then `u = v`.
    Otherwise remove `E` and add the two disjoint edges. -/
theorem maximum_packing_no_augment3 {α : Type} [DecidableEq α]
    (F P : Finset (Finset α)) (hPF : P ⊆ F) (hPdisj : DisjointPacking P)
    (hmax : ∀ Q ⊆ F, DisjointPacking Q → Q.card ≤ P.card)
    {E : Finset α} (hEP : E ∈ P) {a b u v : α}
    (haE : a ∈ E) (hbE : b ∈ E) (hab : a ≠ b)
    (hu : u ∉ P.biUnion id) (hv : v ∉ P.biUnion id)
    (hAu : ({a, u} : Finset α) ∈ F) (hBv : ({b, v} : Finset α) ∈ F) :
    u = v := by
  classical
  by_contra huv
  let A : Finset α := {a, u}
  let B : Finset α := {b, v}
  have haC : a ∈ P.biUnion id := Finset.mem_biUnion.mpr ⟨E, hEP, haE⟩
  have hbC : b ∈ P.biUnion id := Finset.mem_biUnion.mpr ⟨E, hEP, hbE⟩
  have hav : a ≠ v := fun h => hv (h ▸ haC)
  have hub : u ≠ b := fun h => hu (h ▸ hbC)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact hab h
    · exact hav h
    · exact hub h
    · exact huv h
  have hAnotP : A ∉ P := by
    intro hAP
    exact hu (Finset.mem_biUnion.mpr ⟨A, hAP, by simp [A]⟩)
  have hBnotP : B ∉ P := by
    intro hBP
    exact hv (Finset.mem_biUnion.mpr ⟨B, hBP, by simp [B]⟩)
  have hArest : ∀ D ∈ P.erase E, Disjoint A D := by
    intro D hD
    have hDP : D ∈ P := Finset.mem_of_mem_erase hD
    have hED : E ≠ D := (Finset.mem_erase.mp hD).1.symm
    have hd := hPdisj hEP hDP hED
    apply Finset.disjoint_left.mpr
    intro x hxA hxD
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl
    · exact (Finset.disjoint_left.mp hd) haE hxD
    · exact hu (Finset.mem_biUnion.mpr ⟨D, hDP, hxD⟩)
  have hBrest : ∀ D ∈ P.erase E, Disjoint B D := by
    intro D hD
    have hDP : D ∈ P := Finset.mem_of_mem_erase hD
    have hED : E ≠ D := (Finset.mem_erase.mp hD).1.symm
    have hd := hPdisj hEP hDP hED
    apply Finset.disjoint_left.mpr
    intro x hxB hxD
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hxB
    rcases hxB with rfl | rfl
    · exact (Finset.disjoint_left.mp hd) hbE hxD
    · exact hv (Finset.mem_biUnion.mpr ⟨D, hDP, hxD⟩)
  have hrest : DisjointPacking (P.erase E) := by
    intro D hD D' hD' hne
    exact hPdisj (Finset.mem_of_mem_erase hD) (Finset.mem_of_mem_erase hD') hne
  have hnew : DisjointPacking (insert A (insert B (P.erase E))) := by
    unfold DisjointPacking
    rw [Finset.coe_insert, Set.pairwise_insert]
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hrest, ?_⟩
      intro D hD _
      exact ⟨hBrest D hD, (hBrest D hD).symm⟩
    · intro D hD _
      simp only [Finset.mem_coe, Finset.mem_insert] at hD
      rcases hD with rfl | hD
      · exact ⟨hAB, hAB.symm⟩
      · exact ⟨hArest D hD, (hArest D hD).symm⟩
  have hnewsub : insert A (insert B (P.erase E)) ⊆ F := by
    exact Finset.insert_subset hAu (Finset.insert_subset hBv
      ((Finset.erase_subset _ _).trans hPF))
  have hAneB : A ≠ B := by
    intro h
    have ha : a ∈ A := by simp [A]
    rw [h] at ha
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · exact hab ha
    · exact hav ha
  have hBnot : B ∉ P.erase E := fun h => hBnotP (Finset.mem_of_mem_erase h)
  have hAnot : A ∉ insert B (P.erase E) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hAneB, fun h => hAnotP (Finset.mem_of_mem_erase h)⟩
  have hc : (insert A (insert B (P.erase E))).card = P.card + 1 := by
    rw [Finset.card_insert_of_notMem hAnot, Finset.card_insert_of_notMem hBnot,
      Finset.card_erase_of_mem hEP]
    have hp : 0 < P.card := Finset.card_pos.mpr ⟨E, hEP⟩
    omega
  have hh := hmax (insert A (insert B (P.erase E))) hnewsub hnew
  rw [hc] at hh
  omega

/-- An external edge incident to a covered vertex has exactly one other,
    uncovered, endpoint. -/
theorem external_edge_eq_pair {α : Type} [DecidableEq α]
    {A C : Finset α} {a : α} (hA : A.card = 2) (haA : a ∈ A) (haC : a ∈ C)
    (hout : (A \ C).Nonempty) : ∃ u ∉ C, A = {a, u} := by
  obtain ⟨u, hu⟩ := hout
  have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
  have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
  have hau : a ≠ u := fun h => huC (h ▸ haC)
  have hsub : ({a, u} : Finset α) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haA
    · exact huA
  have hcard : A.card ≤ ({a, u} : Finset α).card := by rw [hA, Finset.card_pair hau]
  exact ⟨u, huC, (Finset.eq_of_subset_of_card_le hsub hcard).symm⟩

end Erdos20RankTwoAll
