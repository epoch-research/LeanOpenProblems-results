import Submission.ThetaFamilyEmbedding

/-!
# A finite packing and transversal lemma

A maximal disjoint subfamily of sets gives a small transversal.  This
simple greedy lemma will also apply to longer paths: it is independent of
any graph-theoretic extremal bound.
-/

open Finset
open scoped Classical

namespace E571ThetaFamilyPacking

/-- If a finite family has no `p` pairwise-disjoint members, each member
has at most `r` vertices, and no member is empty, then there is a set of at
most `(p-1)r` vertices meeting every member. -/
theorem exists_small_transversal {A V : Type*} [DecidableEq A] [DecidableEq V]
    (F : Finset A) (support : A → Finset V) (p r : ℕ) (hp : 0 < p)
    (hsize : ∀ a ∈ F, (support a).card ≤ r)
    (hnonempty : ∀ a ∈ F, (support a).Nonempty)
    (hno : ∀ M : Finset A, M ⊆ F →
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (support a) (support b)) → M.card < p) :
    ∃ C : Finset V, C.card ≤ (p-1)*r ∧
      ∀ a ∈ F, ∃ v ∈ C, v ∈ support a := by
  classical
  let Good (M : Finset A) : Prop :=
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (support a) (support b)
  letI : DecidablePred Good := fun _ => Classical.propDecidable _
  let packings : Finset (Finset A) := F.powerset.filter Good
  have hempty : (∅ : Finset A) ∈ packings := by simp [packings, Good]
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image packings Finset.card ⟨∅, hempty⟩
  have hMsub : M ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have hMdisj : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (support a) (support b) :=
    (Finset.mem_filter.mp hM).2
  have hMcard : M.card ≤ p-1 := by have h := hno M hMsub hMdisj; omega
  let C : Finset V := M.biUnion support
  have hC : C.card ≤ (p-1)*r := by
    calc
      _ ≤ M.card*r := Finset.card_biUnion_le_card_mul M support r
        (fun a ha => hsize a (hMsub ha))
      _ ≤ (p-1)*r := Nat.mul_le_mul_right r hMcard
  refine ⟨C, hC, ?_⟩
  intro a ha
  by_contra hcov
  have hdisj : Disjoint (support a) C := by
    apply Finset.disjoint_left.mpr
    intro v hva hvC
    exact hcov ⟨v, hvC, hva⟩
  have haM : a ∉ M := by
    intro haM'
    obtain ⟨v, hv⟩ := hnonempty a ha
    exact (Finset.disjoint_left.mp hdisj) hv (Finset.mem_biUnion.mpr ⟨a, haM', hv⟩)
  have hwith (b : A) (hb : b ∈ M) : Disjoint (support a) (support b) := by
    apply Finset.disjoint_left.mpr
    intro v hva hvb
    exact (Finset.disjoint_left.mp hdisj) hva (Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩)
  have hins : insert a M ∈ packings := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hMsub), ?_⟩
    change ∀ u ∈ insert a M, ∀ v ∈ insert a M, u ≠ v → Disjoint (support u) (support v)
    intro u hu v hv huv
    simp only [Finset.mem_insert] at hu hv
    rcases hu with hu | hu
    · subst u
      rcases hv with hv | hv
      · subst v; exact (huv rfl).elim
      · exact hwith v hv
    · rcases hv with hv | hv
      · subst v; exact (hwith u hu).symm
      · exact hMdisj u hu v hv huv
  have hle := hmax (insert a M) hins
  rw [Finset.card_insert_of_notMem haM] at hle
  omega

/-- If each vertex occurs in at most `B` members, the same packing argument
bounds the entire family by `(p-1)rB`. -/
theorem card_le_of_no_large_packing {A V : Type*} [DecidableEq A] [DecidableEq V]
    (F : Finset A) (support : A → Finset V) (p r B : ℕ) (hp : 0 < p)
    (hsize : ∀ a ∈ F, (support a).card ≤ r)
    (hnonempty : ∀ a ∈ F, (support a).Nonempty)
    (hfiber : ∀ v, (F.filter fun a => v ∈ support a).card ≤ B)
    (hno : ∀ M : Finset A, M ⊆ F →
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (support a) (support b)) → M.card < p) :
    F.card ≤ (p-1)*r*B := by
  classical
  obtain ⟨C, hC, hcover⟩ := exists_small_transversal F support p r hp hsize hnonempty hno
  let fibers (v : V) : Finset A := F.filter fun a => v ∈ support a
  have hsub : F ⊆ C.biUnion fibers := by
    intro a ha
    obtain ⟨v, hvC, hva⟩ := hcover a ha
    exact Finset.mem_biUnion.mpr ⟨v, hvC, Finset.mem_filter.mpr ⟨ha, hva⟩⟩
  calc
    _ ≤ (C.biUnion fibers).card := Finset.card_le_card hsub
    _ ≤ C.card*B := Finset.card_biUnion_le_card_mul C fibers B (fun v _ => hfiber v)
    _ ≤ (p-1)*r*B := Nat.mul_le_mul_right B hC

end E571ThetaFamilyPacking
