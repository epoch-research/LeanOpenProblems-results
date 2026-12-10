import FormalConjecturesUtil

/-!
# A graph-independent bounded branching certificate

An obstruction label has a finite set of edges. If every set of at most `s`
edges misses some obstruction, and every obstruction uses at most `L` edges,
a family of at most `sum (i = 0..s), L^i` obstructions already has this property.

This is only the elementary branching argument. For the Erdős 74 investigation,
the bounded-length odd-cycle oracle must be proved separately. No graph witness,
persistence result, or theorem from Submission.Spec is assumed or imported.
-/

namespace E74

open scoped BigOperators

/-- Number of nodes in a full branching tree through depth `s`, including the root. -/
def branchNodes (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => 1 + L * branchNodes L s

lemma branchNodes_eq_sum (L s : ℕ) :
    branchNodes L s = ∑ i ∈ Finset.range (s + 1), L ^ i := by
  induction s with
  | zero => simp [branchNodes]
  | succ s ih =>
    rw [branchNodes, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    simp [Nat.add_comm]

universe u v w
variable {E : Type u} {B : Type v}

/-- A small family of obstructions certifies that no `s`-element set hits them
all. Labels can be cycles, closed walks, or any other objects with finite edge sets.
Neither the ambient edge type nor the label family needs to be finite. -/
theorem exists_small_certificate [DecidableEq E] (edges : B → Finset E)
    (C : Set B) (L s : ℕ)
    (hsize : ∀ b ∈ C, (edges b).card ≤ L)
    (horacle : ∀ X : Finset E, X.card ≤ s → ∃ b ∈ C, Disjoint (edges b) X) :
    ∃ F : Finset B, (↑F : Set B) ⊆ C ∧ F.card ≤ branchNodes L s ∧
      ∀ X : Finset E, X.card ≤ s → ∃ b ∈ F, Disjoint (edges b) X := by
  classical
  induction s generalizing C with
  | zero =>
    obtain ⟨b, hb, _⟩ := horacle ∅ (by simp)
    refine ⟨{b}, ?_, by simp [branchNodes], ?_⟩
    · simpa using hb
    · intro X hX
      have hX0 : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)
      exact ⟨b, by simp, by simp [hX0]⟩
  | succ s ih =>
    obtain ⟨b₀, hb₀, _⟩ := horacle ∅ (by simp)
    have horacle' (e : E) (X : Finset E) (hX : X.card ≤ s) :
        ∃ b ∈ ({b | b ∈ C ∧ e ∉ edges b} : Set B), Disjoint (edges b) X := by
      have hXi : (insert e X).card ≤ s + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hX)
      obtain ⟨b, hb, hd⟩ := horacle (insert e X) hXi
      have hd' : e ∉ edges b ∧ Disjoint (edges b) X :=
        Finset.disjoint_insert_right.mp hd
      exact ⟨b, ⟨hb, hd'.1⟩, hd'.2⟩
    choose F hmem hcard hhit using fun e : (edges b₀) =>
      ih (C := {b | b ∈ C ∧ e.val ∉ edges b})
        (fun b hb => hsize b hb.1) (horacle' e.val)
    let F₀ : Finset B := insert b₀ (Finset.univ.biUnion F)
    refine ⟨F₀, ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hb₀
      · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hb
        exact (hmem e he).1
    · calc
        F₀.card ≤ (Finset.univ.biUnion F).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ e : (edges b₀), (F e).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
        _ ≤ (∑ _e : (edges b₀), branchNodes L s) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum (fun e _ => hcard e)) 1
        _ = (edges b₀).card * branchNodes L s + 1 := by simp
        _ ≤ L * branchNodes L s + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (hsize b₀ hb₀)) 1
        _ = branchNodes L (s + 1) := by simp [branchNodes, Nat.add_comm]
    · intro X hX
      by_cases hd₀ : Disjoint (edges b₀) X
      · exact ⟨b₀, Finset.mem_insert_self _ _, hd₀⟩
      · obtain ⟨e, he, heX⟩ := Finset.not_disjoint_iff.mp hd₀
        have hXe : (X.erase e).card ≤ s := by
          have := Finset.card_erase_add_one heX
          omega
        obtain ⟨b, hb, hd⟩ := hhit ⟨e, he⟩ (X.erase e) hXe
        refine ⟨b, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨⟨e, he⟩, Finset.mem_univ _, hb⟩), ?_⟩
        have havoid : e ∉ edges b := (hmem ⟨e, he⟩ hb).2
        apply Finset.disjoint_left.mpr
        intro a ha haX
        by_cases hae : a = e
        · subst a
          exact havoid ha
        · exact Finset.disjoint_left.mp hd ha (Finset.mem_erase.mpr ⟨hae, haX⟩)

/-- If each selected obstruction uses at most `M` vertices (or other payload
objects), the union uses at most `M * sum (i = 0..s), L^i` of them. -/
theorem certificate_union_card_le {V : Type w} [DecidableEq V]
    (F : Finset B) (support : B → Finset V) (L s M : ℕ)
    (hF : F.card ≤ branchNodes L s) (hsize : ∀ b ∈ F, (support b).card ≤ M) :
    (F.biUnion support).card ≤ M * ∑ i ∈ Finset.range (s + 1), L ^ i := by
  calc
    (F.biUnion support).card ≤ ∑ b ∈ F, (support b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ F, M := Finset.sum_le_sum hsize
    _ = M * F.card := by simp [Nat.mul_comm]
    _ ≤ M * branchNodes L s := Nat.mul_le_mul_left M hF
    _ = M * ∑ i ∈ Finset.range (s + 1), L ^ i := by rw [branchNodes_eq_sum]


end E74
