import FormalConjecturesUtil

/-!
# Splitting a finite vertex set into edge expanders

The boundary sum is oriented: each edge between two distinct final parts is
counted twice. The potential `n * n.log2` pays once for each vertex on the
smaller side of each split, since the binary logarithm drops there by at
least one.
-/

namespace Erdos184.Core

open Finset
open scoped BigOperators

/-- Every cut within `Q` has at least `h` edges per vertex on the smaller side. -/
def Expands {V : Type*} (G : SimpleGraph V) (h : ℕ) (Q : Finset V) : Prop :=
  open scoped Classical in
  ∀ A ⊆ Q, h * min A.card (Q \ A).card ≤ (G.interedges A (Q \ A)).card

/-- Number of neighbors of `x` in `S`. No finiteness of the ambient type is needed. -/
noncomputable def degreeIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  open scoped Classical in
  (S.filter (G.Adj x)).card

private lemma log2_mono {i j : ℕ} (hij : i ≤ j) : i.log2 ≤ j.log2 := by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_monotone (b := 2) hij)

private lemma log2_split_of_le (a b : ℕ) (hab : a ≤ b) :
    a * a.log2 + b * b.log2 + a ≤ (a + b) * (a + b).log2 := by
  by_cases ha : a = 0
  · simp [ha]
  have h₁ : a.log2 + 1 ≤ (a + b).log2 := by
    rw [← Nat.log2_two_mul ha]
    exact log2_mono (by omega)
  have h₂ : b.log2 ≤ (a + b).log2 := log2_mono (by omega)
  calc
    a * a.log2 + b * b.log2 + a = a * (a.log2 + 1) + b * b.log2 := by ring
    _ ≤ a * (a + b).log2 + b * (a + b).log2 :=
      add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)
    _ = _ := (Nat.add_mul ..).symm

/-- One split consumes `min a b` units of the integer log potential. -/
theorem log2_split_potential (a b : ℕ) :
    a * a.log2 + b * b.log2 + min a b ≤ (a + b) * (a + b).log2 := by
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab] using log2_split_of_le a b hab
  · simpa only [min_eq_right hba, add_comm b a, add_comm (b * b.log2) (a * a.log2)]
      using log2_split_of_le b a hba

/-- Subtractive form of `log2_split_potential`. -/
theorem min_le_log2_potential_drop (a b : ℕ) :
    min a b ≤ (a + b) * (a + b).log2 - a * a.log2 - b * b.log2 := by
  have := log2_split_potential a b
  omega

variable {V : Type*} (G : SimpleGraph V)

/-- Evaluate the degree in a set using any adjacency decision procedure. -/
lemma degreeIn_eq_card_filter (S : Finset V) (x : V) [d : DecidablePred (G.Adj x)] :
    degreeIn G S x = (S.filter (G.Adj x)).card := by
  unfold degreeIn
  rw [Subsingleton.elim (fun y : V ↦ Classical.propDecidable (G.Adj x y)) d]


open scoped Classical in
/-- Interedges count the sum of degrees into the right-hand set. -/
theorem card_interedges_eq_sum_degreeIn (U T : Finset V) :
    (G.interedges U T).card = ∑ x ∈ U, degreeIn G T x := by
  simp only [SimpleGraph.interedges_def, card_filter, sum_product, degreeIn]

open scoped Classical in
lemma degreeIn_le_card (S : Finset V) (x : V) : degreeIn G S x ≤ S.card :=
  card_filter_le ..

open scoped Classical in
lemma card_interedges_swap (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  have := G.symm
  exact Rel.card_interedges_comm A B

variable [DecidableEq V]

/-- Use `Expands` with any chosen decision procedures. -/
theorem expands_iff [DecidableRel G.Adj] (h : ℕ) (Q : Finset V) :
    Expands G h Q ↔ ∀ A ⊆ Q, h * min A.card (Q \ A).card ≤ (G.interedges A (Q \ A)).card := by
  unfold Expands
  have heq : (fun a b : V ↦ Classical.propDecidable (a = b)) = ‹DecidableEq V› :=
    Subsingleton.elim _ _
  have hadj : (fun a b : V ↦ Classical.propDecidable (G.Adj a b)) = ‹DecidableRel G.Adj› :=
    Subsingleton.elim _ _
  rw [heq, hadj]

open scoped Classical in
/-- Degrees in a set split exactly over a subset and its complement in that set. -/
lemma degreeIn_add_sdiff {A S : Finset V} (hAS : A ⊆ S) (x : V) :
    degreeIn G A x + degreeIn G (S \ A) x = degreeIn G S x := by
  have heq : (S \ A).filter (G.Adj x) = S.filter (G.Adj x) \ A.filter (G.Adj x) := by
    ext y
    simp only [mem_filter, mem_sdiff]
    tauto
  simp only [degreeIn, heq, Nat.add_comm (A.filter _).card,
    card_sdiff_add_card_eq_card (filter_subset_filter _ hAS)]

open scoped Classical in
lemma card_interedges_add_sdiff (U : Finset V) {A S : Finset V} (hAS : A ⊆ S) :
    (G.interedges U A).card + (G.interedges U (S \ A)).card = (G.interedges U S).card := by
  simp only [card_interedges_eq_sum_degreeIn, ← sum_add_distrib, degreeIn_add_sdiff G hAS]

open scoped Classical in
/-- When the ambient set grows from `A` to `S`, a partition of `A` acquires
exactly the cut from `A` to `S \ A` in its outgoing boundary. -/
theorem sum_cut_grow {A S : Finset V} (hAS : A ⊆ S) (P : Finpartition A) :
    (∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card) =
      (∑ Q ∈ P.parts, (G.interedges Q (A \ Q)).card) + (G.interedges A (S \ A)).card := by
  have hc : (G.interedges A (S \ A)).card = ∑ Q ∈ P.parts, (G.interedges Q (S \ A)).card :=
    Rel.card_interedges_finpartition_left G.Adj P _
  rw [hc, ← sum_add_distrib]
  refine sum_congr rfl fun Q hQ ↦ ?_
  have hQA := P.subset hQ
  have h₁ := card_interedges_add_sdiff G Q hAS
  have h₂ := card_interedges_add_sdiff G Q hQA
  have h₃ := card_interedges_add_sdiff G Q (hQA.trans hAS)
  omega

private lemma parts_disjoint_of_disjoint {A B : Finset V} (P : Finpartition A)
    (R : Finpartition B) (hAB : Disjoint A B) : Disjoint P.parts R.parts := by
  refine disjoint_left.mpr fun Q hQP hQR ↦ ?_
  obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hQP
  exact disjoint_left.mp hAB (P.subset hQP hv) (R.subset hQR hv)

private def mergeParts {A B S : Finset V} (P : Finpartition A) (R : Finpartition B)
    (hAB : Disjoint A B) (hS : A ∪ B = S) : Finpartition S where
  parts := P.parts ∪ R.parts
  supIndep := by
    apply supIndep_iff_pairwiseDisjoint.mpr
    intro Q hQ T hT hne
    rcases mem_union.mp hQ with hQ | hQ <;> rcases mem_union.mp hT with hT | hT
    · exact P.disjoint hQ hT hne
    · exact hAB.mono (P.le hQ) (R.le hT)
    · exact hAB.symm.mono (R.le hQ) (P.le hT)
    · exact R.disjoint hQ hT hne
  sup_parts := by rw [sup_union, P.sup_parts, R.sup_parts]; exact hS
  bot_notMem := by simpa only [mem_union, not_or] using And.intro P.bot_notMem R.bot_notMem

open scoped Classical in
/-- Exact boundary recurrence for independently partitioning both sides of a cut. -/
theorem sum_cut_split {A S : Finset V} (hAS : A ⊆ S) (P : Finpartition A)
    (R : Finpartition (S \ A)) :
    (∑ Q ∈ P.parts ∪ R.parts, (G.interedges Q (S \ Q)).card) =
      (∑ Q ∈ P.parts, (G.interedges Q (A \ Q)).card) +
      (∑ Q ∈ R.parts, (G.interedges Q ((S \ A) \ Q)).card) +
      2 * (G.interedges A (S \ A)).card := by
  rw [sum_union (parts_disjoint_of_disjoint P R disjoint_sdiff), sum_cut_grow G hAS P,
    sum_cut_grow G sdiff_subset R, Finset.sdiff_sdiff_eq_self hAS, card_interedges_swap G (S \ A) A]
  omega

open scoped Classical in
/-- Split at cuts that fail `Expands`. The boundary is bounded by twice the
expansion parameter times the integer log potential, even for empty sets. -/
theorem exists_expanding_finpartition_log2 (h : ℕ) (S : Finset V) :
    ∃ P : Finpartition S, (∀ Q ∈ P.parts, Expands G h Q) ∧
      (∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card) ≤ 2 * h * S.card * S.card.log2 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : Expands G h S
    · let P : Finpartition S := ⊤
      have hpart : ∀ Q ∈ P.parts, Q = S :=
        fun _ hQ ↦ mem_singleton.mp (Finpartition.parts_top_subset S hQ)
      refine ⟨P, fun Q hQ ↦ (hpart Q hQ).symm ▸ hS, ?_⟩
      have hzero : (∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card) = 0 := by
        refine sum_eq_zero fun Q hQ ↦ ?_
        simp [hpart Q hQ, SimpleGraph.interedges_def]
      rw [hzero]
      exact Nat.zero_le _
    · rw [expands_iff G h S] at hS
      push Not at hS
      obtain ⟨A, hAS, hcut⟩ := hS
      have hmin : 0 < min A.card (S \ A).card :=
        Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hcut)
      have hA : A.Nonempty := card_pos.mp (lt_of_lt_of_le hmin (min_le_left ..))
      have hB : (S \ A).Nonempty := card_pos.mp (lt_of_lt_of_le hmin (min_le_right ..))
      have hlt : A ⊂ S := by
        obtain ⟨x, hx⟩ := hB
        exact (ssubset_iff_of_subset hAS).mpr ⟨x, mem_sdiff.mp hx⟩
      obtain ⟨P, hP, hbP⟩ := ih A hlt
      obtain ⟨R, hR, hbR⟩ := ih (S \ A) (sdiff_ssubset hAS hA)
      have hcard : A.card + (S \ A).card = S.card := by
        rw [Nat.add_comm, card_sdiff_add_card_eq_card hAS]
      have hpot := log2_split_potential A.card (S \ A).card
      rw [hcard] at hpot
      refine ⟨mergeParts P R disjoint_sdiff (union_sdiff_of_subset hAS), ?_, ?_⟩
      · intro Q hQ
        exact (mem_union.mp hQ).elim (hP Q) (hR Q)
      · change (∑ Q ∈ P.parts ∪ R.parts, (G.interedges Q (S \ Q)).card) ≤ _
        rw [sum_cut_split G hAS P R]
        calc
          _ ≤ 2 * h * A.card * A.card.log2 + 2 * h * (S \ A).card * (S \ A).card.log2 +
                2 * (h * min A.card (S \ A).card) :=
            add_le_add (add_le_add hbP hbR) (Nat.mul_le_mul_left 2 hcut.le)
          _ = 2 * h * (A.card * A.card.log2 + (S \ A).card * (S \ A).card.log2 +
                min A.card (S \ A).card) := by ring
          _ ≤ 2 * h * (S.card * S.card.log2) := Nat.mul_le_mul_left _ hpot
          _ = _ := by ring

open scoped Classical in
/-- Expansion partition with the convenient padded logarithm in its boundary budget. -/
theorem exists_expanding_finpartition (h : ℕ) (S : Finset V) :
    ∃ P : Finpartition S, (∀ Q ∈ P.parts, Expands G h Q) ∧
      (∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card) ≤ 2 * h * S.card * (S.card.log2 + 1) := by
  obtain ⟨P, hP, hcut⟩ := exists_expanding_finpartition_log2 G h S
  exact ⟨P, hP, hcut.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

open scoped Classical in
/-- The total outgoing cut degree can equivalently be summed vertex by vertex. -/
theorem sum_part_outdegree_eq {S : Finset V} (P : Finpartition S) :
    (∑ x ∈ S, degreeIn G (S \ P.part x) x) = ∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card := by
  have hsum := sum_biUnion (f := fun x ↦ degreeIn G (S \ P.part x) x) P.disjoint
  rw [P.biUnion_parts] at hsum
  refine hsum.trans (sum_congr rfl fun Q hQ ↦ ?_)
  rw [card_interedges_eq_sum_degreeIn]
  exact sum_congr rfl fun x hx ↦ by rw [P.part_eq_of_mem hQ hx]

open scoped Classical in
/-- Every `F`-vertex in a part of size strictly below `δ / 2` sends at least
half its guaranteed degree outside the part. Stated without any division. -/
theorem small_parts_card_mul_le {S F : Finset V} (P : Finpartition S) (hFS : F ⊆ S)
    {δ : ℕ} (hdeg : ∀ x ∈ F, δ ≤ degreeIn G S x) :
    (F.filter fun x ↦ 2 * (P.part x).card < δ).card * δ ≤
      2 * ∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card := by
  let B := F.filter fun x ↦ 2 * (P.part x).card < δ
  have hBS : B ⊆ S := (filter_subset _ _).trans hFS
  have hB : ∀ x ∈ B, δ ≤ 2 * degreeIn G (S \ P.part x) x := by
    intro x hx
    obtain ⟨hxF, hsmall⟩ := mem_filter.mp hx
    have htotal := hdeg x hxF
    have hsplit := degreeIn_add_sdiff G (P.part_subset x) x
    have hinside := degreeIn_le_card G (P.part x) x
    omega
  calc
    B.card * δ = ∑ _x ∈ B, δ := by simp
    _ ≤ ∑ x ∈ B, 2 * degreeIn G (S \ P.part x) x := sum_le_sum hB
    _ ≤ ∑ x ∈ S, 2 * degreeIn G (S \ P.part x) x := sum_le_sum_of_subset hBS
    _ = _ := by rw [← mul_sum, sum_part_outdegree_eq]

open scoped Classical in
/-- The small-part count for any partition satisfying the split boundary budget. -/
theorem small_parts_card_le {S F : Finset V} (P : Finpartition S) (hFS : F ⊆ S)
    {δ h : ℕ} (hδ : 0 < δ) (hdeg : ∀ x ∈ F, δ ≤ degreeIn G S x)
    (hcut : (∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card) ≤
      2 * h * S.card * (S.card.log2 + 1)) :
    (F.filter fun x ↦ 2 * (P.part x).card < δ).card ≤ 4 * h * S.card * (S.card.log2 + 1) / δ := by
  apply (Nat.le_div_iff_mul_le hδ).mpr
  calc
    _ ≤ 2 * ∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card := small_parts_card_mul_le G P hFS hdeg
    _ ≤ 2 * (2 * h * S.card * (S.card.log2 + 1)) := Nat.mul_le_mul_left _ hcut
    _ = _ := by ring

/-- Packing bound for the parts of size at least half of `δ`, without division. -/
theorem big_parts_card_mul_le {S : Finset V} (P : Finpartition S) (δ : ℕ) :
    (P.parts.filter fun Q ↦ δ ≤ 2 * Q.card).card * δ ≤ 2 * S.card := by
  let B := P.parts.filter fun Q ↦ δ ≤ 2 * Q.card
  calc
    B.card * δ = ∑ _Q ∈ B, δ := by simp
    _ ≤ ∑ Q ∈ B, 2 * Q.card := sum_le_sum fun _ hQ ↦ (mem_filter.mp hQ).2
    _ ≤ ∑ Q ∈ P.parts, 2 * Q.card := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [← mul_sum, P.sum_card_parts]

/-- There are at most `2 * S.card / δ` parts of size at least half of `δ`. -/
theorem big_parts_card_le {S : Finset V} (P : Finpartition S) {δ : ℕ} (hδ : 0 < δ) :
    (P.parts.filter fun Q ↦ δ ≤ 2 * Q.card).card ≤ 2 * S.card / δ :=
  (Nat.le_div_iff_mul_le hδ).mpr (big_parts_card_mul_le P δ)

open scoped Classical in
/-- Expanding clusters, their total boundary, and the size estimates for the
high-degree vertices of `F`. Using `2 * Q.card` avoids rounding `δ / 2`. -/
theorem exists_expanding_finpartition_with_sizes (h : ℕ) {S F : Finset V} (hFS : F ⊆ S)
    {δ : ℕ} (hδ : 0 < δ) (hdeg : ∀ x ∈ F, δ ≤ degreeIn G S x) :
    ∃ P : Finpartition S, (∀ Q ∈ P.parts, Expands G h Q) ∧
      (∑ Q ∈ P.parts, (G.interedges Q (S \ Q)).card) ≤ 2 * h * S.card * (S.card.log2 + 1) ∧
      (F.filter fun x ↦ 2 * (P.part x).card < δ).card ≤ 4 * h * S.card * (S.card.log2 + 1) / δ ∧
      (P.parts.filter fun Q ↦ δ ≤ 2 * Q.card).card ≤ 2 * S.card / δ := by
  obtain ⟨P, hP, hcut⟩ := exists_expanding_finpartition G h S
  exact ⟨P, hP, hcut, small_parts_card_le G P hFS hδ hdeg hcut, big_parts_card_le P hδ⟩

end Erdos184.Core
