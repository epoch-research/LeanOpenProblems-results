import Submission.BatchesPaths

/-! # Balanced bisection and the binary-layer `Part` bound

A graph supported on at most `2*m` vertices splits into two internal graphs
supported on at most `m` vertices apiece and one bipartite crossing graph.
At any depth only the internal graphs recurse; their vertex counts add.
-/

namespace EG.Batches

variable {V : Type*} {U : Finset V} {E : ES V}

theorem edges_empty_of_card_le_one (hG : Good U E) (hc : U.card ≤ 1) : E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨hne, ha, hb⟩ := hG a b he
    exact hne (Finset.card_le_one_iff.mp hc ha hb)

variable [DecidableEq V]

/-- All support and disjointness data for one step of the binary recursion. -/
structure Bisection (U : Finset V) (E : ES V) (m : ℕ) where
  left : Finset V
  right : Finset V
  cross : ES V
  left_sub : left ⊆ U
  right_sub : right ⊆ U
  disjoint : Disjoint left right
  left_le : left.card ≤ m
  right_le : right.card ≤ m
  card_sum : left.card + right.card = U.card
  good_left : Good left (inside E left)
  good_right : Good right (inside E right)
  good_cross : Good U cross
  cuts_cross : cuts U cross
  disjoint_internal : Disjoint (inside E left) (inside E right)
  disjoint_cross : Disjoint cross (inside E left ∪ inside E right)
  edges_eq : cross ∪ (inside E left ∪ inside E right) = E

private theorem mem_inside_pair {T : Finset V} {a b : V} :
    s(a,b) ∈ inside E T ↔ s(a,b) ∈ E ∧ a ∈ T ∧ b ∈ T := by
  simp [inside, Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]

private theorem inside_good (hG : Good U E) (T : Finset V) : Good T (inside E T) := by
  intro a b h
  obtain ⟨he, ha, hb⟩ := mem_inside_pair.mp h
  exact ⟨(hG a b he).1, ha, hb⟩

theorem exists_bisection (hG : Good U E) {m : ℕ} (hc : U.card ≤ 2*m) :
    Nonempty (Bisection U E m) := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (min_le_right m U.card)
  let B := U \ A
  let I := inside E A ∪ inside E B
  let X := E \ I
  have hB : B ⊆ U := Finset.sdiff_subset
  have hd : Disjoint A B := Finset.sdiff_disjoint.symm
  have hcardB : B.card = U.card - A.card := Finset.card_sdiff_of_subset hA
  have hI : I ⊆ E := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  refine ⟨⟨A, B, X, hA, hB, hd, by omega, by omega, by omega,
    inside_good hG _, inside_good hG _, fun a b he => hG a b (Finset.sdiff_subset he),
    ⟨A, hA, ?_⟩, ?_, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hI⟩⟩
  · intro a b hx
    obtain ⟨he, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨_, haU, hbU⟩ := hG a b he
    constructor
    · intro ha hb
      exact hnot (Finset.mem_union_left _ (mem_inside_pair.mpr ⟨he, ha, hb⟩))
    · intro hb
      by_contra ha
      exact hnot (Finset.mem_union_right _ (mem_inside_pair.mpr
        ⟨he, Finset.mem_sdiff.mpr ⟨haU, ha⟩, Finset.mem_sdiff.mpr ⟨hbU, hb⟩⟩))
  · apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    induction e using Sym2.inductionOn with
    | _ a b => exact Finset.disjoint_left.mp hd (mem_inside_pair.mp h₁).2.1
                 (mem_inside_pair.mp h₂).2.1

/-- Charging the crossing pieces at each of at most `k` levels gives
`2 * U.card * k` pieces, using the bipartite solver only on crossing edges. -/
theorem part_of_capacity (solve : BipartiteSolver V) {k : ℕ} (hG : Good U E)
    (hcap : U.card ≤ 2^k) : Part E (2 * U.card * k) := by
  induction k generalizing U E with
  | zero =>
    rw [edges_empty_of_card_le_one hG (by simpa using hcap), Nat.mul_zero]
    exact Part.empty
  | succ k ih =>
    obtain ⟨s⟩ := exists_bisection hG (m := 2^k) (by simpa [pow_succ, Nat.mul_comm] using hcap)
    have p := Part.union s.disjoint_cross (solve U s.cross s.good_cross s.cuts_cross)
      (Part.union s.disjoint_internal (ih s.good_left s.left_le) (ih s.good_right s.right_le))
    rw [s.edges_eq] at p
    apply p.weaken
    rw [← Nat.add_mul, ← Nat.mul_add, s.card_sum, Nat.mul_succ]; omega

/-- General graphs have the bit bound, with the *same* constant as the
bipartite hypothesis and one factor for the number of binary levels. -/
theorem part_bit_bound (solve : BipartiteSolver V) (U : Finset V) (E : ES V) (hG : Good U E) :
    Part E (2 * U.card * (U.card.log2 + 1)) :=
  part_of_capacity solve hG (Nat.le_of_lt Nat.lt_log2_self)

end EG.Batches
