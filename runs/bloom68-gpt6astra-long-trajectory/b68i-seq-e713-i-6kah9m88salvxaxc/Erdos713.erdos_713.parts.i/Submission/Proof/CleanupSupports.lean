import Submission.Proof.CleanupPeeling
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Actual bounded-incidence supports
Families are indexed actual finite sets of PHYSICAL vertices. Repeated supports
are allowed and count against incidence. Global disjointness always concerns
the whole selected family, never two separate shores. Singleton padding adds
only auxiliary support indices, not physical vertices.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype
namespace Cleanup
universe u v
noncomputable section
open scoped Classical
variable {α : Type u} {ι : Type v} [Fintype α] [Fintype ι]

/-- All support indices containing a given physical vertex. -/
def incidence (S : ι → Finset α) (x : α) : Finset ι := univ.filter (x ∈ S ·)

omit [Fintype α] in
@[simp] lemma mem_incidence (S : ι → Finset α) (x : α) (i : ι) :
    i ∈ incidence S x ↔ x ∈ S i := by simp [incidence]

/-- The order bound counts physical vertices with their actual incidence. -/
theorem support_order_le (S : ι → Finset α) (μ : ℕ)
    (hne : ∀ i, (S i).Nonempty) (hμ : ∀ x, (incidence S x).card ≤ μ) :
    Fintype.card ι ≤ μ * Fintype.card α := by
  have hcover : (univ : Finset ι) ⊆ (univ : Finset α).biUnion (incidence S) := by
    intro i _
    obtain ⟨x, hx⟩ := hne i
    exact mem_biUnion.mpr ⟨x, mem_univ _, (mem_incidence S x i).mpr hx⟩
  calc
    Fintype.card ι = (univ : Finset ι).card := card_univ.symm
    _ ≤ ((univ : Finset α).biUnion (incidence S)).card := card_le_card hcover
    _ ≤ ∑ x : α, (incidence S x).card := card_biUnion_le
    _ ≤ ∑ _x : α, μ := sum_le_sum (fun x _ => hμ x)
    _ = μ * Fintype.card α := by simp [Nat.mul_comm]

omit [Fintype α] in
lemma incidence_le_one (S : ι → Finset α)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (x : α) :
    (incidence S x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hij
  exact disjoint_left.mp (hS hij) ((mem_incidence S x i).mp hi) ((mem_incidence S x j).mp hj)

lemma disjoint_support_order_le (S : ι → Finset α)
    (hne : ∀ i, (S i).Nonempty) (hS : Pairwise (fun i j => Disjoint (S i) (S j))) :
    Fintype.card ι ≤ Fintype.card α := by
  simpa using support_order_le S 1 hne (incidence_le_one S hS)

/-- The actual support-pair graph: an edge means an existing physical cross edge.
This is not a complete-block graph and imposes no induced-subgraph condition. -/
def supportGraph (J : SimpleGraph α) (S : ι → Finset α) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ x ∈ S i, ∃ y ∈ S j, J.Adj x y
  symm := ⟨by
    rintro i j ⟨hne, x, hx, y, hy, hxy⟩
    exact ⟨hne.symm, y, hy, x, hx, hxy.symm⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

/-- The intersection/conflict graph on actual supports. -/
def conflictGraph (S : ι → Finset α) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ¬ Disjoint (S i) (S j)
  symm := ⟨by intro i j h; exact ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

/-- Precise degree bound before disjointization: each physical neighbor is
charged at most `μ` times. -/
theorem support_degree_le_sum (J : SimpleGraph α) (S : ι → Finset α) (μ : ℕ)
    (hμ : ∀ x, (incidence S x).card ≤ μ) (i : ι) :
    (supportGraph J S).degree i ≤ ∑ x ∈ S i, J.degree x * μ := by
  have hcover : (supportGraph J S).neighborFinset i ⊆
      (S i).biUnion (fun x => (J.neighborFinset x).biUnion (incidence S)) := by
    intro j hj
    obtain ⟨_, x, hx, y, hy, hxy⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
    exact mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr
      ⟨y, (J.mem_neighborFinset x y).mpr hxy, (mem_incidence S y j).mpr hy⟩⟩
  calc
    _ = ((supportGraph J S).neighborFinset i).card := by
      exact (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ ((S i).biUnion (fun x => (J.neighborFinset x).biUnion (incidence S))).card :=
      card_le_card hcover
    _ ≤ ∑ x ∈ S i, ((J.neighborFinset x).biUnion (incidence S)).card := card_biUnion_le
    _ ≤ ∑ x ∈ S i, J.degree x * μ := by
      apply sum_le_sum
      intro x _
      calc
        _ ≤ ∑ y ∈ J.neighborFinset x, (incidence S y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ J.neighborFinset x, μ := sum_le_sum (fun y _ => hμ y)
        _ = J.degree x * μ := by simp

/-- General bounded-incidence auxiliary degree, with the necessary `μ` factor. -/
theorem support_degree_le (J : SimpleGraph α) (S : ι → Finset α) (K μ d : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (hμ : ∀ x, (incidence S x).card ≤ μ)
    (hd : ∀ x, J.degree x ≤ d) (i : ι) :
    (supportGraph J S).degree i ≤ K * μ * d := by
  calc
    _ ≤ ∑ x ∈ S i, J.degree x * μ := support_degree_le_sum J S μ hμ i
    _ ≤ ∑ _x ∈ S i, d * μ := sum_le_sum (fun x _ => Nat.mul_le_mul_right μ (hd x))
    _ = (S i).card * (d * μ) := by simp
    _ ≤ K * (d * μ) := Nat.mul_le_mul_right _ (hK i)
    _ = K * μ * d := by ac_rfl

/-- On globally disjoint supports the physical cap is exactly `K Δ(J)`. -/
theorem disjoint_support_degree_le (J : SimpleGraph α) (S : ι → Finset α) (K d : ℕ)
    (hK : ∀ i, (S i).card ≤ K)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hd : ∀ x, J.degree x ≤ d) (i : ι) :
    (supportGraph J S).degree i ≤ K * d := by
  simpa using support_degree_le J S K 1 d hK (incidence_le_one S hS) hd i

omit [Fintype α] in
/-- Conflict degree with the self-support removed at each physical vertex. -/
theorem conflict_degree_le (S : ι → Finset α) (K μ : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (hμ : ∀ x, (incidence S x).card ≤ μ) (i : ι) :
    (conflictGraph S).degree i ≤ K * (μ - 1) := by
  have hcover : (conflictGraph S).neighborFinset i ⊆
      (S i).biUnion (fun x => (incidence S x).erase i) := by
    intro j hj
    obtain ⟨hij, hd⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
    obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨x, hx, mem_erase.mpr ⟨hij.symm, (mem_incidence S x j).mpr hy⟩⟩
  calc
    _ = ((conflictGraph S).neighborFinset i).card :=
      (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
    _ ≤ ((S i).biUnion (fun x => (incidence S x).erase i)).card := card_le_card hcover
    _ ≤ ∑ x ∈ S i, ((incidence S x).erase i).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S i, (μ - 1) := by
      apply sum_le_sum
      intro x hx
      rw [card_erase_of_mem ((mem_incidence S x i).mpr hx)]
      exact Nat.sub_le_sub_right (hμ x) 1
    _ = (S i).card * (μ - 1) := by simp
    _ ≤ K * (μ - 1) := Nat.mul_le_mul_right _ (hK i)

/-- Elementary finite greedy coloring. Each new color avoids the actual
neighbor-color image, not an assumed local palette. -/
theorem coloring_of_degree_le (J : SimpleGraph ι) (d : ℕ) (hd : ∀ i, J.degree i ≤ d) :
    Nonempty (J.Coloring (Fin (d+1))) := by
  have hfin : ∀ A : Finset ι, ∃ f : ι → Fin (d+1),
      ∀ i ∈ A, ∀ j ∈ A, J.Adj i j → f i ≠ f j := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨f, hf⟩ := ih
      have hc : ((J.neighborFinset i).image f).card < (univ : Finset (Fin (d+1))).card := by
        have hb := (card_image_le (s := J.neighborFinset i) (f := f)).trans (by
          simpa using hd i)
        simpa using (lt_of_le_of_lt hb (Nat.lt_succ_self d))
      obtain ⟨c, _, hnew⟩ := exists_mem_notMem_of_card_lt_card hc
      have hcne : ∀ j, J.Adj i j → c ≠ f j := by
        intro j hij heq
        exact hnew (mem_image.mpr ⟨j, (J.mem_neighborFinset i j).mpr hij, heq.symm⟩)
      refine ⟨Function.update f i c, ?_⟩
      intro x hx y hy hxy
      by_cases hxi : x = i
      · subst x
        have hyi : y ≠ i := hxy.ne.symm
        simpa [Function.update, hyi] using hcne y hxy
      · by_cases hyi : y = i
        · subst y
          simpa [Function.update, hxi] using (hcne x hxy.symm).symm
        · have hxA := (mem_insert.mp hx).resolve_left hxi
          have hyA := (mem_insert.mp hy).resolve_left hyi
          simpa [Function.update, hxi, hyi] using hf x hxA y hyA hxy
  obtain ⟨f, hf⟩ := hfin univ
  exact ⟨SimpleGraph.Coloring.mk f (fun {i j} hij => hf i (mem_univ _) j (mem_univ _) hij)⟩

omit [Fintype α] in
/-- A bounded-color disjointization into genuine independent support classes.
This does NOT assert that the union of two different classes is disjoint. -/
theorem support_coloring (S : ι → Finset α) (K μ : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (hμ : ∀ x, (incidence S x).card ≤ μ) :
    ∃ color : ι → Fin (K * (μ-1) + 1),
      ∀ i j, color i = color j → i ≠ j → Disjoint (S i) (S j) := by
  obtain ⟨c⟩ := coloring_of_degree_le (conflictGraph S) (K * (μ-1))
    (conflict_degree_le S K μ hK hμ)
  refine ⟨c, ?_⟩
  intro i j heq hij
  by_contra hd
  exact c.valid ⟨hij, hd⟩ heq

/-- Retain only marks with no marked conflicting support. This actual finite
constructor is globally disjoint even across any later bipartite cut. -/
def isolatedMarks (S : ι → Finset α) (marks : Finset ι) : Finset ι :=
  marks.filter (fun i => ∀ j ∈ marks, i ≠ j → Disjoint (S i) (S j))

omit [Fintype α] in
lemma isolatedMarks_disjoint (S : ι → Finset α) (marks : Finset ι) :
    ((isolatedMarks S marks : Finset ι) : Set ι).Pairwise
      (fun i j => Disjoint (S i) (S j)) := by
  intro i hi j hj hij
  exact (mem_filter.mp hi).2 j (mem_filter.mp hj).1 hij

/-- Indexed singleton padding. Duplicate singleton supports are harmless:
they are counted honestly in the new incidence cap `μ+1`. -/
def padSupports (S : ι → Finset α) : ι ⊕ α → Finset α
  | .inl i => S i
  | .inr x => {x}

omit [Fintype α] [Fintype ι] in
lemma padSupports_nonempty (S : ι → Finset α) (hne : ∀ i, (S i).Nonempty) :
    ∀ i, (padSupports S i).Nonempty := by
  intro i
  cases i with
  | inl i => exact hne i
  | inr x => exact singleton_nonempty x

omit [Fintype α] [Fintype ι] in
lemma padSupports_size (S : ι → Finset α) (K : ℕ) (hK : ∀ i, (S i).card ≤ K) :
    ∀ i, (padSupports S i).card ≤ max K 1 := by
  intro i
  cases i with
  | inl i => exact (hK i).trans (le_max_left _ _)
  | inr x => simp [padSupports]

lemma padSupports_incidence (S : ι → Finset α) (μ : ℕ)
    (hμ : ∀ x, (incidence S x).card ≤ μ) (x : α) :
    (incidence (padSupports S) x).card ≤ μ + 1 := by
  have heq : incidence (padSupports S) x =
      (incidence S x).map Function.Embedding.inl ∪ {Sum.inr x} := by
    ext i
    cases i <;> simp [incidence, padSupports, eq_comm]
  rw [heq]
  calc
    _ ≤ ((incidence S x).map Function.Embedding.inl).card + ({Sum.inr x} : Finset (ι ⊕ α)).card :=
      card_union_le _ _
    _ = (incidence S x).card + 1 := by simp
    _ ≤ μ + 1 := Nat.add_le_add_right (hμ x) _

/-- Padding includes every original singleton, preserves nonemptiness, and has
order between original `n` and `(μ+1)n`. Equivalently the padded incidence cap
`μ' = μ+1` gives exactly the requested `μ' n` upper bound. -/
theorem singleton_padding_order (S : ι → Finset α) (μ : ℕ)
    (hne : ∀ i, (S i).Nonempty) (hμ : ∀ x, (incidence S x).card ≤ μ) :
    (∀ x, padSupports S (.inr x) = {x}) ∧
    Fintype.card α ≤ Fintype.card (ι ⊕ α) ∧
    Fintype.card (ι ⊕ α) ≤ (μ + 1) * Fintype.card α := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · simp
  · exact support_order_le (padSupports S) (μ+1) (padSupports_nonempty S hne)
      (padSupports_incidence S μ hμ)

end
end Cleanup
