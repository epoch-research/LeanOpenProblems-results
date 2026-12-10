import Submission.Proof.ContextBasic

/-! Exact incidence sums on the original vertices, including isolates. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Contexts containing a fixed support vertex. -/
def through (x : V) : Finset (Finset V) := (contexts J H).filter (fun C => x ∈ C)

@[simp] theorem mem_through (x : V) (C : Finset V) :
    C ∈ through J H x ↔ C ∈ contexts J H ∧ x ∈ C := by simp [through]

theorem parts_subset_contexts (x : V) : parts J H x ⊆ contexts J H :=
  fun _C hC => (mem_contexts _ _ _).mpr ⟨x, hC⟩

theorem rootPools_pairwise_disjoint (h : LocallyClustered J H) (x : V) :
    (through J H x : Set (Finset V)).PairwiseDisjoint (rootPool J H) := by
  intro C hC D hD hne
  apply Finset.disjoint_left.mpr
  intro y hyC hyD
  have hCx := (mem_through _ _ _ _).mp hC
  have hDx := (mem_through _ _ _ _).mp hD
  exact hne ((part_eq_cell h ((mem_rootPool _ _ _ _).mp hyC) hCx.2).trans
    (part_eq_cell h ((mem_rootPool _ _ _ _).mp hyD) hDx.2).symm)

theorem rootPools_cover (h : LocallyClustered J H) (x : V) :
    (through J H x).biUnion (rootPool J H) = J.neighborFinset x := by
  ext y
  simp only [mem_biUnion, mem_through, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨C, ⟨hC, hx⟩, hy⟩
    exact (rootPool_partition h x y).mpr ⟨C, ⟨hC, hx, hy⟩, fun D hD =>
      (part_eq_cell h ((mem_rootPool _ _ _ _).mp hD.2.2) hD.2.1).trans
        (part_eq_cell h ((mem_rootPool _ _ _ _).mp hy) hx).symm⟩
  · intro hxy
    obtain ⟨C, hC, _⟩ := (rootPool_partition h x y).mp hxy
    exact ⟨C, ⟨hC.1, hC.2.1⟩, hC.2.2⟩

theorem degree_eq_sum_t (h : LocallyClustered J H) (x : V) :
    J.degree x = ∑ C ∈ through J H x, t J H C := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← rootPools_cover J H h x,
    Finset.card_biUnion (rootPools_pairwise_disjoint J H h x)]
  rfl

theorem degree_eq_sum_indicator (h : LocallyClustered J H) (x : V) :
    J.degree x = ∑ C ∈ contexts J H, if x ∈ C then t J H C else 0 := by
  rw [degree_eq_sum_t J H h x, through, Finset.sum_filter]

theorem degree_eq_sum_parts (h : LocallyClustered J H) (x : V) :
    J.degree x = ∑ C ∈ parts J H x, C.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← parts_cover (J := J) (H := H) x,
    Finset.card_biUnion (parts_pairwise_disjoint h x)]
  rfl

/-- Exact adjacency factorization; the coefficient is 0 or 1, not a capacity. -/
theorem adjacency_factorization (h : LocallyClustered J H) (x y : V) :
    (∑ C ∈ contexts J H, if x ∈ C ∧ y ∈ rootPool J H C then (1 : ℕ) else 0) =
      if J.Adj x y then 1 else 0 := by
  by_cases hxy : J.Adj x y
  · obtain ⟨C, hC, hu⟩ := (rootPool_partition h x y).mp hxy
    rw [if_pos hxy, Finset.sum_eq_single C]
    · simp [hC.2]
    · intro D hD hDC
      rw [if_neg]
      exact fun hD' => hDC (hu D ⟨hD, hD'⟩)
    · exact fun hc => (hc hC.1).elim
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro C hC
    rw [if_neg]
    rintro ⟨hx, hy⟩
    apply hxy
    exact ((SimpleGraph.mem_neighborFinset _ _ _).mp
      (parts_subset_neighbors ((mem_rootPool _ _ _ _).mp hy) hx)).symm

/-- Fubini for actual whole-context/root incidences. -/
theorem sum_context_roots {A : Type*} [AddCommMonoid A] (f : Finset V → V → A) :
    (∑ C ∈ contexts J H, ∑ x ∈ rootPool J H C, f C x) =
      ∑ x, ∑ C ∈ parts J H x, f C x := by
  simp only [rootPool, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  congr 1
  ext C
  simp only [Finset.mem_filter]
  exact and_iff_right_of_imp (fun hc => parts_subset_contexts J H x hc)

/-- Fubini for support incidences. -/
theorem sum_vertex_contexts {A : Type*} [AddCommMonoid A] (f : V → Finset V → A) :
    (∑ x, ∑ C ∈ through J H x, f x C) =
      ∑ C ∈ contexts J H, ∑ x ∈ C, f x C := by
  simp only [through, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq V] in
/-- Reversal of ordinary graph edges, without any role-independence assumption. -/
theorem sum_neighbors_swap {A : Type*} [AddCommMonoid A] (f : V → V → A) :
    (∑ x, ∑ y ∈ J.neighborFinset x, f x y) =
      ∑ x, ∑ y ∈ J.neighborFinset x, f y x := by
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [J.adj_comm]

/-- Actual order at the first endpoint of the oriented edge x→y. -/
def endpointOrder (x y : V) : ℕ := (cell J H x y).card

/-- Support-side order-r incidence load at x. -/
def supportCount (r : ℕ) (x : V) : ℕ :=
  ∑ C ∈ through J H x, if C.card = r then t J H C else 0

/-- Root-side order-r incidence load at x. -/
def rootCount (r : ℕ) (x : V) : ℕ :=
  ∑ C ∈ parts J H x, if C.card = r then C.card else 0

theorem supportCount_eq_neighbors (h : LocallyClustered J H) (r : ℕ) (x : V) :
    supportCount J H r x =
      ∑ y ∈ J.neighborFinset x, if endpointOrder J H y x = r then 1 else 0 := by
  rw [← rootPools_cover J H h x, Finset.sum_biUnion (rootPools_pairwise_disjoint J H h x)]
  apply Finset.sum_congr rfl
  intro C hC
  have hx := ((mem_through _ _ _ _).mp hC).2
  have hterm : ∀ y ∈ rootPool J H C, endpointOrder J H y x = C.card := by
    intro y hy
    exact congrArg Finset.card (part_eq_cell h ((mem_rootPool _ _ _ _).mp hy) hx).symm
  symm
  calc
    _ = ∑ y ∈ rootPool J H C, if C.card = r then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hterm y hy]
    _ = _ := by by_cases hr : C.card = r <;> simp [hr, t]

theorem rootCount_eq_neighbors (h : LocallyClustered J H) (r : ℕ) (x : V) :
    rootCount J H r x =
      ∑ y ∈ J.neighborFinset x, if endpointOrder J H x y = r then 1 else 0 := by
  rw [← parts_cover (J := J) (H := H) x, Finset.sum_biUnion (parts_pairwise_disjoint h x)]
  apply Finset.sum_congr rfl
  intro C hC
  have hterm : ∀ y ∈ C, endpointOrder J H x y = C.card := by
    intro y hy
    exact congrArg Finset.card (part_eq_cell h hC hy).symm
  symm
  calc
    _ = ∑ y ∈ C, if C.card = r then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hterm y hy]
    _ = _ := by by_cases hr : C.card = r <;> simp [hr]

theorem supportCount_le_degree (h : LocallyClustered J H) (r : ℕ) (x : V) :
    supportCount J H r x ≤ J.degree x := by
  rw [degree_eq_sum_t J H h x]
  exact Finset.sum_le_sum fun C _ => by split_ifs <;> omega

theorem rootCount_le_degree (h : LocallyClustered J H) (r : ℕ) (x : V) :
    rootCount J H r x ≤ J.degree x := by
  rw [degree_eq_sum_parts J H h x]
  exact Finset.sum_le_sum fun C _ => by split_ifs <;> omega

/-- Conservation separately at every context order. -/
theorem incidence_conservation (h : LocallyClustered J H) (r : ℕ) :
    (∑ x, supportCount J H r x) = ∑ x, rootCount J H r x := by
  simp_rw [supportCount_eq_neighbors J H h, rootCount_eq_neighbors J H h]
  exact (sum_neighbors_swap J (fun x y => if endpointOrder J H x y = r then 1 else 0)).symm

theorem rootCount_total (r : ℕ) :
    (∑ x, rootCount J H r x) =
      ∑ C ∈ contexts J H, if C.card = r then C.card * t J H C else 0 := by
  simp only [rootCount]
  rw [← sum_context_roots]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hr : C.card = r <;> simp [hr, t, mul_comm]

/-- Isolates have zero normalized support probabilities, using real division by zero. -/
noncomputable def a (r : ℕ) (x : V) : ℝ := supportCount J H r x / (J.degree x : ℝ)

/-- Isolates have zero normalized root probabilities. -/
noncomputable def b (r : ℕ) (x : V) : ℝ := rootCount J H r x / (J.degree x : ℝ)

theorem degree_mul_a (h : LocallyClustered J H) (r : ℕ) (x : V) :
    (J.degree x : ℝ) * a J H r x = supportCount J H r x := by
  by_cases hd : J.degree x = 0
  · have hc := supportCount_le_degree J H h r x
    have hz : supportCount J H r x = 0 := by omega
    simp [a, hd, hz]
  · exact mul_div_cancel₀ _ (by exact_mod_cast hd)

theorem degree_mul_b (h : LocallyClustered J H) (r : ℕ) (x : V) :
    (J.degree x : ℝ) * b J H r x = rootCount J H r x := by
  by_cases hd : J.degree x = 0
  · have hc := rootCount_le_degree J H h r x
    have hz : rootCount J H r x = 0 := by omega
    simp [b, hd, hz]
  · exact mul_div_cancel₀ _ (by exact_mod_cast hd)

theorem normalized_incidence_conservation (h : LocallyClustered J H) (r : ℕ) :
    (∑ x, (J.degree x : ℝ) * a J H r x) = ∑ x, (J.degree x : ℝ) * b J H r x := by
  simp_rw [degree_mul_a J H h, degree_mul_b J H h]
  exact_mod_cast incidence_conservation J H h r

/-- Arbitrary antisymmetric endpoint-state potentials cancel on the actual edges.
Neither factorization into independent roles nor a gradient form is required. -/
theorem endpoint_potential_cancellation {Color : Type*} (color : V → Color)
    (θ : (Color × ℕ) → (Color × ℕ) → ℝ)
    (hθ : ∀ s t, θ s t = -θ t s) :
    (∑ x, ∑ y ∈ J.neighborFinset x,
      θ (color x, endpointOrder J H x y) (color y, endpointOrder J H y x)) = 0 := by
  have hs := sum_neighbors_swap J (fun x y =>
    θ (color x, endpointOrder J H x y) (color y, endpointOrder J H y x))
  conv_rhs at hs =>
    arg 2
    ext x
    arg 2
    ext y
    rw [hθ]
  simp only [Finset.sum_neg_distrib] at hs
  linarith

end ActualContext
