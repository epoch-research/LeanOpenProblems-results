import Mathlib

namespace Erdos74Proof

open Filter SimpleGraph
universe u v

/-- Closed neighborhoods iterated `r` times, avoiding extended-metric conventions. -/
def iterNeighborhood {V : Type u} (G : SimpleGraph V) (S : Set V) : ℕ → Set V
  | 0 => S
  | r + 1 => iterNeighborhood G S r ∪
      {v | ∃ u ∈ iterNeighborhood G S r, G.Adj u v}

theorem roots_subset_iterNeighborhood {V : Type u} (G : SimpleGraph V)
    (S : Set V) (r : ℕ) : S ⊆ iterNeighborhood G S r := by
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih => exact ih.trans Set.subset_union_left

/-- Deletion of edges internal to `S` preserves every finite-radius neighborhood
of `S`, even when `V` or `S` is infinite. -/
theorem iterNeighborhood_delete_internal {V : Type u} (G : SimpleGraph V)
    (S : Set V) (D : Set (Sym2 V))
    (hD : ∀ ⦃u v : V⦄, G.Adj u v → s(u, v) ∈ D → u ∈ S ∧ v ∈ S)
    (r : ℕ) : iterNeighborhood (G.deleteEdges D) S r = iterNeighborhood G S r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext v
    simp only [iterNeighborhood, Set.mem_union, Set.mem_ofPred_eq, ih]
    constructor
    · rintro (hv | ⟨u, hu, huv⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨u, hu, (SimpleGraph.deleteEdges_adj.mp huv).1⟩
    · rintro (hv | ⟨u, hu, huv⟩)
      · exact Or.inl hv
      · by_cases he : s(u, v) ∈ D
        · exact Or.inl (roots_subset_iterNeighborhood G S r (hD huv he).2)
        · exact Or.inr ⟨u, hu, SimpleGraph.deleteEdges_adj.mpr ⟨huv, he⟩⟩

/-- Encode layer parity and a bipartition bit by four colors. -/
theorem colorable_four_of_layer_data {V : Type u} (G : SimpleGraph V)
    (layer : V → ℕ) (bit : V → Fin 2)
    (near : ∀ ⦃u v⦄, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1)
    (same : ∀ ⦃u v⦄, G.Adj u v → layer u = layer v → bit u ≠ bit v) :
    G.Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨2 * (layer v % 2) + (bit v).val, by
      have := (bit v).isLt
      have := Nat.mod_lt (layer v) (by decide : 0 < 2)
      omega⟩) ?_⟩
  intro u v huv heq
  have hval : 2 * (layer u % 2) + (bit u).val =
      2 * (layer v % 2) + (bit v).val := congrArg Fin.val heq
  have hu := (bit u).isLt
  have hv := (bit v).isLt
  have hnear := near huv
  have hluv : layer u = layer v := by omega
  exact same huv hluv (Fin.ext (by omega))

/-- Layer bipartitions need not be compatible with one another. -/
theorem colorable_four_of_bipartite_layers {V : Type u} (G : SimpleGraph V)
    (layer : V → ℕ)
    (near : ∀ ⦃u v⦄, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1)
    (hb : ∀ i, (G.induce {v | layer v = i}).Colorable 2) : G.Colorable 4 := by
  classical
  let c (i : ℕ) : (G.induce {v | layer v = i}).Coloring (Fin 2) := (hb i).some
  let cb (i : ℕ) (v : V) : Fin 2 := if hv : layer v = i then c i ⟨v, hv⟩ else 0
  let bit (v : V) : Fin 2 := cb (layer v) v
  apply colorable_four_of_layer_data G layer bit near
  intro u v huv heq
  have hc := (c (layer v)).valid
    (show (G.induce {w | layer w = layer v}).Adj ⟨u, heq⟩ ⟨v, rfl⟩ from huv)
  change cb (layer u) u ≠ cb (layer v) v
  rw [heq]
  simpa only [cb, dif_pos heq, dif_pos rfl] using hc

/-- A proper prefix is overtaken at a first stage, even if the sizes are flat.
Monotonicity is not needed for this existence statement. -/
theorem exists_crossing (e : ℕ → ℕ) (e0 : e 0 = 0) (k : ℕ)
    (h : ∃ n, k < e n) : ∃ j, e j ≤ k ∧ k < e (j + 1) := by
  have hs := Nat.find_spec h
  cases hn : Nat.find h with
  | zero => simp [hn, e0] at hs
  | succ j =>
    refine ⟨j, ?_, by simpa [hn] using hs⟩
    have hm := Nat.find_min h (show j < Nat.find h by omega)
    omega

/-- Cumulative covers, with repeated appearances automatically discarded. -/
def accumulated {α : Type u} [DecidableEq α] (C : ℕ → Finset α) (j : ℕ) : Finset α :=
  (Finset.range (j + 1)).biUnion C

theorem accumulated_card_bound {α : Type u} [DecidableEq α] (C : ℕ → Finset α)
    (hC : ∀ j, (C j).card ≤ j) (j : ℕ) :
    (accumulated C (j + 1)).card ≤ (j + 2)^2 := by
  calc
    (accumulated C (j + 1)).card ≤
        ∑ s ∈ Finset.range (j + 2), (C s).card := Finset.card_biUnion_le
    _ ≤ (j + 2) * (j + 1) := by
      simpa [Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul (Finset.range (j + 2)) (fun s => (C s).card) (j + 1)
          (fun s hs => (hC s).trans (by have := Finset.mem_range.mp hs; omega))
    _ ≤ (j + 2)^2 := by nlinarith

theorem accumulated_crossing {α : Type u} [DecidableEq α] (C : ℕ → Finset α)
    (hC : ∀ j, (C j).card ≤ j) (k : ℕ)
    (h : ∃ n, k < (accumulated C n).card) :
    ∃ j, (accumulated C j).card ≤ k ∧ k < (accumulated C (j + 1)).card ∧
      k < (j + 2)^2 := by
  have hzero : (C 0).card = 0 := Nat.eq_zero_of_le_zero (hC 0)
  have he0 : (accumulated C 0).card = 0 := by simpa [accumulated] using hzero
  obtain ⟨j, hj, hj'⟩ := exists_crossing (fun n => (accumulated C n).card) he0 k h
  exact ⟨j, hj, hj', hj'.trans_le (accumulated_card_bound C hC j)⟩

/-- Integer-only scales for linear cover budgets. -/
def auditScale (j : ℕ) : ℕ := 4 * ((j + 2)^2 + 1)^2

theorem quadratic_below_auditScale (j k : ℕ) (h : k < (j + 2)^2) :
    4 * (k + 1)^2 ≤ auditScale j := by
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : k + 1 ≤ (j + 2)^2 + 1) 2)

/-- Thresholds may majorize *any* prescribed sequence of finite certificates. -/
def thresholds (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | j + 1 => thresholds M j + M (j + 1) + 1

theorem thresholds_strictMono (M : ℕ → ℕ) : StrictMono (thresholds M) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [thresholds]
  omega

theorem le_thresholds (M : ℕ → ℕ) (j : ℕ) : j ≤ thresholds M j := by
  induction j with
  | zero => omega
  | succ j ih => simp only [thresholds]; omega

theorem certificate_le_thresholds (M : ℕ → ℕ) (j : ℕ) : M j ≤ thresholds M j := by
  cases j <;> simp only [thresholds] <;> omega

noncomputable def stepProfile (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (show ∃ j, n ≤ thresholds M j from ⟨n, le_thresholds M n⟩)

theorem stepProfile_spec (M : ℕ → ℕ) (n : ℕ) : n ≤ thresholds M (stepProfile M n) := by
  exact Nat.find_spec (show ∃ j, n ≤ thresholds M j from ⟨n, le_thresholds M n⟩)

theorem stepProfile_le (M : ℕ → ℕ) (n j : ℕ) (h : n ≤ thresholds M j) :
    stepProfile M n ≤ j := Nat.find_min' _ h

theorem stepProfile_mono (M : ℕ → ℕ) : Monotone (stepProfile M) := by
  intro a b hab
  exact stepProfile_le M a _ (hab.trans (stepProfile_spec M b))

theorem stepProfile_tendsto (M : ℕ → ℕ) : Tendsto (stepProfile M) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr ?_
  intro b
  refine ⟨thresholds M b + 1, ?_⟩
  intro n hn
  by_contra hc
  have hh : stepProfile M n ≤ b := by omega
  have hnt := (stepProfile_spec M n).trans ((thresholds_strictMono M).monotone hh)
  omega

theorem stepProfile_certificate_bound (M : ℕ → ℕ) (n j : ℕ) (h : n ≤ M j) :
    stepProfile M n ≤ j :=
  stepProfile_le M n j (h.trans (certificate_le_thresholds M j))

/-- A fully formal natural-number witness with every required certificate bound.
This theorem alone is NOT a proof of the graph-theoretic resolution. -/
theorem exists_integer_profile : ∃ h : ℕ → ℕ,
    Monotone h ∧ Tendsto h atTop atTop ∧
      ∀ j n, n ≤ 2 * (auditScale j)^(j + 1) → h n ≤ j := by
  let M (j : ℕ) := 2 * (auditScale j)^(j + 1)
  exact ⟨stepProfile M, stepProfile_mono M, stepProfile_tendsto M,
    fun j n hn => stepProfile_certificate_bound M n j hn⟩

/-- Use mathlib's finite-homomorphism compactness only at the last step. -/
theorem colorable_of_all_finite_subgraphs {V : Type u} (G : SimpleGraph V) (q : ℕ)
    (h : ∀ A : G.Subgraph, A.verts.Finite → A.coe.Colorable q) : G.Colorable q := by
  classical
  exact SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    (fun A hA => (h A hA).some)

theorem finite_obstruction_of_chromatic_top {V : Type u} (G : SimpleGraph V)
    (hG : G.chromaticNumber = ⊤) :
    ∃ A : G.Subgraph, A.verts.Finite ∧ ¬ A.coe.Colorable 4 := by
  by_contra! h
  have hh := (colorable_of_all_finite_subgraphs G 4 h).chromaticNumber_le
  rw [hG] at hh
  norm_cast at hh


/-- Every short closed walk has even length. -/
def ShortOddFree {V : Type u} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.length ≤ L → Even p.length

/-- A finite-vertex hereditary edge-bipartization bound. Extra deleted edges are harmless. -/
def HasBound {V : Type u} (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ U : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f U.card ∧
    ((G.deleteEdges (D : Set (Sym2 V))).induce (U : Set V)).Colorable 2

/-- Generous polynomial bound for the finite-root ball lemma. -/
def ballBound (r s : ℕ) : ℕ := 4 * (r + 1) * (s + 1)

/-- Scale appropriate for the cumulative small covers and expanding layers. -/
def coverScale (j : ℕ) : ℕ := ballBound (j + 1) (2 * (j + 2)^2)

/-- Bound on the finite branching-tree certificate with deletion budget `k`. -/
def certBound (L k : ℕ) : ℕ := (L + 1)^(k + 1)

end Erdos74Proof
