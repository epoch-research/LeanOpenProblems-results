import Submission.Proof.PacketRepair
import Submission.Proof.ContextMoments

/-! The bridge from pure weighted sets to actual whole contexts and root pools.
No source-freeness or freely supplied incidence matrix is a premise. -/
open Finset
open scoped BigOperators

namespace TripleCore
namespace Actual
open ActualContext GraphRepair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Exactly the actual whole-occurrence root counts, cast into the weighted API. -/
noncomputable def weights (C : Finset V) : ℝ := t J H C

/-- Common neighbors of all vertices of a core, on the original vertex type. -/
def commonRoots (T : Finset V) : Finset V := univ.filter (fun y => T ⊆ J.neighborFinset y)

@[simp] theorem mem_commonRoots {T : Finset V} {y : V} :
    y ∈ commonRoots J T ↔ T ⊆ J.neighborFinset y := by simp [commonRoots]

theorem load_eq_degree (h : LocallyClustered J H) (x : V) :
    load (contexts J H) (weights J H) x = (J.degree x : ℝ) := by
  rw [degree_eq_sum_indicator J H h x]
  simp [load, coreMass, mass, containing, weights, sum_filter]

/-- Any actual subset-core is an H-clique, whether or not it is itself a context. -/
theorem core_isClique (h : LocallyClustered J H) {T : Finset V}
    (hT : ∃ C ∈ contexts J H, T ⊆ C) : H.IsClique (T : Set V) := by
  obtain ⟨C, hC, ht⟩ := hT
  obtain ⟨x, hx⟩ := (mem_contexts _ _ _).mp hC
  exact (part_isClique h hx).subset (fun _ hy => ht hy)

/-- A root adjacent to a nonempty H-clique puts the whole core in one actual cell. -/
theorem commonRoot_context {T : Finset V} (hne : T.Nonempty) (hc : H.IsClique (T : Set V))
    {y : V} (hy : y ∈ commonRoots J T) : ∃ C ∈ parts J H y, T ⊆ C := by
  obtain ⟨x, hx⟩ := hne
  have hxy : J.Adj y x := (SimpleGraph.mem_neighborFinset _ _ _).mp ((mem_commonRoots J).mp hy hx)
  refine ⟨cell J H y x, (mem_parts _ _ _ _).mpr ⟨x, hxy, rfl⟩, ?_⟩
  intro z hz
  apply (mem_cell _ _ _ _ _).mpr
  refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp ((mem_commonRoots J).mp hy hz), ?_⟩
  by_cases h : x = z
  · exact Or.inl h
  · exact Or.inr (hc hx hz h)

/-- Exact actual root-pool realization of common neighbors of an H-clique. -/
theorem commonRoots_eq_union {T : Finset V} (hne : T.Nonempty) (hc : H.IsClique (T : Set V)) :
    commonRoots J T = (containing (contexts J H) T).biUnion (rootPool J H) := by
  ext y
  constructor
  · intro hy
    obtain ⟨C, hC, ht⟩ := commonRoot_context J H hne hc hy
    exact mem_biUnion.mpr ⟨C, mem_containing.mpr ⟨(mem_contexts _ _ _).mpr ⟨y, hC⟩, ht⟩,
      (mem_rootPool _ _ _ _).mpr hC⟩
  · intro hy
    obtain ⟨C, hC, hyC⟩ := mem_biUnion.mp hy
    exact (mem_commonRoots J).mpr ((mem_containing.mp hC).2.trans
      (parts_subset_neighbors ((mem_rootPool _ _ _ _).mp hyC)))

/-- R97 (5.1) is proved from genuine root pools, not from scalar capacities. -/
theorem coreMass_eq_commonRoots (h : LocallyClustered J H) {T : Finset V}
    (hne : T.Nonempty) (hc : H.IsClique (T : Set V)) :
    coreMass (contexts J H) (weights J H) T = ((commonRoots J T).card : ℝ) := by
  obtain ⟨x, hx⟩ := hne
  have hdis : (containing (contexts J H) T : Set (Finset V)).PairwiseDisjoint (rootPool J H) := by
    intro C hC D hD hne
    apply rootPools_pairwise_disjoint J H h x
    · exact (mem_through _ _ _ _).mpr ⟨(mem_containing.mp hC).1, (mem_containing.mp hC).2 hx⟩
    · exact (mem_through _ _ _ _).mpr ⟨(mem_containing.mp hD).1, (mem_containing.mp hD).2 hx⟩
    · exact hne
  rw [commonRoots_eq_union J H ⟨x,hx⟩ hc, card_biUnion hdis]
  simp [coreMass, mass, weights, t]

/-- The pure unsigned energy is exactly the actual ordered N₃+P₃. -/
theorem unsignedEnergy_eq : unsignedEnergy (contexts J H) (weights J H) =
    (N3 J H : ℝ) + (P3 J H : ℝ) := by
  simp only [unsignedEnergy, N3, P3, Nat.cast_sum, Nat.cast_mul,
    weights, ← sum_add_distrib]
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro D _
  by_cases hn : (C ∩ D).Nonempty
  · have hp : 0 < overlap C D := card_pos.mpr hn
    rw [if_pos hn, if_pos hp, gap_eq_truncated]
    simp only [Nat.cast_mul, overlap]
    ring
  · have he : overlap C D = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    rw [if_neg hn, he]
    simp

noncomputable def degreeVariance (J : SimpleGraph V) [DecidableRel J.Adj] (μ : ℝ) : ℝ :=
  ∑ x : V, ((J.degree x : ℝ) - μ)^2

theorem variance_eq (h : LocallyClustered J H) (μ : ℝ) :
    variance (contexts J H) (weights J H) μ = degreeVariance J μ := by
  simp only [variance, degreeVariance, load_eq_degree J H h]

/-- Bad incidences at a specified actual support vertex. -/
def badRow (P : Finset (Finset V)) (x : V) : ℕ :=
  ((J.neighborFinset x).filter (fun y => ¬ GoodIncidence J P x y)).card

theorem sum_badRow (P : Finset (Finset V)) :
    relCount (BadIncidence J P) univ univ = ∑ x : V, badRow J P x := by
  rw [relCount_eq_sum]
  apply sum_congr rfl
  intro x _
  simp only [badRow, SimpleGraph.neighborFinset_eq_filter, filter_filter,
    card_eq_sum_ones, sum_filter, BadIncidence]
  apply sum_congr rfl
  intro y _
  by_cases hxy : J.Adj x y <;> by_cases hg : GoodIncidence J P x y <;> simp [hxy, hg]

theorem badRow_uncovered {P : Finset (Finset V)} {x : V} (hx : x ∈ uncovered P) :
    badRow J P x = J.degree x := by
  rw [badRow, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  apply filter_true_of_mem
  intro y _
  rintro ⟨T, hT, hxT, _⟩
  exact (mem_sdiff.mp hx).2 (mem_covered.mpr ⟨T, hT, hxT⟩)

theorem badRow_add_commonRoots {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {T : Finset V}
    (hT : T ∈ P) {x : V} (hx : x ∈ T) :
    badRow J P x + (commonRoots J T).card = J.degree x := by
  have he : (J.neighborFinset x).filter (GoodIncidence J P x) = commonRoots J T := by
    ext y
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, goodIncidence_iff hdis hT hx,
      mem_commonRoots]
    exact ⟨fun h => h.2, fun h => ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp (h hx)).symm, h⟩⟩
  have hh := card_filter_add_card_filter_not (s := J.neighborFinset x) (p := GoodIncidence J P x)
  rw [he, SimpleGraph.card_neighborFinset_eq_degree] at hh
  change badRow J P x + _ = _
  change _ + badRow J P x = _ at hh
  omega

/-- The weighted T_bad is the exact number of bad actual directed incidences. -/
theorem badIncidences_eq_badLoad (h : LocallyClustered J H) {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hactual : ∀ T ∈ P, ∃ C ∈ contexts J H, T ⊆ C) :
    (relCount (BadIncidence J P) univ univ : ℝ) = badLoad (contexts J H) (weights J H) P := by
  have hsplit := sum_sdiff (subset_univ (covered P)) (f := fun x => (badRow J P x : ℝ))
  rw [sum_badRow, Nat.cast_sum, ← hsplit]
  change (∑ x ∈ uncovered P, (badRow J P x : ℝ)) + (∑ x ∈ covered P, (badRow J P x : ℝ)) = _
  rw [badLoad, show (∑ x ∈ covered P, (badRow J P x : ℝ)) =
      ∑ T ∈ P, ∑ x ∈ T, (badRow J P x : ℝ) from sum_biUnion hdis]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [badRow_uncovered J hx, load_eq_degree J H h]
  · apply sum_congr rfl
    intro T hT
    apply sum_congr rfl
    intro x hx
    have hc := core_isClique J H h (hactual T hT)
    rw [load_eq_degree J H h, coreMass_eq_commonRoots J H h ⟨x,hx⟩ hc]
    have hh : (badRow J P x : ℝ) + (commonRoots J T).card = J.degree x := by
      exact_mod_cast badRow_add_commonRoots J hdis hT hx
    linarith

/-- Real edge-deletion cost charged to the exact unmatched incidence load. -/
theorem deletion_bound_real (h : LocallyClustered J H) {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hthree : ∀ T ∈ P, T.card = 3)
    (hactual : ∀ T ∈ P, ∃ C ∈ contexts J H, T ⊆ C) :
    (J.edgeFinset.card : ℝ) - (repair J P hdis).edgeFinset.card ≤
      8 * badLoad (contexts J H) (weights J H) P := by
  rw [← badIncidences_eq_badLoad J H h hdis hactual]
  have he : (repair J P hdis).edgeFinset.card ≤ J.edgeFinset.card :=
    card_le_card (SimpleGraph.edgeFinset_mono (repair_le P hdis))
  exact_mod_cast deletion_bound hdis hthree (J := J)

end Actual
end TripleCore
