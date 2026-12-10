import Submission.Rooted.Representation
import Submission.Rooted.Base
import Submission.Rooted.Transfer

/-!
# Standard-graph and rational-density interfaces

The edge-label formulation of balance is identified here with the cardinality of
actual incident unordered edges in Mathlib's `SimpleGraph.edgeFinset`.  Boolean
bipartition data can be obtained from `IsBipartite`, and finite relabeling preserves
both the edge count and every extremal number.  Rational densities satisfy exactly
the Möbius transformation used in the Erdős 571 construction.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Rooted

open Finset SimpleGraph

namespace Incidence

variable {V E : Type*} (I : Incidence V E)

open Classical in
/-- The injective map from labels to actual unordered edges. -/
def edgeEmbedding : E ↪ Sym2 V where
  toFun e := s(I.left e, I.right e)
  inj' e f h := I.unique e f (Sym2.eq_iff.mp h)

open Classical in
@[simp] theorem edgeEmbedding_apply (e : E) : I.edgeEmbedding e = s(I.left e, I.right e) := rfl

end Incidence

namespace Graph

variable (F : Graph)

open Classical in
/-- Obtain an explicit Boolean side-colouring from Mathlib bipartiteness. -/
noncomputable def bicoloringOfBipartite (h : F.toSimpleGraph.IsBipartite) : F.Bicoloring where
  side := fun v => finTwoEquiv (Classical.choice h v)
  proper e he := (Classical.choice h).valid (F.ends.left_adj_right e) (finTwoEquiv.injective he)

open Classical in
noncomputable def rootFinset : Finset F.Vertex := univ.map ⟨Sum.inl, Sum.inl_injective⟩
open Classical in
noncomputable def nonrootFinset : Finset F.Vertex := univ.map ⟨Sum.inr, Sum.inr_injective⟩

open Classical in
@[simp] theorem card_rootFinset : F.rootFinset.card = F.r := by simp [rootFinset, r]
open Classical in
@[simp] theorem card_nonrootFinset : F.nonrootFinset.card = F.a := by simp [nonrootFinset, a]

open Classical in
@[simp] theorem root_mem_rootFinset (r : F.Root) : Sum.inl r ∈ F.rootFinset := by simp [rootFinset]
open Classical in
@[simp] theorem nonroot_notMem_rootFinset (n : F.Nonroot) : Sum.inr n ∉ F.rootFinset := by simp [rootFinset]
open Classical in
@[simp] theorem nonroot_mem_nonrootFinset (n : F.Nonroot) : Sum.inr n ∈ F.nonrootFinset := by simp [nonrootFinset]
open Classical in
@[simp] theorem root_notMem_nonrootFinset (r : F.Root) : Sum.inl r ∉ F.nonrootFinset := by simp [nonrootFinset]

open Classical in
theorem root_nonroot_disjoint : Disjoint F.rootFinset F.nonrootFinset := by
  apply Finset.disjoint_left.mpr
  rintro (r | n) h h' <;> simp_all

open Classical in
theorem root_nonroot_union : F.rootFinset ∪ F.nonrootFinset = univ := by
  ext (r | n) <;> simp

open Classical in
theorem rootFinset_independent : F.toSimpleGraph.IsIndepSet (F.rootFinset : Set F.Vertex) := by
  intro u hu v hv hne
  obtain ⟨r, _, rfl⟩ := mem_map.mp hu
  obtain ⟨s, _, rfl⟩ := mem_map.mp hv
  exact F.roots_independent r s

open Classical in
/-- Actual unordered edges incident with a selected nonroot set. -/
noncomputable def incidentFinset (S : Finset F.Nonroot) : Finset (Sym2 F.Vertex) :=
  (F.incidentEdges S).map F.ends.edgeEmbedding

open Classical in
theorem selected_iff_exists (S : Finset F.Nonroot) (v : F.Vertex) :
    F.Selected S v ↔ ∃ n ∈ S, Sum.inr n = v := by
  cases v <;> simp [Selected]

open Classical in
theorem incident_iff_exists_mem (S : Finset F.Nonroot) (e : F.Edge) :
    e ∈ F.incidentEdges S ↔ ∃ n ∈ S, Sum.inr n ∈ s(F.ends.left e, F.ends.right e) := by
  simp only [mem_incidentEdges, selected_iff_exists, Sym2.mem_iff]
  aesop

open Classical in
/-- The label-based incident set is exactly the usual filtered simple-graph edge set. -/
theorem incidentFinset_eq_filter (S : Finset F.Nonroot) :
    F.incidentFinset S = F.toSimpleGraph.edgeFinset.filter (fun uv => ∃ n ∈ S, Sum.inr n ∈ uv) := by
  ext uv
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_map.mp h
    apply mem_filter.mpr
    refine ⟨?_, (F.incident_iff_exists_mem S e).mp he⟩
    rw [mem_edgeFinset, F.ends.edgeEmbedding_apply, mem_edgeSet]
    exact F.ends.left_adj_right e
  · intro h
    obtain ⟨huv, hsel⟩ := mem_filter.mp h
    have hset := mem_edgeFinset.mp huv
    obtain ⟨e, he⟩ := F.ends.edgeEquiv.surjective ⟨uv, hset⟩
    have heval : s(F.ends.left e, F.ends.right e) = uv := congrArg Subtype.val he
    apply mem_map.mpr
    refine ⟨e, (F.incident_iff_exists_mem S e).mpr ?_, heval⟩
    simpa only [heval] using hsel

open Classical in
@[simp] theorem card_incidentFinset (S : Finset F.Nonroot) :
    (F.incidentFinset S).card = (F.incidentEdges S).card := by simp [incidentFinset]

open Classical in
/-- Balancedness expressed solely with actual `SimpleGraph` edge cardinalities. -/
theorem balanced_iff_edgeFinset : F.Balanced ↔
    ∀ S : Finset F.Nonroot,
      F.toSimpleGraph.edgeFinset.card * S.card ≤
        Fintype.card F.Nonroot *
          (F.toSimpleGraph.edgeFinset.filter (fun uv => ∃ n ∈ S, Sum.inr n ∈ uv)).card := by
  simp only [← incidentFinset_eq_filter, card_incidentFinset, F.card_edges]
  rfl

open Classical in
/-- The vertices of a selected nonroot set as a finset in the ordinary graph. -/
noncomputable def nonrootVertices (S : Finset F.Nonroot) : Finset F.Vertex :=
  S.map ⟨Sum.inr, Sum.inr_injective⟩

open Classical in
@[simp] theorem card_nonrootVertices (S : Finset F.Nonroot) :
    (F.nonrootVertices S).card = S.card := by simp [nonrootVertices]

open Classical in
theorem nonrootVertices_subset (S : Finset F.Nonroot) :
    F.nonrootVertices S ⊆ F.nonrootFinset := by
  intro v hv
  obtain ⟨n, _, rfl⟩ := mem_map.mp hv
  exact F.nonroot_mem_nonrootFinset n

open Classical in
theorem exists_nonrootVertices (T : Finset F.Vertex) (hT : T ⊆ F.nonrootFinset) :
    ∃ S : Finset F.Nonroot, F.nonrootVertices S = T := by
  refine ⟨univ.filter (fun n => Sum.inr n ∈ T), ?_⟩
  ext (r | n)
  · have hr : Sum.inl r ∉ T := fun h => F.root_notMem_nonrootFinset r (hT h)
    simp [nonrootVertices, hr]
  · simp [nonrootVertices]

open Classical in
/-- Ordinary unordered edges incident with an arbitrary vertex finset. -/
noncomputable def vertexIncidentFinset (T : Finset F.Vertex) : Finset (Sym2 F.Vertex) :=
  F.toSimpleGraph.edgeFinset.filter (fun uv => ∃ v ∈ T, v ∈ uv)

open Classical in
theorem vertexIncidentFinset_nonrootVertices (S : Finset F.Nonroot) :
    F.vertexIncidentFinset (F.nonrootVertices S) = F.incidentFinset S := by
  rw [vertexIncidentFinset, incidentFinset_eq_filter]
  ext uv
  simp [nonrootVertices]

open Classical in
/-- The usual vertex-subset version of incident-edge balance. -/
theorem balanced_iff_vertexFinset : F.Balanced ↔
    ∀ T : Finset F.Vertex, T ⊆ F.nonrootFinset →
      F.b * T.card ≤ F.a * (F.vertexIncidentFinset T).card := by
  constructor
  · intro h T hT
    obtain ⟨S, rfl⟩ := F.exists_nonrootVertices T hT
    simpa only [card_nonrootVertices, vertexIncidentFinset_nonrootVertices,
      card_incidentFinset] using h S
  · intro h S
    have hs := h (F.nonrootVertices S) (F.nonrootVertices_subset S)
    simpa only [card_nonrootVertices, vertexIncidentFinset_nonrootVertices,
      card_incidentFinset] using hs

open Classical in
/-- Nonroots are exactly the complement of the retained root finset. -/
theorem nonrootFinset_eq_compl : F.nonrootFinset = F.rootFinsetᶜ := by
  ext (r | n) <;> simp

open Classical in
@[simp] theorem card_finGraph_edges : F.finGraph.edgeFinset.card = F.b := by
  rw [← F.finIso.card_edgeFinset_eq, F.card_edges]

open Classical in
/-- Relabeling does not change any extremal number. -/
theorem extremalNumber_finGraph (n : ℕ) :
    extremalNumber n F.finGraph = extremalNumber n F.toSimpleGraph :=
  extremalNumber_congr_right F.finIso.symm

open Classical in
/-- Rational rooted density, used only with positive nonroot count in applications. -/
def density : ℚ := (F.b : ℚ) / F.a

open Classical in
theorem a_pos (h : Nonempty F.Nonroot) : 0 < F.a := Fintype.card_pos_iff.mpr h

open Classical in
theorem density_ge_one (h : F.Admissible) : 1 ≤ F.density := by
  have ha : (0 : ℚ) < F.a := by exact_mod_cast F.a_pos h.nonroots_nonempty
  rw [density, le_div_iff₀ ha, one_mul]
  exact_mod_cast F.nonroots_le_edges h.connected h.roots_nonempty

open Classical in
theorem density_pos (h : F.Admissible) : 0 < F.density := lt_of_lt_of_le (by norm_num) (F.density_ge_one h)

variable (c : F.Bicoloring) (m : ℕ)

open Classical in
theorem psi_density_counts : (F.psi c m).density =
    ((F.a : ℚ) + (m + 1) * F.b) / ((F.a : ℚ) + m * F.b) := by
  simp [density, psi_a, psi_b, Nat.cast_add, Nat.cast_mul]

open Classical in
/-- Exact rational-density transformation, with path length `m+1`. -/
theorem psi_density (ha : 0 < F.a) : (F.psi c m).density =
    (1 + (m + 1) * F.density) / (1 + m * F.density) := by
  rw [psi_density_counts, density]
  have ha' : (F.a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  field_simp

open Classical in
/-- At path length one, Ψ is the density-raising densification operation. -/
theorem densification_density (ha : 0 < F.a) : (F.psi c 0).density = F.density + 1 := by
  rw [F.psi_density c 0 ha]
  ring

open Classical in
/-- The new density is always strictly greater than one for an admissible core. -/
theorem psi_density_gt_one (h : F.Admissible) : 1 < (F.psi c m).density := by
  rw [F.psi_density c m (F.a_pos h.nonroots_nonempty)]
  have hr := F.density_pos h
  have hd : (0 : ℚ) < 1 + m * F.density := by positivity
  rw [lt_div_iff₀ hd]
  nlinarith

open Classical in
/-- The upper-transfer exponent identity from the audit, with `ℓ = m+1` and
`β = 1 - 1/ρ`. -/
theorem psi_exponent (h : F.Admissible) :
    2 - 1 / (F.psi c m).density = 1 + 1 / ((m + 2 : ℚ) - (1 - 1 / F.density)) := by
  rw [F.psi_density c m (F.a_pos h.nonroots_nonempty)]
  have hr := F.density_pos h
  have hr₀ : F.density ≠ 0 := ne_of_gt hr
  have hn₀ : (1 : ℚ) + m * F.density ≠ 0 := ne_of_gt (by positivity)
  have hn₁ : (1 : ℚ) + (m + 1) * F.density ≠ 0 := ne_of_gt (by positivity)
  have hn₁' : (1 : ℚ) + m * F.density + F.density ≠ 0 := ne_of_gt (by positivity)
  have hd : (m + 2 : ℚ) - (1 - 1 / F.density) ≠ 0 := by
    have hri : (0 : ℚ) < 1 / F.density := one_div_pos.mpr hr
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg _
    linarith
  field_simp [hr₀, hn₀, hn₁, hn₁']
  ring_nf
  field_simp [hn₁']
  ring

end Graph

open Classical in
/-- The rooted-edge base has unit density. -/
@[simp] theorem rootedEdge_density : rootedEdge.density = 1 := by simp [Graph.density]

open Classical in
/-- The exact natural-number extremal bound for the star base. -/
theorem rootedEdge_power_extremalNumber_le (t n : ℕ) :
    extremalNumber n (rootedEdge.power t).toSimpleGraph ≤ (t - 1) * n := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ h
  exact rootedEdge_power_free_card_edges G t h

end Erdos571.Rooted
