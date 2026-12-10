import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Cutting a successor permutation into paths of nested intervals

At a strict local extremum, taking a strictly shorter outgoing edge leaves the previous
(non-shared) endpoint outside the new closed rank interval. Thus the whole decreasing run,
not just its list of edge labels, is vertex-simple in the original graph. There is one
nonempty path per non-decrease of the successor permutation.
-/

namespace Erdos184.NestedPaths

open SimpleGraph

variable {E V : Type*}

/-- The ranked length of the oriented label, independent of its orientation. -/
def edgeLength (rank : V → ℕ) (tail head : E → V) (e : E) : ℕ :=
  Nat.dist (rank (tail e)) (rank (head e))

theorem edgeLength_eq_max_sub_min (rank : V → ℕ) (tail head : E → V) (e : E) :
    edgeLength rank tail head e = max (rank (tail e)) (rank (head e)) -
      min (rank (tail e)) (rank (head e)) := Nat.dist_eq_max_sub_min

/-- Cut immediately after these labels. Ties are cuts. -/
def bad [Fintype E] (len : E → ℕ) (σ : Equiv.Perm E) : Finset E :=
  Finset.univ.filter (fun e ↦ len e ≤ len (σ e))

@[simp] theorem mem_bad [Fintype E] {len : E → ℕ} {σ : Equiv.Perm E} {e : E} :
    e ∈ bad len σ ↔ len e ≤ len (σ e) := by simp [bad]

/-- Reachability by zero or more *uncut* successor steps. -/
def Follows (len : E → ℕ) (σ : Equiv.Perm E) (a b : E) : Prop :=
  Relation.ReflTransGen (fun e f ↦ σ e = f ∧ len f < len e) a b

private theorem follows_head {len : E → ℕ} {σ : Equiv.Perm E} {a b : E} :
    Follows len σ a b ↔ b = a ∨ len (σ a) < len a ∧ Follows len σ (σ a) b := by
  constructor
  · intro h
    obtain he | ⟨_, ⟨rfl, hlt⟩, hc⟩ := h.cases_head
    · exact Or.inl he.symm
    · exact Or.inr ⟨hlt, hc⟩
  · rintro (rfl | ⟨hlt, hc⟩)
    · exact .refl
    · exact hc.head ⟨rfl, hlt⟩

private theorem follows_tail {len : E → ℕ} {σ : Equiv.Perm E} {a b : E} :
    Follows len σ a b ↔ b = a ∨ Follows len σ a (σ.symm b) ∧ len b < len (σ.symm b) := by
  constructor
  · intro h
    obtain he | ⟨c, hc, hs, hlt⟩ := h.cases_tail
    · exact Or.inl he
    · exact Or.inr ⟨by simpa only [Follows, ← hs, Equiv.symm_apply_apply] using hc,
          by simpa only [← hs, Equiv.symm_apply_apply] using hlt⟩
  · rintro (rfl | ⟨hc, hlt⟩)
    · exact .refl
    · exact hc.tail ⟨σ.apply_symm_apply b, hlt⟩

/-- Every label is reached from the successor of exactly one cut. This uses only the
permutation and a natural length, not the ambient vertices or graph. -/
theorem existsUnique_start [Fintype E] (len : E → ℕ) (σ : Equiv.Perm E) (f : E) :
    ∃! i : ↥(bad len σ), Follows len σ (σ i) f := by
  by_cases h : len (σ.symm f) ≤ len f
  · have hcut : σ.symm f ∈ bad len σ := mem_bad.mpr (by simpa using h)
    refine ⟨⟨σ.symm f, hcut⟩, ?_, ?_⟩
    · change Follows len σ (σ (σ.symm f)) f
      rw [σ.apply_symm_apply]; exact .refl
    · intro j hj
      obtain hj | ⟨_, hlt⟩ := follows_tail.mp hj
      · exact Subtype.ext (σ.eq_symm_apply.mpr hj.symm)
      · exact (h.not_gt hlt).elim
  · obtain ⟨i, hi, hu⟩ := existsUnique_start len σ (σ.symm f)
    refine ⟨i, follows_tail.mpr (Or.inr ⟨hi, lt_of_not_ge h⟩), ?_⟩
    intro j hj
    obtain hj | ⟨hj, _⟩ := follows_tail.mp hj
    · have hj' := mem_bad.mp j.property
      exact (h (by simpa [hj] using hj')).elim
    · exact hu j hj
termination_by (Finset.univ.sup len) - len f
decreasing_by
  have hb : len (σ.symm f) ≤ Finset.univ.sup len := Finset.le_sup (Finset.mem_univ _)
  omega

/-- Ambient unordered edges of the forward run beginning with `a`. -/
def runEdges {β : Type*} (edge : E → β) (len : E → ℕ) (σ : Equiv.Perm E) (a : E) : Set β :=
  edge '' {b | Follows len σ a b}

private theorem runEdges_step {β : Type*} (edge : E → β) {len : E → ℕ} {σ : Equiv.Perm E}
    {a : E} (h : len (σ a) < len a) :
    runEdges edge len σ a = insert (edge a) (runEdges edge len σ (σ a)) := by
  have hs : {b | Follows len σ a b} = insert a {b | Follows len σ (σ a) b} := by
    ext b; exact follows_head.trans (by simp [h])
  rw [runEdges, hs, Set.image_insert_eq]; rfl

private theorem runEdges_stop {β : Type*} (edge : E → β) {len : E → ℕ} {σ : Equiv.Perm E}
    {a : E} (h : ¬len (σ a) < len a) : runEdges edge len σ a = {edge a} := by
  have hs : {b | Follows len σ a b} = {a} := by
    ext b; exact follows_head.trans (by simp [h])
  rw [runEdges, hs, Set.image_singleton]

/-- The shared endpoint `b` is strictly above both neighbors or strictly below both. -/
def Extremum (a b c : ℕ) : Prop := (a < b ∧ c < b) ∨ (b < a ∧ b < c)

private theorem nested_interval {a b c x : ℕ} (turn : Extremum a b c)
    (shrink : Nat.dist b c < Nat.dist a b) (hx : x ∈ Set.Icc (min b c) (max b c)) :
    x ∈ Set.Icc (min a b) (max a b) ∧ x ≠ a := by
  rcases turn with ⟨hab, hcb⟩ | ⟨hba, hbc⟩
  · simp only [Nat.dist_eq_max_sub_min, min_eq_left hab.le, max_eq_right hab.le,
      min_eq_right hcb.le, max_eq_left hcb.le, Set.mem_Icc] at *
    omega
  · simp only [Nat.dist_eq_max_sub_min, min_eq_left hbc.le, max_eq_right hbc.le,
      min_eq_right hba.le, max_eq_left hba.le, Set.mem_Icc] at *
    omega

/-- A path with both original-vertex endpoints retained. -/
abbrev PackedPath (G : SimpleGraph V) := Σ u v, G.Path u v

/-- A partition by nonempty simple paths; only edges, not vertices, must be disjoint. -/
def IsPathPartition {I : Type*} {G : SimpleGraph V} (S : Set (Sym2 V)) (p : I → PackedPath G) : Prop :=
  (∀ i, 0 < (p i).2.2.val.length) ∧
  Set.PairwiseDisjoint Set.univ (fun i ↦ (p i).2.2.val.edgeSet) ∧
  (⋃ i, (p i).2.2.val.edgeSet) = S

theorem IsPathPartition.reindex {I J : Type*} {G : SimpleGraph V} {S : Set (Sym2 V)}
    {p : I → PackedPath G} (h : IsPathPartition S p) (e : J ≃ I) :
    IsPathPartition S (fun j ↦ p (e j)) := by
  refine ⟨fun j ↦ h.1 (e j), ?_, (e.surjective.iUnion_comp _).trans h.2.2⟩
  intro j _ k _ hjk
  exact h.2.1 (Set.mem_univ (e j)) (Set.mem_univ (e k)) (fun he ↦ hjk (e.injective he))

section Geometry
variable (G : SimpleGraph V) (tail head : E → V) (rank : V → ℕ) (σ : Equiv.Perm E)
variable (hadj : ∀ e, G.Adj (tail e) (head e)) (hσ : ∀ e, tail (σ e) = head e)
variable (hturn : ∀ e, Extremum (rank (tail e)) (rank (head e)) (rank (head (σ e))))

local notation "len" => edgeLength rank tail head
local notation "edge" => (fun e ↦ s(tail e, head e))
local notation "box" => (fun e ↦ Set.Icc (min (rank (tail e)) (rank (head e)))
  (max (rank (tail e)) (rank (head e))))

include hturn hσ hadj in
/-- The entire run from `e` is a genuine graph path, and every vertex of it is in the first
edge's closed rank interval. Vertex finiteness and injectivity of `rank` are not needed. -/
theorem exists_run_path (e : E) : ∃ (z : V) (p : G.Path (tail e) z),
    0 < p.val.length ∧ (∀ v ∈ p.val.support, rank v ∈ box e) ∧
      p.val.edgeSet = runEdges edge len σ e := by
  have htail : rank (tail e) ∈ box e := ⟨min_le_left _ _, le_max_left _ _⟩
  by_cases h : len (σ e) < len e
  · obtain ⟨z, p, _, hbox, hedges⟩ := exists_run_path (σ e)
    have hsub (v : V) (hv : v ∈ p.val.support) : rank v ∈ box e ∧ rank v ≠ rank (tail e) := by
      apply nested_interval (hturn e)
      · simpa only [edgeLength, hσ] using h
      · simpa only [hσ] using hbox v hv
    have hfresh : tail e ∉ p.val.support := fun hv ↦ (hsub _ hv).2 rfl
    have ha : G.Adj (tail e) (tail (σ e)) := (hσ e).symm ▸ hadj e
    refine ⟨z, ⟨.cons ha p.val, p.property.cons hfresh⟩, Nat.zero_lt_succ _, ?_, ?_⟩
    · intro v hv
      obtain rfl | hv := List.mem_cons.mp hv
      · exact htail
      · exact (hsub v hv).1
    · rw [runEdges_step edge h, Walk.edgeSet_cons, hedges, hσ]
  · refine ⟨head e, Path.singleton (hadj e), by simp [Path.singleton], ?_, ?_⟩
    · intro v hv
      simp [Path.singleton] at hv
      rcases hv with rfl | rfl
      · exact htail
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · simp [Path.singleton, runEdges_stop edge h]
termination_by edgeLength rank tail head e

variable [Fintype E]

include hturn hσ hadj in
/-- Exact cut-indexed version. The path indexed by `i` starts at `tail (σ i)` and uses exactly
those ambient edges reached without another cut, beginning with label `σ i`. -/
theorem exists_cut_paths (hinj : Function.Injective edge) :
    ∃ p : ↥(bad len σ) → PackedPath G,
      (∀ i, (p i).1 = tail (σ i) ∧ (p i).2.2.val.edgeSet = runEdges edge len σ (σ i)) ∧
        IsPathPartition (Set.range edge) p := by
  classical
  choose z q hpos _ hset using fun i : ↥(bad len σ) ↦
    exists_run_path G tail head rank σ hadj hσ hturn (σ i)
  let p : ↥(bad len σ) → PackedPath G := fun i ↦ ⟨tail (σ i), z i, q i⟩
  have hm (i : ↥(bad len σ)) (x : Sym2 V) :
      x ∈ (p i).2.2.val.edgeSet ↔ ∃ f, Follows len σ (σ i) f ∧ edge f = x := by
    change x ∈ (q i).val.edgeSet ↔ _
    rw [hset]; rfl
  refine ⟨p, fun i ↦ ⟨rfl, hset i⟩, hpos, ?_, ?_⟩
  · intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    obtain ⟨a, ha, hax⟩ := (hm i x).mp hxi
    obtain ⟨b, hb, hbx⟩ := (hm j x).mp hxj
    have hab := hinj (hax.trans hbx.symm)
    subst b
    exact hij ((existsUnique_start len σ a).unique ha hb)
  · ext x
    simp only [Set.mem_iUnion, hm, Set.mem_range]
    constructor
    · rintro ⟨_, f, _, hf⟩
      exact ⟨f, hf⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨i, hi, _⟩ := existsUnique_start len σ f
      exact ⟨i, f, hi, rfl⟩

include hturn hσ hadj in
/-- **Path extraction.** A bound on the number of non-decreasing transitions is a bound on the
number of nonempty, pairwise edge-disjoint simple paths partitioning the encoded edges. -/
theorem exists_path_partition (hinj : Function.Injective edge) {K : ℕ}
    (hK : (bad len σ).card ≤ K) :
    ∃ n ≤ K, ∃ p : Fin n → PackedPath G, IsPathPartition (Set.range edge) p := by
  obtain ⟨p, _, hp⟩ := exists_cut_paths G tail head rank σ hadj hσ hturn hinj
  exact ⟨_, hK, _, hp.reindex (bad len σ).equivFin.symm⟩

include hturn hσ in
/-- Subset interface: an equivalence to an actual set of ambient edges supplies both adjacency
and uniqueness. Set `S := G.edgeSet` for a partition of the entire graph. -/
theorem exists_path_partition_of_equiv (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) (labels : E ≃ S)
    (hends : ∀ e, edge e = (labels e).val) {K : ℕ} (hK : (bad len σ).card ≤ K) :
    ∃ n ≤ K, ∃ p : Fin n → PackedPath G, IsPathPartition S p := by
  have ha (e : E) : G.Adj (tail e) (head e) := by
    apply G.mem_edgeSet.mp
    change edge e ∈ G.edgeSet
    rw [hends]; exact hS (labels e).property
  have hi : Function.Injective edge := fun a b hab ↦ labels.injective <| Subtype.ext <|
    (hends a).symm.trans (hab.trans (hends b))
  have hr : Set.range edge = S := by
    ext x
    constructor
    · rintro ⟨e, rfl⟩
      exact (hends e).symm ▸ (labels e).property
    · intro hx
      obtain ⟨e, he⟩ := labels.surjective ⟨x, hx⟩
      exact ⟨e, (hends e).trans (congrArg Subtype.val he)⟩
  rw [← hr]
  exact exists_path_partition G tail head rank σ ha hσ hturn hi hK

end Geometry

end Erdos184.NestedPaths
