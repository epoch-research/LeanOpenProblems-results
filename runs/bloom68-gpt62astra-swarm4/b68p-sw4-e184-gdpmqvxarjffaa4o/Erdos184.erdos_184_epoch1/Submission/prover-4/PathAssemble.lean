import Submission.PathIF

/-! # Assembling the paths between successive cuts -/

namespace EG184

open SimpleGraph
open scoped Classical

universe u

/-- A decomposition into paths and leftover edges, with at most four path endpoints
at any vertex. The statement itself does not depend on an ordering of the vertices. -/
abbrev HasPathDecomp {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (a b : Fin r → V) (p : ∀ i, G.Walk (a i) (b i)) (F : Finset (Sym2 V)),
    r ≤ 2 * Fintype.card V ∧ F.card ≤ 2 * Fintype.card V ∧
      (∀ i, (p i).IsPath ∧ a i ≠ b i) ∧
      (∀ v, (Finset.univ.filter (fun i => a i = v)).card +
        (Finset.univ.filter (fun i => b i = v)).card ≤ 4) ∧
      F ⊆ G.edgeFinset ∧ (∀ i, Disjoint (↑F : Set (Sym2 V)) (p i).edgeSet) ∧
      (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => (p i).edgeSet) ∧
      ((↑F : Set _) ∪ ⋃ i, (p i).edgeSet) = G.edgeSet

variable {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

private theorem cutTag_injective (D : RunData G) :
    Function.Injective (fun c : D.cut => (D.hi c, D.dst c)) := by
  intro c d h
  exact Subtype.ext (D.cutInj _ c.property _ d.property (congrArg Prod.snd h) (congrArg Prod.fst h))

private theorem numCuts_le (D : RunData G) : D.cut.card ≤ 2 * Fintype.card V := by
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_le_of_injective _ (cutTag_injective D)

/-- At a fixed destination, the side of a cut determines it uniquely. -/
private theorem cutMultiplicity_le (D : RunData G) {r : ℕ} (idx : Fin r ≃ D.cut) (v : V) :
    (Finset.univ.filter (fun i => D.dst (idx i) = v)).card ≤ 2 := by
  calc
    _ ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun i => D.hi (idx i)) (fun _ _ => Finset.mem_univ _)
      intro i hi j hj hside
      apply idx.injective
      exact cutTag_injective D (Prod.ext hside
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
    _ = 2 := by simp

/-- The edges described by the run offsets form a partition of the image of `D.E`:
each edge of a run comes from an offset, and each edge index has a unique run. -/
private theorem runEdge_partition (D : RunData G) (A : Segs D.f D.cut)
    (S : D.cut → Set (Sym2 V))
    (hS : ∀ c z, z ∈ S c ↔ ∃ j, 0 < j ∧ j ≤ A.len c ∧
      s(D.src ((D.f ^ j) (c : D.E)), D.dst ((D.f ^ j) (c : D.E))) = z)
    {r : ℕ} (idx : Fin r ≃ D.cut) :
    (Set.univ : Set (Fin r)).PairwiseDisjoint (fun i => S (idx i)) ∧
      (⋃ i, S (idx i)) = ↑(Finset.univ.image (fun e => s(D.src e, D.dst e))) := by
  let edge (e : D.E) := s(D.src e, D.dst e)
  have within {c : D.cut} {z : Sym2 V} (hz : z ∈ S c) : z ∈ Finset.univ.image edge := by
    obtain ⟨j, _, _, rfl⟩ := (hS c z).mp hz
    exact Finset.mem_image_of_mem edge (Finset.mem_univ _)
  have owner (e : D.E) : ∃! c, edge e ∈ S c := by
    simpa only [hS, edge, D.distinct.eq_iff] using A.cover e
  constructor
  · intro i _ k _ hne
    refine Set.disjoint_left.mpr ?_
    intro z hi hk
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (within hi)
    exact hne (idx.injective ((owner e).unique hi hk))
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact within hi
    · intro hz
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨c, hc, _⟩ := owner e
      exact Set.mem_iUnion.mpr ⟨idx.symm c, by simpa using hc⟩

/-- Indexing the runs by their initial cuts gives the path decomposition. The final
cuts are a permutation of the initial cuts, so they obey the same multiplicity bound. -/
theorem path_decomp_of_runs (D : RunData G) (A : Segs D.f D.cut)
    (paths : ∀ b : D.cut, ∃ p : G.Walk (D.dst b) (D.dst (A.nextCut b)),
      p.IsPath ∧ D.dst b ≠ D.dst (A.nextCut b) ∧
        ∀ z, z ∈ p.edgeSet ↔ ∃ j, 0 < j ∧ j ≤ A.len b ∧
          s(D.src ((D.f ^ j) (b : D.E)), D.dst ((D.f ^ j) (b : D.E))) = z) :
    HasPathDecomp G := by
  choose w hpath hne hmem using paths
  let idx := D.cut.equivFin.symm
  obtain ⟨hpair, hunion⟩ := runEdge_partition D A (fun c => (w c).edgeSet) hmem idx
  have hF : Disjoint (↑D.F : Set (Sym2 V)) (⋃ i, (w (idx i)).edgeSet) := by
    rw [hunion, Finset.disjoint_coe]
    exact D.disj
  refine ⟨D.cut.card, fun i => D.dst (idx i), fun i => D.dst (A.nextCut (idx i)),
    fun i => w (idx i), D.F, numCuts_le D, D.left, fun i => ⟨hpath (idx i), hne (idx i)⟩,
    fun v => Nat.add_le_add (cutMultiplicity_le D idx v)
      (cutMultiplicity_le D (idx.trans A.nextCut) v),
    ?_, fun i => hF.mono_right (Set.subset_iUnion (fun k => (w (idx k)).edgeSet) i), hpair, ?_⟩
  · rw [← D.cover]
    exact Finset.subset_union_left
  · rw [hunion, ← Finset.coe_union, D.cover, G.coe_edgeFinset]

end EG184
