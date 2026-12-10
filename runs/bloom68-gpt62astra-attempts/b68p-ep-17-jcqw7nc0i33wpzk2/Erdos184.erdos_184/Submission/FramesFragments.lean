import Submission.FramesLayout

/-!
# Closing ordered path fragments

Use `Frame.Fragments.ofDisjoint` on the ordered vertex lists, then `Frame.ofFragments`.
The required lower bound is on the *total* number of vertices: a single path of positive
edge length works, as do several singleton vertex lists. `P.gap i` is the request from the
last vertex of fragment `i` to the first vertex of `next i`, not the reverse orientation.
`P.gapEquiv` certifies that these are all the requests and is suitable for reindexing sums.
The fixed-edge equation uses exactly the list-sum format of `EG184.path_partition`.
-/

namespace EG184.Frame

/-- Our index successor is mathlib's rotation permutation, including for `n = 1`. -/
theorem next_eq_rotate {n : ℕ} (i : Fin n) : next i = finRotate n i := by
  let := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add]
  change (i.val + 1) % n = (i.val + 1 % n) % n
  rw [Nat.add_mod_mod]

theorem sum_next {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ∑ i, f (next i) = ∑ i, f i := by
  simp only [next_eq_rotate]; exact Equiv.sum_comp (finRotate n) f

namespace Blocks

variable {n : ℕ}

/-- Supply arbitrary nonempty vertex lists indexed in cyclic order. -/
def ofLists (p : Fin n → List ℕ) (hp : ∀ i, p i ≠ []) : Blocks n :=
  ⟨fun i => (p i).head (hp i), fun i => (p i).tail⟩

@[simp] theorem ofLists_part (p : Fin n → List ℕ) (hp : ∀ i, p i ≠ []) (i : Fin n) :
    (ofLists p hp).part i = p i := List.cons_head_tail (hp i)

@[simp] theorem ofLists_verts (p : Fin n → List ℕ) (hp : ∀ i, p i ≠ []) :
    (ofLists p hp).verts = (List.ofFn p).flatten := by
  rw [verts, show (ofLists p hp).part = p from funext (ofLists_part p hp)]

/-- With simple prescribed vertices the contribution of each block to a forbidden set can
be counted **after** intersecting with the reserve (or reserve part of a class). -/
theorem card_inter_verts (B : Blocks n) (hn : B.verts.Nodup) (A : Finset ℕ) :
    (B.verts.toFinset ∩ A).card = ∑ i, ((B.part i).toFinset ∩ A).card := by
  have hdis := (List.nodup_flatten.mp hn).2
  have hpair := List.pairwise_ofFn.mp hdis
  have eq : B.verts.toFinset = Finset.univ.biUnion fun i => (B.part i).toFinset := by
    ext x; simp
  rw [eq, Finset.biUnion_inter]
  apply Finset.card_biUnion
  intro i _ j _ hij
  apply Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
  apply List.disjoint_toFinset_iff_disjoint.mpr
  rcases lt_or_gt_of_ne hij with h | h
  · exact hpair h
  · exact (hpair h).symm

end Blocks

/-- The data of one ordered batch. The flattening's `Nodup` simultaneously says that the
paths are simple and that different paths in this batch are vertex-disjoint. -/
structure Fragments where
  paths : List (List ℕ)
  nonempty : ∀ p ∈ paths, p ≠ []
  nodup : paths.flatten.Nodup
  two_le : 2 ≤ paths.flatten.length

/-- A convenience constructor with separate path simplicity and pairwise disjointness. -/
def Fragments.ofDisjoint (paths : List (List ℕ)) (hne : ∀ p ∈ paths, p ≠ [])
    (hn : ∀ p ∈ paths, p.Nodup) (hd : paths.Pairwise List.Disjoint)
    (h₂ : 2 ≤ paths.flatten.length) : Fragments :=
  ⟨paths, hne, List.nodup_flatten.mpr ⟨hn, hd⟩, h₂⟩

variable (P : Fragments)

theorem Fragments.paths_ne_nil : P.paths ≠ [] := by
  intro h
  have := P.two_le
  simp [h] at this

instance Fragments.neZero_length : NeZero P.paths.length := ⟨(List.length_pos_iff.mpr P.paths_ne_nil).ne'⟩

/-- The block layout given by the paths in their original order. -/
def Fragments.blocks : Blocks P.paths.length :=
  Blocks.ofLists P.paths.get fun i => P.nonempty _ (P.paths.get_mem i)

@[simp] theorem Fragments.blocks_part (i : Fin P.paths.length) : P.blocks.part i = P.paths.get i :=
  Blocks.ofLists_part ..

@[simp] theorem Fragments.blocks_verts : P.blocks.verts = P.paths.flatten := by
  simp [Fragments.blocks]

/-- Frame acquired by retaining all path edges, and inserting a cyclic gap after each path. -/
def ofFragments : Frame where
  verts := P.blocks.verts
  nodup := P.blocks_verts.symm ▸ P.nodup
  two_le := P.blocks_verts.symm ▸ P.two_le
  gaps := P.blocks.boundaries

@[simp] theorem ofFragments_verts : (ofFragments P).verts = P.paths.flatten := P.blocks_verts

@[simp] theorem ofFragments_card_gaps : (ofFragments P).gaps.card = P.paths.length := P.blocks.card_boundaries

@[simp] theorem ofFragments_gaps_nonempty : (ofFragments P).gaps.Nonempty :=
  Finset.card_pos.mp ((ofFragments_card_gaps P).symm ▸ List.length_pos_iff.mpr P.paths_ne_nil)

theorem ofFragments_fixedEdges : (ofFragments P).fixedEdges =
    (P.paths.map (fun p => (↑(pathEdges p) : Multiset Edge))).sum := by
  calc _ = ∑ i, (↑(pathEdges (P.blocks.part i)) : Multiset Edge) := P.blocks.internal_edges
       _ = _ := by
         simp only [P.blocks_part]
         exact Fin.sum_univ_fun_getElem P.paths (fun p => (↑(pathEdges p) : Multiset Edge))

/-- The gap leaving the end of fragment `i`. -/
def Fragments.gap (i : Fin P.paths.length) : (ofFragments P).Gap :=
  ⟨P.blocks.stop i, P.blocks.mem_boundaries.mpr ⟨i, rfl⟩⟩

/-- Bijection, not merely a surjection onto endpoint *pairs*. This keeps labels, positions,
and multiplicities straight even when comparing the two directions of an undirected edge. -/
noncomputable def Fragments.gapEquiv : Fin P.paths.length ≃ (ofFragments P).Gap :=
  Equiv.ofBijective P.gap ⟨fun _ _ h => P.blocks.stop_injective (congrArg Subtype.val h), by
    intro g; obtain ⟨i, hi⟩ := P.blocks.mem_boundaries.mp g.prop
    exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem Fragments.gapEquiv_apply (i : Fin P.paths.length) : P.gapEquiv i = P.gap i := rfl

@[simp] theorem Fragments.gap_src (i : Fin P.paths.length) :
    (ofFragments P).src (P.gap i) = (P.paths.get i).getLast (P.nonempty _ (P.paths.get_mem i)) := by
  change P.blocks.verts.get (P.blocks.stop i) = _
  simp only [Blocks.get_stop, Blocks.last_eq_getLast, P.blocks_part]

@[simp] theorem Fragments.gap_dst (i : Fin P.paths.length) :
    (ofFragments P).dst (P.gap i) = (P.paths.get (next i)).head (P.nonempty _ (P.paths.get_mem _)) := by
  change P.blocks.verts.get (next (P.blocks.stop i)) = _
  rw [Blocks.next_stop, Blocks.get_start]; rfl

/-- Reindex the oriented end load by path, with no `next` in the resulting first-end sum. -/
theorem ofFragments_end_sum {M : Type*} [AddCommMonoid M] (s t : ℕ → M) :
    ∑ g : (ofFragments P).Gap, (s ((ofFragments P).src g) + t ((ofFragments P).dst g)) =
      (∑ i : Fin P.paths.length, s ((P.paths.get i).getLast (P.nonempty _ (P.paths.get_mem i)))) +
      ∑ i : Fin P.paths.length, t ((P.paths.get i).head (P.nonempty _ (P.paths.get_mem i))) := by
  rw [← P.gapEquiv.sum_comp (fun g => s ((ofFragments P).src g) + t ((ofFragments P).dst g))]
  simp only [P.gapEquiv_apply, P.gap_src, P.gap_dst, Finset.sum_add_distrib]
  congr 1
  exact sum_next fun i => t ((P.paths.get i).head (P.nonempty _ (P.paths.get_mem i)))

/-- Restricted prescribed-vertex budget for a batch, independent of long paths off `A`. -/
theorem ofFragments_card_prescribed_inter (A : Finset ℕ) :
    ((ofFragments P).verts.toFinset ∩ A).card = ∑ i : Fin P.paths.length, ((P.paths.get i).toFinset ∩ A).card := by
  simpa only [ofFragments, P.blocks_part] using P.blocks.card_inter_verts (ofFragments P).nodup A

end EG184.Frame
