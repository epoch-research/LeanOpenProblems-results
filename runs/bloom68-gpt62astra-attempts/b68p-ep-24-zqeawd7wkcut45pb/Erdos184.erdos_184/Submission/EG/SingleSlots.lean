import Submission.EG.Arms

/-! # Slot assignment and color reserves for single cleanup

Number the *path indices* ending at a vertex within its endpoint fiber. Both
orientations use this same numbering. Transfer disjointness of active slots
to their image using global injectivity of the unordered arm edges.
-/
namespace EG.Single
open Arms

/-- `l` is the copy used on leaving `y`, `r` the copy used on returning to `x`.
The paths have different ends, so an index needs only one copy at each end. -/
theorem choose_copies {m : ℕ} (i : Fin 3) (x y : Fin m → ℕ)
    (load : ∀ v, (Finset.univ.filter fun j => x j = v ∨ y j = v).card ≤ 2) :
    ∃ l r : Fin m → Fin 2, Pairwise fun j k =>
      Disjoint ({(i,y j,l j), (i,x j,r j)} : Finset Slot) {(i,y k,l k), (i,x k,r k)} := by
  classical
  let F (v : ℕ) := Finset.univ.filter fun j => x j = v ∨ y j = v
  let rank (v : ℕ) : F v ↪ Fin 2 := (F v).equivFin.toEmbedding.trans (Fin.castLEEmb (load v))
  let slot (v : ℕ) (t : F v) : Slot := (i,v,rank v t)
  have unique {v w : ℕ} {s : F v} {t : F w} (h : slot v s = slot w t) : s.val = t.val := by
    have hw : v = w := congrArg Slot.source h
    subst w
    exact congrArg Subtype.val ((rank v).injective (congrArg (fun z : Slot => z.2.2) h))
  let left (j : Fin m) : F (y j) := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
  let right (j : Fin m) : F (x j) := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  refine ⟨fun j => rank _ (left j), fun j => rank _ (right j), ?_⟩
  intro j k hjk
  change Disjoint ({slot _ (left j), slot _ (right j)} : Finset Slot) {slot _ (left k), slot _ (right k)}
  apply Finset.disjoint_left.mpr
  intro t hj hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
  rcases hj with h | h <;> rcases hk with h' | h' <;> exact hjk (unique (h.symm.trans h'))

/-- The part of the slot domain owned by a single routing call. -/
def colorSlots (S : VSet) (U : Fin 3 → VSet) (i : Fin 3) : Finset Slot :=
  (slots S U).filter (fun t => t.color = i)

def armPool {E S U} (s : Supply E S U) (i : Fin 3) : Edges :=
  (colorSlots S U i).image (armEdge s.port)

theorem armPool_subset {E S U} (s : Supply E S U) (i) : armPool s i ⊆ s.edges :=
  Finset.image_subset_image (Finset.filter_subset ..)

/-- Works both between paths of one color and between entire color domains. -/
theorem arm_images_disjoint {E S U} (s : Supply E S U) {A B : Finset Slot}
    (hA : A ⊆ slots S U) (hB : B ⊆ slots S U) (hd : Disjoint A B) :
    Disjoint (A.image (armEdge s.port)) (B.image (armEdge s.port)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨u, hu, h⟩ := Finset.mem_image.mp hf
  exact Finset.disjoint_left.mp hd ht (s.picks.unique_edge (hB hu) (hA ht) h ▸ hu)

theorem armPool_disjoint {E S U} (s : Supply E S U) : Pairwise fun i j => Disjoint (armPool s i) (armPool s j) := by
  intro i j hij
  apply arm_images_disjoint s (Finset.filter_subset ..) (Finset.filter_subset ..)
  exact Finset.disjoint_left.mpr fun t ht hu => hij ((Finset.mem_filter.mp ht).2.symm.trans (Finset.mem_filter.mp hu).2)

theorem disjoint_unions {A B C D : Edges} (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) : Disjoint (A ∪ B) (C ∪ D) :=
  Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨ac, ad⟩,
    Finset.disjoint_union_right.mpr ⟨bc, bd⟩⟩

variable {E : Edges} {S : VSet} {U : Fin 3 → VSet}

/-- All returns of color `i` draw only on its own arms and induced interior. -/
noncomputable def reserve (a : Allocation E S U) (i : Fin 3) : Edges := armPool a.arms i ∪ inside E (U i)

theorem reserve_subset (a : Allocation E S U) (i) : reserve a i ⊆ a.arms.edges ∪ interiors E U :=
  Finset.union_subset_union (armPool_subset a.arms i) (inside_subset_interiors E U i)

theorem body_disjoint_reserve (a : Allocation E S U) (i j) : Disjoint (a.body i) (reserve a j) :=
  Finset.disjoint_union_right.mpr ⟨(a.body_disjoint_arms i).mono_right (armPool_subset a.arms j),
    a.body_disjoint_inside i j⟩

theorem reserve_disjoint (a : Allocation E S U) : Pairwise fun i j => Disjoint (reserve a i) (reserve a j) := by
  have mixed (i j) := (a.arms_disjoint_inside j).mono_left (armPool_subset a.arms i)
  exact fun i j hij => disjoint_unions (armPool_disjoint a.arms hij) (mixed i j) (mixed j i).symm (a.inside_disjoint hij)

end EG.Single
