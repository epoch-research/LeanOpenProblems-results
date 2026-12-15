import Submission.Root

/-!
## Gluing three possible completions at a vertex or an edge

At a typical host edge each of the three completions chooses an orientation.
Two of them must agree, which lets us patch the missing part from the second
copy while avoiding all non-root vertices of the first.
-/

open SimpleGraph Finset

namespace Erdos713

variable {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    {x y a b c : W} {u v : V} {A B C : Set W}

/-- A nonempty part attached only along `x,y`. For a single attachment vertex
use `x = y`. -/
structure Arm (H : SimpleGraph W) (x y : W) (A : Set W) : Prop where
  nonempty : A.Nonempty
  left : x ∉ A
  right : y ∉ A
  boundary : ∀ i ∈ A, ∀ j, H.Adj i j → j ∉ A → j = x ∨ j = y

lemma patch_copies (ha : a ∈ A) (hb : b ∉ A)
    (f : (H.deleteIncidenceSet a).Copy G) (g : (H.deleteIncidenceSet b).Copy G)
    (hbdy : ∀ i ∈ A, ∀ j, H.Adj i j → j ∉ A → f j = g j ∧ j ≠ b)
    (hdisj : ∀ i ∈ A, ∀ j, g i ≠ f j) : H ⊑ G := by
  classical
  let k : W → V := fun i => if i ∈ A then g i else f i
  have he {i j} (hi : i ∈ A) (hij : H.Adj i j) : G.Adj (k i) (k j) := by
    have hi' : i ≠ b := ne_of_mem_of_not_mem hi hb
    rw [show k i = g i from if_pos hi]
    by_cases hj : j ∈ A
    · rw [show k j = g j from if_pos hj]
      exact g.toHom.map_adj (deleteIncidenceSet_adj.mpr ⟨hij,hi',ne_of_mem_of_not_mem hj hb⟩)
    · obtain ⟨hfg,hj'⟩ := hbdy i hi j hij hj
      rw [show k j = f j from if_neg hj,hfg]
      exact g.toHom.map_adj (deleteIncidenceSet_adj.mpr ⟨hij,hi',hj'⟩)
  refine ⟨⟨⟨k,?_⟩,?_⟩⟩
  · intro i j hij
    by_cases hi : i ∈ A
    · exact he hi hij
    by_cases hj : j ∈ A
    · exact (he hj hij.symm).symm
    rw [show k i = f i from if_neg hi,show k j = f j from if_neg hj]
    exact f.toHom.map_adj (deleteIncidenceSet_adj.mpr
      ⟨hij,(ne_of_mem_of_not_mem ha hi).symm,(ne_of_mem_of_not_mem ha hj).symm⟩)
  · intro i j h
    change k i = k j at h
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp only [k,hi,hj,ite_true,ite_false] at h
    · exact g.injective h
    · exact (hdisj i hi j h).elim
    · exact (hdisj j hj i h.symm).elim
    · exact f.injective h

variable [Fintype W]

lemma Arm.patch (hA : Arm H x y A) (hB : Arm H x y B) (hd : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ B)
    (hf : Placed (H.deleteIncidenceSet a) x y G u v (Fintype.card W))
    (hg : Placed (H.deleteIncidenceSet b) x y G u v (Fintype.card W)) : H ⊑ G := by
  classical
  obtain ⟨f,hf₁,hf₂,_⟩ := hf ∅ (by simp) (by simp) (by simp)
  let S := univ.image f \ {f x, f y}
  have hs : S.card ≤ Fintype.card W := card_le_card sdiff_subset
    |>.trans (card_image_le.trans (le_of_eq card_univ))
  have hu : u ∉ S := by simp [S,hf₁]
  have hv (h : x ≠ y) : v ∉ S := by simp [S,hf₂ h]
  obtain ⟨g,hg₁,hg₂,hs'⟩ := hg S hs hu hv
  have hx : f x = g x := hf₁.trans hg₁.symm
  have hy : f y = g y := by
    by_cases h : x = y
    · rwa [← h]
    exact (hf₂ h).trans (hg₂ h).symm
  refine patch_copies ha (Set.disjoint_left.mp hd.symm hb) f g ?_ ?_
  · intro i hi j hij hj
    rcases hA.boundary i hi j hij hj with rfl|rfl
    · exact ⟨hx,(ne_of_mem_of_not_mem hb hB.left).symm⟩
    · exact ⟨hy,(ne_of_mem_of_not_mem hb hB.right).symm⟩
  · intro i hi j hij
    apply hs' i
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_univ j,hij.symm⟩,?_⟩
    simp only [hx,hy,mem_insert,mem_singleton]
    rintro (hh|hh)
    · exact hA.left (g.injective hh ▸ hi)
    · exact hA.right (g.injective hh ▸ hi)

omit [Fintype W] in
lemma Arm.after_deletion (hA : Arm H x y A) (ha : a ∈ A)
    [Fintype W] [DecidableRel H.Adj] (hxy : H.Adj x y ∨ x = y) (hdeg : 2 ≤ H.degree x) :
    (H.deleteIncidenceSet a).Adj x y ∨
      (x = y ∧ x ∈ (H.deleteIncidenceSet a).support) := by
  rcases hxy with h|rfl
  · exact Or.inl (deleteIncidenceSet_adj.mpr ⟨h,
      (ne_of_mem_of_not_mem ha hA.left).symm,(ne_of_mem_of_not_mem ha hA.right).symm⟩)
  right
  refine ⟨rfl, (SimpleGraph.mem_support _).mpr ?_⟩
  have ht : 1 < (H.neighborFinset x).card := by rw [card_neighborFinset_eq_degree]; exact hdeg
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp ht
  obtain ⟨k,hk,hka⟩ : ∃ k ∈ H.neighborFinset x, k ≠ a := by
    by_cases h : i = a
    · exact ⟨j,hj,h ▸ hij.symm⟩
    exact ⟨i,hi,h⟩
  exact ⟨k,deleteIncidenceSet_adj.mpr ⟨(H.mem_neighborFinset x _).mp hk,
    (ne_of_mem_of_not_mem ha hA.left).symm,hka⟩⟩

noncomputable def armCost (H : SimpleGraph W) (a : W) (n : ℕ) :=
  2^(2*Fintype.card W+2) * extremalNumber n (H.deleteIncidenceSet a) + n * Fintype.card W

/-- For a pattern with three separate arms at one vertex or along one edge, its
extremal number is bounded by those of three graphs obtained by removing one
vertex from each arm (retaining it as an isolated vertex). -/
theorem arms_bound [DecidableRel H.Adj]
    (hxy : H.Adj x y ∨ x = y) (hdeg : 2 ≤ H.degree x)
    (hA : Arm H x y A) (hB : Arm H x y B) (hC : Arm H x y C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) {n : ℕ} (hn : 3*Fintype.card W ≤ n) :
    extremalNumber n H ≤ armCost H a n + armCost H b n + armCost H c n := by
  classical
  rw [← Fintype.card_fin n,extremalNumber_le_iff]
  intro G _ hG
  let D (t : W) := defects (H.deleteIncidenceSet t) x y G (Fintype.card W)
  have hd {S} (hs : Arm H x y S) {w : W} (hw : w ∈ S) :
      (D w).card ≤ armCost H w (Fintype.card (Fin n)) :=
    defects_bound (hs.after_deletion hw hxy hdeg) G (by rw [Fintype.card_fin]; omega)
  have hs : G.edgeFinset ⊆ D a ∪ D b ∪ D c := by
    intro z hz
    induction z using Sym2.inductionOn with
    | _ u v =>
      by_contra h
      simp only [notMem_union] at h
      obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
      rcases not_defective hz h₁ with f|f <;> rcases not_defective hz h₂ with g|g
      · exact hG (hA.patch hB hab ha hb f g)
      · rcases not_defective hz h₃ with k|k
        · exact hG (hA.patch hC hac ha hc f k)
        · exact hG (hB.patch hC hbc hb hc g k)
      · rcases not_defective hz h₃ with k|k
        · exact hG (hB.patch hC hbc hb hc g k)
        · exact hG (hA.patch hC hac ha hc f k)
      · exact hG (hA.patch hB hab ha hb f g)
  exact (card_le_card hs).trans <| (card_union_le ..).trans <| Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add (hd hA ha) (hd hB hb))) (hd hC hc)

lemma disconnected_bound (hab : ¬ H.Reachable a b) {n : ℕ} (hn : 2*Fintype.card W ≤ n) :
    extremalNumber n H ≤ armCost H a n + armCost H b n := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hG
  by_contra! hl
  have hf (z : W) (h : armCost H z (Fintype.card (Fin n)) < G.edgeFinset.card)
      (S : Finset (Fin n)) (hs : S.card ≤ Fintype.card W) :
      ∃ f : (H.deleteIncidenceSet z).Copy G, ∀ i, f i ∉ S := by
    refine copy_outside S (by rw [Fintype.card_fin];omega) (lt_of_le_of_lt ?_ h)
    unfold armCost
    rw [mul_comm (S.card)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.mul_le_mul_left _ hs)
  obtain ⟨f,_⟩ := hf a (by omega) ∅ (by simp)
  obtain ⟨g,hg⟩ := hf b (by omega) (univ.image f) (card_image_le.trans (le_of_eq card_univ))
  apply hG
  refine patch_copies (A := {i | H.Reachable a i}) (Reachable.refl _) hab f g ?_ ?_
  · intro i hi j hij hj
    exact (hj (Reachable.trans hi hij.reachable)).elim
  · intro i _ j he
    exact hg i (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)

end Erdos713
