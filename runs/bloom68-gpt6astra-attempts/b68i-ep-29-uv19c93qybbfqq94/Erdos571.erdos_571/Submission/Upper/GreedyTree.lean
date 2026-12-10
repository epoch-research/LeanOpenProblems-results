import Submission.Upper.RichWalks

/-!
# Injective greedy tree embedding from threshold sets

A finite rooted tree is presented in parent-before-child order. `height` is the
remaining depth, so that each child lowers it by one. The theorem embeds all
vertices, not just a homomorphic image, and avoids a specified finite set.
The sufficient threshold is `|Z| + |T| ≤ M`; thus forbidden vertices are
explicitly accounted for even when the threshold sets are formed in `G`.
-/

namespace Erdos571.Upper

open Finset Function SimpleGraph

/-- A finite rooted tree in parent-before-child order, with a remaining-depth
label. Vertex zero is the root; `N` is the number of nonroot vertices. -/
structure OrderedTree (N : ℕ) where
  parent : Fin (N + 1) → Fin (N + 1)
  parent_lt : ∀ i, i ≠ 0 → (parent i).val < i.val
  height : Fin (N + 1) → ℕ
  height_parent : ∀ i, i ≠ 0 → height (parent i) = height i + 1

namespace OrderedTree

variable {N : ℕ} (T : OrderedTree N)

/-- The ordinary simple graph represented by the parent data. -/
def graph : SimpleGraph (Fin (N + 1)) where
  Adj i j := (j ≠ 0 ∧ T.parent j = i) ∨ (i ≠ 0 ∧ T.parent i = j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro i
    rintro (⟨hi, hp⟩ | ⟨hi, hp⟩) <;>
      have h := T.parent_lt i hi <;> simp [hp] at h⟩

@[simp] theorem graph_adj (i j : Fin (N + 1)) :
    T.graph.Adj i j ↔ (j ≠ 0 ∧ T.parent j = i) ∨ (i ≠ 0 ∧ T.parent i = j) :=
  Iff.rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (Y Z : Finset V) (M : ℕ) (v : V)

/-- Internal invariant for the greedy construction. Only indices at most `n`
have been embedded; the map on later indices is irrelevant. -/
private structure Partial (n : ℕ) where
  map : Fin (N + 1) → V
  root : map 0 = v
  inj : ∀ i j, i.val ≤ n → j.val ≤ n → map i = map j → i = j
  rich_mem : ∀ i, i.val ≤ n → map i ∈ rich G Y M (T.height i)
  avoid : ∀ i, i.val ≤ n → map i ∉ Z
  edge : ∀ i, i.val ≤ n → i ≠ 0 → G.Adj (map (T.parent i)) (map i)

/-- The full greedy embedding lemma with a bounded forbidden set. The output
is a genuine `SimpleGraph.Copy`, i.e. an injective adjacency-preserving map. -/
theorem embed_of_rich
    (hroot : v ∈ rich G Y M (T.height 0)) (hv : v ∉ Z)
    (hM : Z.card + (N + 1) ≤ M) :
    ∃ f : T.graph.Copy G, f 0 = v ∧
      (∀ i, f i ∉ Z) ∧ (∀ i, f i ∈ rich G Y M (T.height i)) := by
  classical
  have hexists : ∀ n, n ≤ N → Nonempty (Partial T G Y Z M v n) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨{ map := fun _ => v
                root := rfl
                inj := ?_
                rich_mem := ?_
                avoid := fun _ _ => hv
                edge := ?_ }⟩
      · intro i j hi hj _
        apply Fin.ext
        omega
      · intro i hi
        have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        simpa [hi0] using hroot
      · intro i hi hi0
        exact (hi0 (Fin.ext (by simp only [Fin.val_zero]; omega))).elim
    | succ n ih =>
      intro hn
      obtain ⟨F⟩ := ih (by omega)
      let t : Fin (N + 1) := ⟨n + 1, by omega⟩
      have ht : t ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp [t] at this
      have hp : (T.parent t).val ≤ n := by
        have := T.parent_lt t ht
        change (T.parent t).val < n + 1 at this
        omega
      let C := (G.neighborFinset (F.map (T.parent t))).filter
        (fun w => w ∈ rich G Y M (T.height t))
      have hC : M ≤ C.card := by
        have h := F.rich_mem (T.parent t) hp
        rw [T.height_parent t ht] at h
        exact (mem_rich_succ G Y M (T.height t) _).mp h
      let B := Z ∪ (Iio t).image F.map
      have hB : B.card < M := by
        have hc : B.card ≤ Z.card + (n + 1) := by
          calc
            B.card ≤ Z.card + ((Iio t).image F.map).card := card_union_le _ _
            _ ≤ Z.card + (Iio t).card := Nat.add_le_add_left (card_image_le) _
            _ = Z.card + (n + 1) := by simp [t]
        omega
      obtain ⟨x, hxC, hxB⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_le hC)
      have hxZ : x ∉ Z := fun h => hxB (mem_union_left _ h)
      have hxold (i : Fin (N + 1)) (hi : i.val ≤ n) : x ≠ F.map i := by
        intro heq
        apply hxB
        apply mem_union_right
        apply mem_image.mpr
        exact ⟨i, mem_Iio.mpr (show i < t by change i.val < n + 1; omega), heq.symm⟩
      let f := Function.update F.map t x
      have fold (i : Fin (N + 1)) (hi : i.val ≤ n) : f i = F.map i := by
        apply Function.update_of_ne
        intro hit
        have := congrArg Fin.val hit
        dsimp [t] at this
        omega
      have ft : f t = x := Function.update_self _ _ _
      have small (i : Fin (N + 1)) (hi : i.val ≤ n + 1) (hit : i ≠ t) :
          i.val ≤ n := by
        have hne : i.val ≠ n + 1 := fun h => hit (Fin.ext h)
        omega
      refine ⟨{ map := f
                root := ?_
                inj := ?_
                rich_mem := ?_
                avoid := ?_
                edge := ?_ }⟩
      · rw [fold 0 (by simp)]
        exact F.root
      · intro i j hi hj heq
        by_cases hit : i = t
        · subst i
          by_cases hjt : j = t
          · exact hjt.symm
          · rw [ft, fold j (small j hj hjt)] at heq
            exact (hxold j (small j hj hjt) heq).elim
        · by_cases hjt : j = t
          · subst j
            rw [fold i (small i hi hit), ft] at heq
            exact (hxold i (small i hi hit) heq.symm).elim
          · rw [fold i (small i hi hit), fold j (small j hj hjt)] at heq
            exact F.inj i j (small i hi hit) (small j hj hjt) heq
      · intro i hi
        by_cases hit : i = t
        · subst i
          rw [ft]
          exact (mem_filter.mp hxC).2
        · rw [fold i (small i hi hit)]
          exact F.rich_mem i (small i hi hit)
      · intro i hi
        by_cases hit : i = t
        · subst i
          rwa [ft]
        · rw [fold i (small i hi hit)]
          exact F.avoid i (small i hi hit)
      · intro i hi hi0
        by_cases hit : i = t
        · subst i
          rw [fold (T.parent t) hp, ft]
          exact (G.mem_neighborFinset _ _).mp (mem_filter.mp hxC).1
        · have hpi : (T.parent i).val ≤ n := by
            have := T.parent_lt i hi0
            have := small i hi hit
            omega
          rw [fold (T.parent i) hpi, fold i (small i hi hit)]
          exact F.edge i (small i hi hit) hi0
  obtain ⟨F⟩ := hexists N le_rfl
  let f : T.graph.Copy G := {
    toHom := {
      toFun := F.map
      map_rel' := by
        intro i j hij
        rcases hij with ⟨hj, rfl⟩ | ⟨hi, rfl⟩
        · exact F.edge j (by omega) hj
        · exact (F.edge i (by omega) hi).symm }
    injective' := fun i j hij => F.inj i j (by omega) (by omega) hij }
  exact ⟨f, F.root, fun i => F.avoid i (by omega), fun i => F.rich_mem i (by omega)⟩

/-- Vertices of remaining depth zero, in particular all leaves of a uniform-
depth tree, land in the prescribed terminal set. -/
theorem embed_of_many_walks (Δ a : ℕ) (hΔ : ∀ w, G.degree w ≤ Δ)
    (hheight : T.height 0 = a + 1) (hv : v ∉ Z)
    (hM : Z.card + (N + 1) ≤ M)
    (hmany : (a + 1) * M * Δ ^ a < FWalk.countTo G Y (a + 1) v) :
    ∃ f : T.graph.Copy G, f 0 = v ∧ (∀ i, f i ∉ Z) ∧
      (∀ i, T.height i = 0 → f i ∈ Y) := by
  have hr : v ∈ rich G Y M (T.height 0) := by
    rw [hheight]
    exact FWalk.mem_rich_of_many Y M Δ hΔ a v hmany
  obtain ⟨f, hf, hZ, hr⟩ := T.embed_of_rich G Y Z M v hr hv hM
  refine ⟨f, hf, hZ, fun i hi => ?_⟩
  simpa [hi] using hr i

end OrderedTree
end Erdos571.Upper
