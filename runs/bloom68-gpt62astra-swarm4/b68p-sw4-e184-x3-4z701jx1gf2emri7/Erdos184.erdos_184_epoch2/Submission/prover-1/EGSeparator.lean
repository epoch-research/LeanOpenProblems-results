import Submission.EGExtractDefs
import Submission.EGSepComponents

/-!
# A small separator for graphs without long cycles

A DFS descent keeps a connected domain whose neighbors outside it are on its ancestor
path. At the first frame with no large child, take a union of small children. The
only possible additional bag vertices are the current root and its nearest `k` ancestors.
-/

namespace Erdos184.EG

variable {V : Type*}

namespace Separator

private abbrev Goal (E : Edges V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ A X : Finset V, A ⊆ S ∧ A.Nonempty ∧ A.card ≤ 2 * k ∧ A ⊆ X ∧ X ⊆ S ∧
    (∀ x ∈ A, ∀ y : V, Adj E x y → y ∈ X) ∧ X.card ≤ 4 * k ∧ X.card ≤ 3 * A.card

/-- The `v :: p` path runs from the current root toward the initial root. -/
private structure Frame (E : Edges V) (S C : Finset V) (v : V) (p : List V) : Prop where
  sub : C ⊆ S
  joined : Joined E C
  root_mem : v ∈ C
  nodup : p.Nodup
  chain : (v :: p).IsChain (Adj E)
  outside : ∀ z ∈ p, z ∉ C
  boundary : ∀ x ∈ C, ∀ y : V, Adj E x y → y ∈ C ∨ y ∈ p

private theorem enlarged_boundary [DecidableEq V] {E : Edges V} {S C D : Finset V} {v : V}
    {p : List V} (f : Frame E S C v p) (hs : D ⊆ C.erase v) (hcl : ClosedIn E (C.erase v) D) :
    ∀ x ∈ D, ∀ y : V, Adj E x y → y ∈ D ∨ y ∈ v :: p := by
  intro x hx y hxy
  obtain hy | hy := f.boundary x (Finset.mem_erase.mp (hs hx)).2 y hxy
  · by_cases hyv : y = v
    · exact .inr (List.mem_cons.mpr (.inl hyv))
    · exact .inl (hcl x hx y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy)
  · exact .inr (List.mem_cons_of_mem v hy)

private theorem child_frame [DecidableEq V] {E : Edges V} {S C D : Finset V} {v w : V}
    {p : List V} (f : Frame E S C v p) (hs : D ⊆ C.erase v) (hcl : ClosedIn E (C.erase v) D)
    (hj : Joined E D) (hw : w ∈ D) (hwv : Adj E w v) : Frame E S D w (v :: p) := by
  have hDC := hs.trans (Finset.erase_subset v C)
  refine ⟨hDC.trans f.sub, hj, hw, ?_, .cons_cons hwv f.chain, ?_, enlarged_boundary f hs hcl⟩
  · exact f.nodup.cons (fun hvp ↦ f.outside v hvp f.root_mem)
  · intro z hz hzD
    rcases List.mem_cons.mp hz with rfl | hzp
    · exact (Finset.mem_erase.mp (hs hzD)).1 rfl
    · exact f.outside z hzp (hDC hzD)

/-- Finish a descent using a union of children of total size between `k` and `2*k`. -/
private theorem finish_group [DecidableEq V] {E : Edges V} {S C A : Finset V} {v : V}
    {p : List V} {k : ℕ} (hs : Supported E S) (hk : 2 ≤ k) (hshort : Short E k)
    (f : Frame E S C v p) (hA : A ⊆ C.erase v) (hlo : k ≤ A.card) (hhi : A.card ≤ 2 * k)
    (hcl : ClosedIn E (C.erase v) A) : Goal E S k := by
  let B := insert v (p.take k).toFinset
  let X := (A ∪ B) ∩ S
  have hAC := hA.trans (Finset.erase_subset v C)
  have hAS := hAC.trans f.sub
  have hB : B.card ≤ k + 1 := by
    have ht := (p.take k).toFinset_card_le
    rw [List.length_take] at ht
    have hi := Finset.card_insert_le v (p.take k).toFinset
    dsimp [B]
    omega
  have hsize : X.card ≤ A.card + B.card :=
    (Finset.card_le_card (show X ⊆ A ∪ B from Finset.inter_subset_left)).trans
      (Finset.card_union_le A B)
  refine ⟨A, X, hAS, Finset.card_pos.mp (by omega), hhi,
    Finset.subset_inter Finset.subset_union_left hAS, Finset.inter_subset_right, ?_, by omega, by omega⟩
  intro x hx y hxy
  apply Finset.mem_inter.mpr
  refine ⟨?_, hs _ hxy y (Sym2.mem_mk_right x y)⟩
  apply Finset.mem_union.mpr
  obtain hy | hy := enlarged_boundary f hA hcl x hx y hxy
  · exact .inl hy
  · rcases List.mem_cons.mp hy with rfl | hyp
    · exact .inr (Finset.mem_insert_self ..)
    · have hyk := neighbor_mem_take hk hshort f.joined f.root_mem (hAC hx) hxy hyp
          f.nodup f.chain f.outside
      exact .inr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hyk))

/-- Strict descent on the current domain. No global spanning tree is required. -/
private theorem peel_large {E : Edges V} {S : Finset V} {k : ℕ} (hloop : Loopless E)
    (hs : Supported E S) (hk : 2 ≤ k) (hshort : Short E k) (C : Finset V) :
    ∀ (v : V) (p : List V), Frame E S C v p → k < C.card → Goal E S k := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro v p f hbig
    let T := C.erase v
    by_cases hchild : ∃ z ∈ T, k < (component hloop T z).card
    · obtain ⟨z, hz, hlarge⟩ := hchild
      have hzD := mem_component_self hloop hz
      have hDT := component_subset hloop T z
      have hcl := component_closed hloop T z
      obtain ⟨w, hw, hwv⟩ := child_touches f.joined f.root_mem ⟨z, hzD⟩ hDT hcl
      have hlt := Finset.ssubset_of_subset_of_ssubset hDT (Finset.erase_ssubset f.root_mem)
      exact ih _ hlt w (v :: p) (child_frame f hDT hcl (component_joined hloop T z) hw hwv) hlarge
    · have hsmall : ∀ z ∈ T, (component hloop T z).card ≤ k := by
        intro z hz
        exact le_of_not_gt fun h ↦ hchild ⟨z, hz, h⟩
      have hT : k ≤ T.card := by
        dsimp [T]
        rw [Finset.card_erase_of_mem f.root_mem]
        omega
      obtain ⟨A, hA, hlo, hhi, hcl⟩ := select_small_components hloop hT hsmall
      exact finish_group hs hk hshort f hA hlo hhi hcl

end Separator

/-- Peel a nonempty set `A` with all its neighbors accounted for by a single small bag `X`.
The second bag bound charges the bag to the vertices that will be removed. -/
theorem exists_separator [Fintype V] (E : Edges V) (S : Finset V) (k : ℕ)
    (hloop : Loopless E) (hs : Supported E S) (hk : 2 ≤ k) (hshort : Short E k)
    (hS : S.Nonempty) :
    ∃ A X : Finset V, A ⊆ S ∧ A.Nonempty ∧ A.card ≤ 2 * k ∧ A ⊆ X ∧ X ⊆ S ∧
      (∀ x ∈ A, ∀ y : V, s(x, y) ∈ E → y ∈ X) ∧ X.card ≤ 4 * k ∧ X.card ≤ 3 * A.card := by
  classical
  obtain ⟨v, hv⟩ := hS
  let C := Separator.component hloop S v
  have hvC : v ∈ C := Separator.mem_component_self hloop hv
  have hsub : C ⊆ S := Separator.component_subset hloop S v
  have hclosed : ∀ x ∈ C, ∀ y : V, Separator.Adj E x y → y ∈ C := by
    intro x hx y hxy
    exact Separator.component_closed hloop S v x hx y (hs _ hxy y (Sym2.mem_mk_right x y)) hxy
  by_cases hsmall : C.card ≤ k
  · exact ⟨C, C, hsub, ⟨v, hvC⟩, by omega, Finset.Subset.rfl, hsub, hclosed, by omega, by omega⟩
  · have f : Separator.Frame E S C v [] :=
      ⟨hsub, Separator.component_joined hloop S v, hvC, .nil, .singleton _, by simp,
        fun x hx y hxy ↦ .inl (hclosed x hx y hxy)⟩
    exact Separator.peel_large hloop hs hk hshort C v [] f (lt_of_not_ge hsmall)

end Erdos184.EG
