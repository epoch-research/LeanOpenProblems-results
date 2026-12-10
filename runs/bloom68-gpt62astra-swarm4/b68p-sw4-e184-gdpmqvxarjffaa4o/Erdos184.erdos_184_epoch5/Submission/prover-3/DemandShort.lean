import Submission.DemandBasic
import Submission.DempShortPieces

/-!
# Shortening an edge partition into paths

Choose globally distinct representatives for the full length-`L` blocks of
interior vertices. Cutting there gives short positive paths, introduces no new
edge incidences, and uses each vertex as a new endpoint at most twice.
-/

namespace Erdos184.Highmin
open SimpleGraph Finset
open scoped Classical

namespace Short.Cuts
variable {V : Type*} [Fintype V] {F : SimpleGraph V} {load L : ℕ} {q : PathFamily F load}
variable (C : Cuts q L)

private noncomputable def parts : Finset (Stroke F) :=
  univ.biUnion fun p : q.paths => univ.image (C.piece p)

private lemma mem_parts {r : Stroke F} : r ∈ C.parts ↔ ∃ p k, C.piece p k = r := by
  simp only [parts, mem_biUnion, mem_univ, mem_image, true_and]

private lemma parts_disj (r : Stroke F) (hr : r ∈ C.parts) (s : Stroke F) (hs : s ∈ C.parts)
    (hne : r ≠ s) : Disjoint r.edges s.edges := by
  obtain ⟨p,k,rfl⟩ := C.mem_parts.mp hr
  obtain ⟨u,j,rfl⟩ := C.mem_parts.mp hs
  by_cases h : p = u
  · subst u
    exact C.piece_disjoint p (fun h => hne (congrArg (C.piece p) h))
  · exact Disjoint.mono (C.piece_subset p k) (C.piece_subset u j)
      (q.disj p.val p.property u.val u.property (Subtype.coe_injective.ne h))

private lemma parts_cover : C.parts.biUnion Stroke.edges = F.edgeFinset := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨r, _, hr⟩ := mem_biUnion.mp he
    exact r.edges_subset hr
  · intro e he
    rw [← q.cover] at he
    obtain ⟨p,hp,he⟩ := mem_biUnion.mp he
    obtain ⟨k,hk⟩ := C.exists_piece ⟨p,hp⟩ he
    exact mem_biUnion.mpr ⟨_, C.mem_parts.mpr ⟨_, k, rfl⟩, hk⟩

/-- Each old endpoint accounts for just its adjacent end piece. Each new
endpoint accounts for the two pieces adjacent to its unique cut. -/
private lemma parts_endLoad (x : V) : (C.parts.filter (fun r => x ∈ r.ends)).card ≤ load + 2 := by
  classical
  let P := univ.filter (fun p : q.paths => x ∈ p.val.ends)
  let B := univ.filter (fun b : Block q L => b.1.val.walk.getVert (C.idx b) = x)
  have hP : P.card ≤ load := by
    refine le_trans ?_ (q.endLoad x)
    apply card_le_card_of_injOn (fun p : q.paths => p.val)
    · intro p hp
      exact mem_filter.mpr ⟨p.property, (mem_filter.mp hp).2⟩
    · exact Subtype.coe_injective.injOn
  have hB : B.card ≤ 1 := card_le_one_iff.mpr fun ha hb =>
    C.inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  let outer (p : q.paths) := if x = p.val.s then C.piece p 0 else C.piece p (Fin.last _)
  let before (b : Block q L) := C.piece b.1 b.2.castSucc
  let after (b : Block q L) := C.piece b.1 b.2.succ
  have subset : C.parts.filter (fun r => x ∈ r.ends) ⊆ P.image outer ∪ (B.image before ∪ B.image after) := by
    intro r hr
    obtain ⟨hm, hx⟩ := mem_filter.mp hr
    obtain ⟨p,k,rfl⟩ := C.mem_parts.mp hm
    simp only [Stroke.ends, mem_insert, mem_singleton] at hx
    simp only [mem_union]
    rcases hx with hx | hx
    · cases k using Fin.cases with
      | zero =>
        rw [C.piece_start_first] at hx
        exact Or.inl (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hx ▸ p.val.s_mem_ends⟩,
          if_pos hx⟩)
      | succ j =>
        rw [C.piece_start_succ] at hx
        exact Or.inr (Or.inr (mem_image.mpr ⟨⟨p,j⟩, mem_filter.mpr ⟨mem_univ _, hx.symm⟩, rfl⟩))
    · cases k using Fin.lastCases with
      | last =>
        rw [C.piece_stop_last] at hx
        have hn : x ≠ p.val.s := hx ▸ p.val.ne.symm
        exact Or.inl (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hx ▸ p.val.t_mem_ends⟩,
          if_neg hn⟩)
      | cast j =>
        rw [C.piece_stop_castSucc] at hx
        exact Or.inr (Or.inl (mem_image.mpr ⟨⟨p,j⟩, mem_filter.mpr ⟨mem_univ _, hx.symm⟩, rfl⟩))
  calc
    _ ≤ _ := card_le_card subset
    _ ≤ (P.image outer).card + (B.image before ∪ B.image after).card := card_union_le ..
    _ ≤ P.card + ((B.image before).card + (B.image after).card) :=
      Nat.add_le_add card_image_le (card_union_le ..)
    _ ≤ P.card + (B.card + B.card) := Nat.add_le_add_left (Nat.add_le_add card_image_le card_image_le) _
    _ ≤ load + 2 := by omega

end Short.Cuts

/-- An edge partition into paths can be shortened at the cost of two extra
endpoints per vertex, provided the block size bounds the maximum degree. -/
theorem short_family {V : Type*} [Fintype V] {F : SimpleGraph V} {d L load : ℕ}
    (hL : 0 < L) (hd : d ≤ L) (hΔ : ∀ v, F.degree v ≤ d) (q : PathFamily F load) :
    ∃ r : PathFamily F (load+2), ∀ p ∈ r.paths, p.walk.length ≤ 2*L+2 := by
  classical
  obtain ⟨C⟩ := Short.exists_cuts q hL fun v => (hΔ v).trans hd
  refine ⟨⟨C.parts, C.parts_disj, C.parts_cover, C.parts_endLoad⟩, ?_⟩
  intro p hp
  obtain ⟨u, k, rfl⟩ := C.mem_parts.mp hp
  exact (C.piece_length u hL k).trans (by omega)

end Erdos184.Highmin
