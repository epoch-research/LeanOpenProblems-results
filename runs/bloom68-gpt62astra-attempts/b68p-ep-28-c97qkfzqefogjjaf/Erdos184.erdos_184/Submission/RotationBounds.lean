import Submission.RotationPaths

/-! # Bounding the neighborhood of the attainable ends -/

namespace EG.Rotation

variable {V : Type*}

/-- Successor and predecessor on a simple path, extended to total functions.
Only their values on actual consecutive pairs are prescribed. -/
private theorem neighbor_maps {l : List V} (hn : l.Nodup) :
    ∃ f g : V → V, l.IsChain (fun x y => f x = y ∧ g y = x) := by
  classical
  induction l with
  | nil => exact ⟨id, id, .nil⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨id, id, .singleton _⟩
    | cons b l =>
      obtain ⟨ha, hn'⟩ := List.nodup_cons.mp hn
      have hb := (List.nodup_cons.mp hn').1
      obtain ⟨f, g, hfg⟩ := ih hn'
      refine ⟨fun x => if x = a then b else f x, fun y => if y = b then a else g y,
        .cons_cons (by simp) ?_⟩
      refine hfg.imp_of_mem_tail_imp (fun x y hx hy hxy => ?_)
      have hxa : x ≠ a := fun he => ha (he ▸ hx)
      have hyb : y ≠ b := fun he => hb (he ▸ hy)
      simpa [hxa, hyb] using hxy

variable [DecidableEq V] {U : Finset V} {E : ES V} {p : List V} {v : V}

theorem neighborhood_bound (hp : Longest U E p v) (hG : Good U E) :
    (ends E p v ∪ (ends E p v).biUnion (nb U E)).card ≤ 3 * (ends E p v).card := by
  classical
  obtain ⟨f, g, hfg⟩ := neighbor_maps hp.path.nodup
  let A := ends E p v
  let B := A ∪ (A.image f ∪ A.image g)
  have incl : A ⊆ B := Finset.subset_union_left
  have hc : (p ++ [v]).IsChain (Controlled A B) := by
    refine hfg.imp (fun x y hxy => ⟨fun hx => ?_, fun hy => ?_⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, hxy.1⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, hxy.2⟩))
  have neigh {x y : V} (hy : y ∈ A) (e : Adj E y x) : x ∈ B := by
    obtain ⟨q, hq⟩ := mem_ends.mp hy
    have hcont := hq.controlled incl hc
    obtain ⟨l, t, rfl⟩ := List.append_of_mem ((hq.longest hp).mem_init hG e)
    cases t with
    | nil =>
      -- The old end itself is next to `x`.
      have hxy := List.isChain_iff_forall_rel_of_append_cons_cons.mp hcont
        (show (l ++ [x]) ++ [y] = l ++ x :: y :: [] by simp)
      exact hxy.2 hy
    | cons z t =>
      -- Rotating at `x` makes its path neighbor `z` an end.
      have hxz := List.isChain_iff_forall_rel_of_append_cons_cons.mp hcont
        (show (l ++ x :: z :: t) ++ [y] = l ++ x :: z :: (t ++ [y]) by simp)
      exact hxz.2 (hq.turn (adj_symm e)).end_mem
  have hsub : A ∪ A.biUnion (nb U E) ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hin | hn
    · exact incl hin
    · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hn
      exact neigh hy (Finset.mem_filter.mp hxy).2
  calc
    _ ≤ B.card := Finset.card_le_card hsub
    _ ≤ A.card + ((A.image f).card + (A.image g).card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ _ := by
      have hf := Finset.card_image_le (s := A) (f := f)
      have hg := Finset.card_image_le (s := A) (f := g)
      change A.card + ((A.image f).card + (A.image g).card) ≤ 3 * A.card
      omega

end EG.Rotation
