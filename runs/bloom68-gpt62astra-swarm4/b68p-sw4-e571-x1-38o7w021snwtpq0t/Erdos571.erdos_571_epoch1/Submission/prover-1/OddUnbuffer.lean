import Submission.OddAcquire

/-!
# Turning a buffered odd move into a pair

The forward tips of a buffer are the parents for an exact star. Protect the
*entire* buffer before asking for that star, then thin the buffer by the
injection the star returns. The temporary hub is not used as the true left
tooth and need not be fresh for the old taboo.
-/

namespace Erdos571.OddAcquire
open Filter Finset Function SimpleGraph OddStep OddSpine
noncomputable section

variable {V : Type*} {H K G : SimpleGraph V} {S W W' : Finset V}
variable {j amp r q t M M₁ M₂ cap : ℕ}

/-- Old taboo, temporary hub, buffer labels, and all positive trail positions
at the buffer's output width (before any exact-star thinning). -/
def unbufferCap (cap M q r : ℕ) : ℕ :=
  cap + 1 + ((M+1 + q) + M * (2+q) * r)

private theorem flipRich {x y : V} (h : SP.Rich G j amp x y) : SP.Rich G j amp y x := by
  intro D hd
  obtain ⟨p, hx, hy, safe⟩ := h D hd
  let rev : SP.Path G j := ⟨Fin.revPerm.toEmbedding.trans p.val, fun i => by
    change G.Adj (p.val i.castSucc.rev) (p.val i.succ.rev)
    simpa only [Fin.rev_castSucc, Fin.rev_succ] using (p.prop i.rev).symm⟩
  refine ⟨rev, ?_, ?_, ?_⟩
  · change p.val (0 : Fin (j+1)).rev = y; rw [Fin.rev_zero]; exact hy
  · change p.val (Fin.last j).rev = x; rw [Fin.rev_last]; exact hx
  · intro i hi hj; apply safe i.rev <;> simp only [Fin.val_rev] <;> omega

/-- Install the true left star. The right star and all routes are reindexed,
but the shared tooth and naked leaves keep their original buffer labels. -/
private def attachStar {parent : Fin M → V} (sub : K ≤ G)
    (B : Buffer K S W parent (SP.Rich K j amp) r q) (ι : Fin t ↪ Fin M)
    (old : W ⊆ W') (lab_mem : ∀ x, B.lab x ∈ W')
    (trail_mem : ∀ e i, 0 < i.val → (B.trails.path e).val i ∈ W')
    (L : FreshStar G S W' (fun i => (B.trails.path (ι i, .inr (.inl ()))).finish)
      (SP.Rich G j amp)) : Pair G S W (fun i => parent (ι i)) (SP.Rich G j amp) r q := by
  -- Regroup the right labels and the leaves (from B), apart from the left labels (from L).
  let regroup : Place t q ↪ (Fin (M+1) ⊕ Fin q) ⊕ Fin (t+1) :=
    ((thinStar ι).sumMap (Equiv.sumComm _ _).toEmbedding).trans (Equiv.sumAssoc _ _ _).symm.toEmbedding
  let both : ((Fin (M+1) ⊕ Fin q) ⊕ Fin (t+1)) ↪ V := ⟨Sum.elim B.lab L.lab,
    B.lab.injective.sumElim L.lab.injective (fun x y eq => L.fresh y (eq ▸ lab_mem x))⟩
  let lab := regroup.trans both
  let keep : Fin t × Arm q ↪ Fin M × Arm q := ι.prodMap (.refl _)
  let T : Trails G r W lab (fun z : Fin t × Arm q => lab (rRep z.1)) := {
    path z := ⟨(B.trails.path (keep z)).val, fun i => sub ((B.trails.path (keep z)).prop i)⟩
    start z := B.trails.start (keep z)
    fresh z := B.trails.fresh (keep z)
    off := by
      rintro z i hi (k | k | a)
      · exact B.trails.off (keep z) i hi (.inl (thinStar ι k))
      · exact fun eq => L.fresh k (eq ▸ trail_mem (keep z) i hi)
      · exact B.trails.off (keep z) i hi (.inr a)
    sep := fun {z z'} ne => B.trails.sep (keep.injective.ne ne) }
  refine { lab := lab, fresh := ?_, right := fun i => sub (B.right (ι i)),
           left := L.left, phase := L.phase, trails := T, red := ?_ }
  · rintro (k | k | a)
    · exact B.fresh (.inl (thinStar ι k))
    · exact fun h => L.fresh k (old h)
    · exact B.fresh (.inr a)
  · rintro ⟨i, ⟨⟩ | ⟨⟩ | a⟩
    · exact rich_mono sub le_rfl _ _ (B.red_parent (ι i))
    · exact flipRich (L.red i)
    · exact rich_mono sub le_rfl _ _ (B.red_leaf (ι i) a)

/-- Finite composition: a buffer output in `K` makes the input star in `K`
for an exact move into `G`. Richness of the buffer's promises is only needed in `K`. -/
theorem oracle_pair_of_buffer (hr : 0 < r) (sub : K ≤ G)
    (exactStar : Oracle .exactStar K G S (SP.Rich G j amp) r q M₁ t (unbufferCap cap M₁ q r))
    (buffer : Oracle .buffer H K S (SP.Rich K j amp) r q M₂ M₁ cap) :
    Oracle .pair H G S (SP.Rich G j amp) r q M₂ t cap := by
  classical
  intro w p hp hs W hc hw hm
  obtain ⟨κ, ⟨B⟩⟩ := buffer w p hp hs W hc hw hm
  let slots := pack B.lab B.trails
  let W' := insert B.hub W ∪ univ.map slots
  have old : W ⊆ W' := fun _ h => mem_union_left _ (mem_insert_of_mem h)
  have hub_mem : B.hub ∈ W' := mem_union_left _ (mem_insert_self ..)
  have slot_mem (z) : slots z ∈ W' := mem_union_right _ (mem_map.mpr ⟨z, mem_univ _, rfl⟩)
  have lab_mem (x) : B.lab x ∈ W' := slot_mem (.inl x)
  have trail_mem (e) (i : Fin (r+1)) (hi : 0 < i.val) : (B.trails.path e).val i ∈ W' := by
    cases i using Fin.cases with
    | zero => exact (Nat.not_lt_zero _ hi).elim
    | succ a => exact slot_mem (.inr (e, a))
  have cost : W'.card ≤ unbufferCap cap M₁ q r := calc
    _ ≤ (insert B.hub W).card + (univ.map slots).card := card_union_le ..
    _ ≤ (cap + 1) + (univ.map slots).card := by
      exact Nat.add_le_add_right ((card_insert_le ..).trans (Nat.add_le_add_right hc 1)) _
    _ = _ := by
      simp only [card_map, card_univ, Arm, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_unit, unbufferCap]
      ring
  -- Positive length makes every forward tip a separated positive coordinate.
  let tips : Fin M₁ ↪ V := ⟨fun i => (B.trails.path (i, .inr (.inl ()))).finish, by
    intro i k h
    by_contra ne
    have diff : (i, (.inr (.inl ()) : Arm q)) ≠ (k, .inr (.inl ())) :=
      fun eq => ne (congrArg Prod.fst eq)
    exact B.trails.sep diff (Fin.last r) (Fin.last r) hr hr h⟩
  obtain ⟨ι, ⟨L⟩⟩ := exactStar B.hub tips B.hub_adj B.phase W' cost hub_mem
    (fun i => trail_mem (i, .inr (.inl ())) (Fin.last r) hr)
  exact ⟨ι.trans κ, ⟨attachStar sub B ι old lab_mem trail_mem L⟩⟩

/-- Acquire the true pair in the original graph. Request the two widths and
refinements backwards, before fixing either the amplitude or the taboo cap. -/
theorem acquires_pair_of_buffer {S : HostSeq} {b : Bool} {j r q : ℕ} (hr : 0 < r)
    (exactStar : Acquires .exactStar S b j r q)
    (buffer : ∀ F : S.Ref, Acquires .buffer F.out b j r q) : Acquires .pair S b j r q := by
  intro t ht
  obtain ⟨F₁, M₁, hM₁, star⟩ := exactStar t ht
  obtain ⟨F₂, M₂, hM₂, buf⟩ := buffer F₁ M₁ hM₁
  refine ⟨F₁.comp F₂, M₂, hM₂, ?_⟩
  intro amp cap
  filter_upwards [F₂.val.eventually_index (star amp (unbufferCap cap M₁ q r)), buf amp cap]
    with i hs hb
  exact oracle_pair_of_buffer hr (F₁.val.le (F₂.val.index i)) hs hb

end
end Erdos571.OddAcquire
