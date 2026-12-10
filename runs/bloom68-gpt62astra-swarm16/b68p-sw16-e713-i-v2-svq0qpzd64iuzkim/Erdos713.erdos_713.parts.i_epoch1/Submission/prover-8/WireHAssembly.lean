import Submission.WireAssembly

/-! # The terminal detour and the six intact wires

The terminal four-slot route ends at a *fixed* star. Its last `Z` link is replaced
by a path through two reserved vertices. We first choose its length-3998 prefix,
then reserve all its ordinary labels before asking for any of the six long routes.
-/

namespace Erdos713.WireAssembly

open WireGraph WireRouteConcat
open scoped Sym2 Classical

variable {W : Type*} {G : SimpleGraph W}

abbrev term := Fin.last 6
abbrev Anchor := Ep ⊕ (Pos ⊕ Bool)

/-- The eighteen endpoint labels. -/
def ep (q : Anchor ↪ W) : Ep ↪ W := Function.Embedding.inl.trans q

/-- The last internal star of the terminal wire, kept in the geometric chart. -/
def tip (q : Anchor ↪ W) : St W := fun s => q (.inr (.inl s))

/-- The two new vertices of the terminal detour (`false` first). -/
def extra (q : Anchor ↪ W) (b : Bool) : W := q (.inr (.inr b))

private theorem sub_inj (q : Ep ↪ W) (b : Bool) (j : Fin 7) : Function.Injective (sub q b j) := by
  intro s t h
  exact Option.map_injective (Option.map_injective (selector j).injective)
    (congrArg Prod.snd (q.injective h))

private theorem tip_inj (q : Anchor ↪ W) : Function.Injective (tip q) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (q.injective h))

theorem card_anchor : Fintype.card Anchor = 25 := by
  simp only [Anchor, WireDetourRoles.card_Ep, Fintype.card_sum, Fintype.card_bool,
    WireDetourRoles.card_slot3]

/-- Only fifteen external ordinary labels need to be forbidden in the terminal
prefix: its ten boundary labels cannot occur internally by route injectivity. -/
theorem terminal_prefix (q : Anchor ↪ W)
    (h : Private (Step G) (numInternal term) 15 (sub (ep q) false term) (tip q)) :
    ∃ R : Route (Step G) (numInternal term) (sub (ep q) false term) (tip q),
      R.Avoids (labels (q : Anchor → W)) := by
  classical
  let a := sub (ep q) false term
  let c := tip q
  let F := labels (q : Anchor → W)
  have ha := sub_inj (ep q) false term
  have hc := tip_inj q
  have sep : Disjoint (labels a) (labels c) := by
    refine Finset.disjoint_left.mpr fun z hz hw => ?_
    obtain ⟨s,rfl⟩ := mem_labels.mp hz
    obtain ⟨t,e⟩ := mem_labels.mp hw
    exact Sum.inr_ne_inl (q.injective e)
  have count {U : Type} [Fintype U] (f : U → W) (i : Function.Injective f) :
      (labels f).card = Fintype.card U := by
    change (Finset.univ.image f).card = _
    rw [Finset.card_image_of_injective _ i, Finset.card_univ]
  have ca : (ends a c).card = 10 := by
    change (labels a ∪ labels c).card = 10
    rw [Finset.card_union_of_disjoint sep, count a ha, count c hc, WireDetourRoles.card_slot3]
  have incl : ends a c ⊆ F := by
    intro z hz
    rcases mem_ends.mp hz with hz | hz <;> obtain ⟨s,rfl⟩ := mem_labels.mp hz
    · exact label_mem q (.inl (false, slot term s))
    · exact label_mem q (.inr (.inl s))
  have cardB : (F \ ends a c).card ≤ 15 := by
    rw [Finset.card_sdiff_of_subset incl, ca, show F.card = 25 from
      (count q q.injective).trans card_anchor]
  obtain ⟨R, hR⟩ := h.pick cardB (by simp)
  refine ⟨R, fun i hi hm s hz => hR i hi hm s ?_⟩
  exact Finset.mem_sdiff.mpr ⟨hz, R.internal_not_mem_ends i hi hm s⟩

namespace Term

/-- Restrict the prefix to its positive-index layers; the final one is the tip star. -/
def layer {q : Anchor ↪ W} (R : Route (Step G) (numInternal term) (sub (ep q) false term) (tip q))
    (p : D term) : W := R.state p.1.succ p.2

variable {q : Anchor ↪ W} (R : Route (Step G) (numInternal term) (sub (ep q) false term) (tip q))

@[simp] theorem last (s : Pos) : layer R (Fin.last (span term),s) = tip q s := by
  simp only [layer, Fin.succ_last, R.last]

theorem spoke (i : Fin (numInternal term)) : Spokes G (fun s => layer R (i,s)) := (R.step i).2.1

theorem enter (a : Leaf) : G.Adj (sub (ep q) false term (some a)) (layer R (0,some a)) := by
  change G.Adj _ (R.state (0 : Fin (numInternal term)).succ (some a))
  simpa only [Fin.castSucc_zero, R.first] using (R.step 0).2.2 a

theorem next (i : Fin (span term)) (a : Leaf) :
    G.Adj (layer R (i.castSucc,some a)) (layer R (i.succ,some a)) := (R.step i.succ).2.2 a

/-- Any positive layer point coinciding with a reserved anchor must coincide
with a slot of the tip star, in the final layer. -/
theorem eq_anchor (hr : R.Avoids (labels (q : Anchor → W))) (i : Fin (numInternal term)) (s : Pos)
    {a : Anchor} (he : layer R (i,s) = q a) : a = .inr (.inl s) := by
  by_cases hlast : i.succ = Fin.last (numInternal term)
  · change R.state i.succ s = q a at he
    rw [hlast, R.last] at he
    exact (q.injective he).symm
  · exact False.elim <| hr i.succ (Nat.succ_pos _) (by
      by_contra! hh
      exact hlast (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.succ.isLt) hh))) s
      (show layer R (i,s) ∈ labels (q : Anchor → W) from he.symm ▸ label_mem _ a)

/-- The two full boundary stars, the whole terminal interior (including the tip),
and both new detour labels now form one genuinely injective assignment. -/
def fixed (hr : R.Avoids (labels (q : Anchor → W))) : WireDetourRoles.PPlus ↪ W where
  toFun := Sum.elim (ep q) (Sum.elim (layer R) (extra q))
  inj' := by
    have hi : Function.Injective (layer R) := by
      rintro ⟨i,s⟩ ⟨j,t⟩ e
      obtain ⟨h,h'⟩ := R.eq_coords e
      exact Prod.ext (Fin.succ_inj.mp h) h'
    have ih : Function.Injective (extra q) := fun a b h => Sum.inr.inj (Sum.inr.inj (q.injective h))
    refine (ep q).injective.sumElim (hi.sumElim ih ?_) ?_
    · rintro ⟨i,s⟩ b h
      exact Sum.inr_ne_inl (Sum.inr.inj (eq_anchor R hr i s h))
    · rintro e (⟨i,s⟩ | b) h
      · exact Sum.inl_ne_inr (eq_anchor R hr i s h.symm)
      · exact Sum.inl_ne_inr (q.injective h)

end Term

/-- Ordinary three-spoke terminal matching and the true three-edge replacement.
No direct link is asked for on the `Z` slot. -/
structure Tail (G : SimpleGraph W) (q : Anchor ↪ W) : Prop where
  link : ∀ a : Leaf, a ≠ some 2 → G.Adj (tip q (some a)) (sub (ep q) true term (some a))
  first : G.Adj (tip q (some (some 2))) (extra q false)
  middle : G.Adj (extra q false) (extra q true)
  last : G.Adj (extra q true) (sub (ep q) true term (some (some 2)))

/-- Build an injective ordinary copy of the *detoured* graph, fixing the eighteen
endpoint labels, both detour vertices, and the tip star. Long routes must be private;
the terminal prefix need only avoid the fifteen remaining original labels. -/
theorem copyH_of_private (q : Anchor ↪ W) (sp : EndSpokes G (ep q))
    (h : ∀ j : Fin 6, Private (Step G) (span j.castSucc + 2) 239840010
      (sub (ep q) false j.castSucc) (sub (ep q) true j.castSucc))
    (pref : Private (Step G) (numInternal term) 15 (sub (ep q) false term) (tip q))
    (tail : Tail G q) : Nonempty (H.Copy G) := by
  obtain ⟨R, avoid⟩ := terminal_prefix q pref
  obtain ⟨F, he, hw⟩ := WireGlue.exists_glue (D := fun j : Fin 6 => D j.castSucc) (Term.fixed R avoid)
    (fun j f => Wing G (span j.castSucc) (sub (ep q) false j.castSucc) (sub (ep q) true j.castSucc) f)
    (fun j B hB => private_wing (h j) B (WireDetourRoles.budget_detour ▸ hB))
  let full : HV ↪ W := WireDetourRoles.roleEquiv.toEmbedding.trans F
  let old : V ↪ W := Function.Embedding.inl.trans full
  have hold (b s) : old (endpoint b s) = ep q (b,s) := he (.inl (b,s))
  have hsec (j : Fin 6) (i s) : old (inner j.castSucc i s) = F (.inr ⟨j, i, s⟩) :=
    congrArg F (WireDetourRoles.roleEquiv_long j i s)
  have htr (i s) : old (inner term i s) = Term.layer R (i,s) :=
    ((congrArg F (WireDetourRoles.roleEquiv_terminal i s))).trans (he (.inr (.inl (i,s))))
  have hnew (b) : full (.inr b) = extra q b := he (.inr (.inr b))
  have hflag {u v} (adj : Named u v) (ne : s(u,v) ≠ e) : G.Adj (old u) (old v) := by
    cases adj with
    | endSpoke b a => rw [hold, hold]; exact sp b a
    | inSpoke j i a =>
      obtain ⟨j,rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · rw [hsec,hsec]; exact (hw j).spoke i a
      · rw [htr,htr]; exact Term.spoke R i a
    | enter j a =>
      rw [hold]
      obtain ⟨j,rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · rw [hsec]; exact (hw j).enter a
      · rw [htr]; exact Term.enter R a
    | next j i a =>
      obtain ⟨j,rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · rw [hsec,hsec]; exact (hw j).next i a
      · rw [htr,htr]; exact Term.next R i a
    | exit j a =>
      rw [hold]
      obtain ⟨j,rfl⟩ | rfl := j.eq_castSucc_or_eq_last
      · rw [hsec]; exact (hw j).exit a
      · rw [htr,Term.last]; exact tail.link a (fun ha => ne (by subst a; rfl))
  let f := copyDel old hflag
  have fresh (b v) : f v ≠ extra q b := by
    rw [← hnew]
    exact full.injective.ne Sum.inl_ne_inr
  refine ⟨copyH f (extra q false) (extra q true) (fresh false) (fresh true) ?_ tail.middle ?_⟩
  · change G.Adj (old (inner term (Fin.last (span term)) (some (some 2)))) _
    rw [htr,Term.last]; exact tail.first
  · change G.Adj _ (old (endpoint true (some (track term (some 2)))))
    rw [hold]; exact tail.last

end Erdos713.WireAssembly
