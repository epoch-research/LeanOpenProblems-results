import Submission.D713CompleteChoose

/-! Complete a bare site to the full split gadget. The threshold is fixed by
the role sets of the gadget, independently of the graph or deck. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack
open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Complete

/-- A single forbidden name can spoil at most one nonzero page index, even
when both sides of each page are tested. Discard that page, or any one if
there is no hit. -/
private theorem trim {W : Type} (f : Role → W) (hf : Injective f) (z : W) :
    ∃ e : Gadget.Page len ↪ Fin pages, ∀ p b, f (entry b (e p).succ) ≠ z := by
  have cut : ∃ d : Fin pages, ∀ i : Fin pages, i ≠ d → ∀ b, f (entry b i.succ) ≠ z := by
    by_cases h : ∃ (i : Fin pages) (b : Bool), f (entry b i.succ) = z
    · obtain ⟨d,c,hd⟩ := h
      refine ⟨d,fun i ne b hit ↦ ne ?_⟩
      let index : Role → Fin (pages+1) := Sum.elim id id
      have idx (b : Bool) (j : Fin (pages+1)) : index (entry b j) = j := by cases b <;> rfl
      have eqn := congrArg index (hf (hit.trans hd.symm))
      rw [idx,idx] at eqn
      exact Fin.succ_injective _ eqn
    · exact ⟨⟨0,by decide⟩,fun i _ b hit ↦ h ⟨i,b,hit⟩⟩
  obtain ⟨d,hd⟩ := cut
  let keep := (univ : Finset (Fin pages)).erase d
  have size : Fintype.card (Gadget.Page len) = Fintype.card keep := by
    rw [Gadget.card_page, Fintype.card_coe, card_erase_of_mem (mem_univ d), card_univ, Fintype.card_fin]
    rfl
  let e : Gadget.Page len ≃ ↥keep := Fintype.equivOfCardEq size
  exact ⟨e.toEmbedding.trans (Embedding.subtype _),fun p ↦ hd _ (mem_erase.mp (e p).property).1⟩

/-- The three kinds of new vertex at one root. -/
private inductive Fresh where
  | mate
  | near (p : Gadget.Page len)
  | far (p : Gadget.Page len)

private def localRole (b : Bool) (ix : Gadget.Page len ↪ Fin pages) : Fresh → Role
  | .mate => entry (!b) 0
  | .near p => entry (!b) (ix p).succ
  | .far p => entry b (ix p).succ

private theorem localRole_inj (b : Bool) (ix : Gadget.Page len ↪ Fin pages) :
    Injective (localRole b ix) := by
  intro a c h; cases b <;> cases a <;> cases c <;> simp_all [localRole,entry]
  all_goals exact Fin.succ_ne_zero _ h.symm

private theorem localRole_ne_root (b : Bool) (ix : Gadget.Page len ↪ Fin pages) (a : Fresh) :
    localRole b ix a ≠ entry b 0 := by cases b <;> cases a <;> simp [localRole,entry]

private def tag : Gadget.Vertex len → Bare ⊕ (Root × Fresh)
  | .state s => .inl (.inl s)
  | .root r => .inl (rt r)
  | .other j => .inl (other j)
  | .mate r => .inr (r,.mate)
  | .near r p => .inr (r,.near p)
  | .far r p => .inr (r,.far p)

private theorem tag_inj : Injective tag := by
  let read : Bare ⊕ (Root × Fresh) → Gadget.Vertex len
    | .inl (.inl s) => .state s
    | .inl (.inr (.inl r)) => .root r
    | .inl (.inr (.inr j)) => .other j
    | .inr (r,.mate) => .mate r
    | .inr (r,.near p) => .near r p
    | .inr (r,.far p) => .far r p
  apply LeftInverse.injective (g := read); intro v; cases v <;> rfl

private theorem flagEdge (b : Bool) {i j : Fin (pages+1)} (h : i = 0 ∨ j = 0 ∨ i = j) :
    (bookCount kk).Adj (entry b i) (entry (!b) j) := by
  cases b
  · exact book_flag.mpr h
  · apply SimpleGraph.Adj.symm; apply book_flag.mpr
    rcases h with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

theorem contained {W : Type} [Fintype W] {G : SimpleGraph W} {D : Deck G} {b θ}
    (S : Site D b θ) (C : Selection S) : Gadget.H len ⊑ G := by
  have bookMem (r) := (mem_filter.mp (C.mem r)).1
  have inj (r) := D.inj _ (bookMem r)
  have root_eq (r) : C.book r (entry b 0) = S.v (rt r) := (mem_filter.mp (C.mem r)).2
  let omitName : Root → Bare
    | .inl l => rt (.inl l)
    | .inr j => other j
  choose ix miss using fun r ↦ trim (C.book r) (inj r) (S.v (omitName r))
  let fresh : Root × Fresh → W := fun (r,a) ↦ C.book r (localRole b (ix r) a)
  have fi : Injective fresh := by
    rintro ⟨r,a⟩ ⟨s,c⟩ e
    by_cases h : r = s
    · subst s; have h := localRole_inj b (ix r) (inj r e); cases h; rfl
    · exact (C.apart r s h _ _ e).elim
  have sep : ∀ w a, S.v w ≠ fresh a := by
    rintro w ⟨r,a⟩ e
    have hit : C.book r (localRole b (ix r) a) = S.v w := e.symm
    rcases C.old r w ⟨_,hit⟩ with h | ⟨j,hr,hw⟩
    · subst w; exact localRole_ne_root b (ix r) a (inj r (hit.trans (root_eq r).symm))
    · subst r; subst w
      cases a with
      | mate => exact S.mate j _ (C.mem _) hit
      | near p => exact miss (.inr j) p (!b) hit
      | far p => exact miss (.inr j) p b hit
  let v := Sum.elim S.v fresh
  have vi : Injective v := S.v.injective.sumElim fi sep
  have edge (r) (i j : Fin (pages+1)) (h : i = 0 ∨ j = 0 ∨ i = j) :=
    D.legal _ (bookMem r) _ _ (flagEdge b h)
  have root_adj (r) (j : Fin (pages+1)) : G.Adj (S.v (rt r)) (C.book r (entry (!b) j)) := by
    rw [← root_eq r]; exact edge r 0 j (Or.inl rfl)
  refine ⟨Gadget.mkCopy (v ∘ tag) (vi.comp tag_inj) ?_⟩
  intro x y e; cases e with
  | beforeC j => exact (S.link j _ (mem_insert_self ..)).1
  | beforeD j => exact (S.link j _ (mem_insert_of_mem (mem_singleton_self _))).1
  | afterC j => exact (S.link j _ (mem_insert_self ..)).2
  | afterD j => exact (S.link j _ (mem_insert_of_mem (mem_singleton_self _))).2
  | thin f => exact S.thin f
  | spine r => exact root_adj r 0
  | first r p => exact root_adj r (ix r p).succ
  | middle r p => exact (edge r _ _ (Or.inr (Or.inr rfl))).symm
  | last r p => exact edge r _ 0 (Or.inr (Or.inl rfl))

end Complete

/-- One threshold for every order, graph, and deck; no degree or regularity
hypotheses are used in completing the site. -/
theorem exists_completion_threshold :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (D : Deck G),
      HasSite D θ → Gadget.H len ⊑ G := by
  let N : ℝ := Fintype.card Complete.Tests
  let θ := 1 / (N + 2)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have den : 0 < N + 2 := by linarith
  have pos : 0 < θ := one_div_pos.mpr den
  have cost : N * θ < 1 := by rw [show N * θ = N / (N+2) from mul_one_div .., div_lt_one den]; linarith
  refine ⟨θ,pos,(div_lt_one den).mpr (by linarith),?_⟩
  rintro n G D ⟨b,⟨S⟩⟩
  obtain ⟨C⟩ := Complete.select S pos.le cost
  exact Complete.contained S C

end
end D713.Pack
