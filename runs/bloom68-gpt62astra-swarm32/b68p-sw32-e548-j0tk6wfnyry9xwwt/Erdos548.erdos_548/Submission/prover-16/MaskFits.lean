import FormalConjecturesUtil

/-! Rooted graph embeddings on finite target masks, with an allowed set of nonroot images. -/

open SimpleGraph
namespace Erdos548.Rank

variable {A V : Type*} [DecidableEq A] [DecidableEq V]

/-- A rooted copy on a finite target mask, with all nonroot images in `S`. -/
def Fits (T : SimpleGraph A) (G : SimpleGraph V) (M : Finset A)
    (r : A) (u : V) (S : Finset V) : Prop :=
  ∃ f : A → V, f r = u ∧ Set.InjOn f (M : Set A) ∧
    (∀ ⦃a b⦄, a ∈ M → b ∈ M → T.Adj a b → G.Adj (f a) (f b)) ∧
    ∀ ⦃a⦄, a ∈ M → a ≠ r → f a ∈ S

variable {T : SimpleGraph A} {G : SimpleGraph V}
variable {M N : Finset A} {r : A} {u v : V} {S U : Finset V}

theorem Fits.mono (h : Fits T G M r u S) (hSU : S ⊆ U) : Fits T G M r u U := by
  obtain ⟨f, hfr, hf, he, hs⟩ := h
  exact ⟨f, hfr, hf, he, fun {_} ha han => hSU (hs ha han)⟩

@[simp] theorem fits_singleton (T : SimpleGraph A) (G : SimpleGraph V) (r : A) (u : V)
    (S : Finset V) : Fits T G {r} r u S := by
  refine ⟨fun _ => u, rfl, ?_, ?_, ?_⟩
  · simp [Set.InjOn]
  · simp [Finset.mem_singleton]
  · simp [Finset.mem_singleton]

/-- Join two masks at their common root. The target has no going-between edge: every
edge on the union is wholly inside one of the masks. -/
theorem Fits.merge (hm : Fits T G M r u S) (hn : Fits T G N r u U)
    (hmr : r ∈ M) (hnr : r ∈ N)
    (ho : ∀ ⦃a⦄, a ∈ M → a ∈ N → a = r)
    (he : ∀ ⦃a b⦄, a ∈ M ∪ N → b ∈ M ∪ N → T.Adj a b →
      (a ∈ M ∧ b ∈ M) ∨ (a ∈ N ∧ b ∈ N))
    (hdis : Disjoint S U) : Fits T G (M ∪ N) r u (S ∪ U) := by
  obtain ⟨f, hfr, hf, hfe, hfs⟩ := hm
  obtain ⟨g, hgr, hg, hge, hgs⟩ := hn
  let F := fun a => if a ∈ M then f a else g a
  have hFM : ∀ {a}, a ∈ M → F a = f a := by
    intro a ha
    simp [F, ha]
  have hFN : ∀ {a}, a ∈ N → F a = g a := by
    intro a ha
    by_cases h : a ∈ M
    · obtain rfl := ho h ha
      simp [F, hmr, hfr, hgr]
    · simp [F, h]
  refine ⟨F, (hFM hmr).trans hfr, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    change a ∈ M ∪ N at ha
    change b ∈ M ∪ N at hb
    have hcross : ∀ {x y}, x ∈ M → y ∈ N → F x = F y → x = y := by
      intro x y hx hy hxy
      rw [hFM hx, hFN hy] at hxy
      by_cases hx' : x = r
      · subst x
        exact hg hnr hy (hgr.trans (hfr.symm.trans hxy))
      by_cases hy' : y = r
      · subst y
        exact hf hx hmr (hxy.trans (hgr.trans hfr.symm))
      exfalso
      exact Finset.disjoint_left.mp hdis (hfs hx hx') (hxy.symm ▸ hgs hy hy')
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hf ha hb ((hFM ha).symm.trans (hab.trans (hFM hb)))
    · exact hcross ha hb hab
    · exact (hcross hb ha hab.symm).symm
    · exact hg ha hb ((hFN ha).symm.trans (hab.trans (hFN hb)))
  · intro a b ha hb hab
    rcases he ha hb hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hFM ha, hFM hb]
      exact hfe ha hb hab
    · rw [hFN ha, hFN hb]
      exact hge ha hb hab
  · intro a ha han
    rcases Finset.mem_union.mp ha with h | h
    · rw [hFM h]
      exact Finset.mem_union_left _ (hfs h han)
    · rw [hFN h]
      exact Finset.mem_union_right _ (hgs h han)

/-- Add a fresh target parent `p` of a subtree whose root is `c`. -/
theorem Fits.addParent {p c : A} (h : Fits T G M c v S)
    (hp : p ∉ M) (hc : c ∈ M)
    (hsole : ∀ ⦃x⦄, x ∈ M → T.Adj p x → x = c)
    (huv : G.Adj u v) (huS : u ∉ S) : Fits T G (insert p M) p u (insert v S) := by
  obtain ⟨f, hfc, hf, he, hs⟩ := h
  let F : A → V := fun a => if a = p then u else f a
  have hFp : F p = u := by simp [F]
  have hFM : ∀ {a}, a ∈ M → F a = f a := by
    intro a ha
    have hne : a ≠ p := fun hh => hp (hh ▸ ha)
    simp [F, hne]
  have havo : ∀ {a}, a ∈ M → f a ≠ u := by
    intro a ha
    by_cases h : a = c
    · simpa [h, hfc] using huv.ne.symm
    · exact fun hu => huS (hu ▸ hs ha h)
  refine ⟨F, hFp, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    change a ∈ insert p M at ha
    change b ∈ insert p M at hb
    have hcross : ∀ {x}, x ∈ M → F x ≠ F p := fun {_} hx h =>
      havo hx ((hFM hx).symm.trans (h.trans hFp))
    rcases Finset.mem_insert.mp ha with hpa | ham
    · subst a
      rcases Finset.mem_insert.mp hb with hpb | hbm
      · exact hpb.symm
      · exact (hcross hbm hab.symm).elim
    rcases Finset.mem_insert.mp hb with hpb | hbm
    · subst b
      exact (hcross ham hab).elim
    · exact hf ham hbm ((hFM ham).symm.trans (hab.trans (hFM hbm)))
  · intro a b ha hb hab
    rcases Finset.mem_insert.mp ha with hpa | ham
    · subst a
      have hbm := (Finset.mem_insert.mp hb).resolve_left hab.ne.symm
      rw [hFp, hFM hbm, hsole hbm hab, hfc]
      exact huv
    rcases Finset.mem_insert.mp hb with hpb | hbm
    · subst b
      rw [hFM ham, hFp, hsole ham hab.symm, hfc]
      exact huv.symm
    · rw [hFM ham, hFM hbm]
      exact he ham hbm hab
  · intro a ha han
    have haM : a ∈ M := (Finset.mem_insert.mp ha).resolve_left han
    rw [hFM haM]
    by_cases h : a = c
    · simp [h, hfc]
    · exact Finset.mem_insert_of_mem (hs haM h)

/-- A rooted copy of all target vertices is a (non-induced) copy. -/
theorem Fits.contained [Fintype A] (h : Fits T G Finset.univ r u S) : T.IsContained G := by
  obtain ⟨f, _, hf, he, _⟩ := h
  exact ⟨⟨⟨f, fun hab => he (Finset.mem_univ _) (Finset.mem_univ _) hab⟩,
    fun _ _ h => hf (Finset.mem_univ _) (Finset.mem_univ _) h⟩⟩

end Erdos548.Rank
