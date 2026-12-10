import FormalConjecturesUtil

/-! # Structural induction for rooted forests and their partial copies. -/

namespace Erdos548.Branches
open SimpleGraph Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- A partition of a mask with at most one edge crossing, from one prescribed root. -/
lemma split (T : SimpleGraph V) (hT : T.IsAcyclic) (S : Finset V) (r : V)
    (hr : r ∈ S) (hn : S ≠ {r}) :
    ∃ (A B : Finset V) (s : V), r ∈ A ∧ s ∈ B ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = r ∧ y = s := by
  classical
  by_cases h : ∃ s ∈ S, T.Adj r s
  · obtain ⟨s, hs, hrs⟩ := h
    let D := T.deleteEdges {s(r,s)}
    let B := S.filter (D.Reachable s)
    let A := S \ B
    have hB : B ⊆ S := filter_subset _ _
    have hsep : ¬D.Reachable r s := isBridge_iff.mp
      ((isAcyclic_iff_forall_adj_isBridge.mp hT) hrs)
    have hrA : r ∈ A := mem_sdiff.mpr ⟨hr, fun hbr ↦ hsep (mem_filter.mp hbr).2.symm⟩
    have hsB : s ∈ B := mem_filter.mpr ⟨hs, Reachable.refl _⟩
    refine ⟨A, B, s, hrA, hsB, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hB, ?_⟩
    intro x hx y hy hxy
    have heq : s(x,y) = s(r,s) := by
      by_contra hne
      have ha : D.Adj x y := deleteEdges_adj.mpr ⟨hxy, by simpa using hne⟩
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp hx).1, (mem_filter.mp hy).2.trans ha.symm.reachable⟩)
    rcases Sym2.eq_iff.mp heq with h | ⟨hx',_⟩
    · exact h
    · exact False.elim ((mem_sdiff.mp hx).2 (hx' ▸ hsB))
  · obtain ⟨s, hs, hsne⟩ : ∃ s ∈ S, s ≠ r := by
      by_contra! hall
      exact hn (Finset.ext fun x ↦ by simpa [Finset.mem_singleton] using
        (show x ∈ S ↔ x = r from ⟨hall x, fun e ↦ e ▸ hr⟩))
    refine ⟨{r}, S.erase r, s, by simp, mem_erase.mpr ⟨hsne,hs⟩, by simp,
      by simp [hr], ?_⟩
    intro x hx y hy hxy
    have : x = r := mem_singleton.mp hx
    exact (h ⟨y, (mem_erase.mp hy).2, this ▸ hxy⟩).elim

/-- Any nonempty mask is formed by (optionally) planting parents above previous masks
and gluing branches. No new edge between open branches is introduced. -/
lemma induction (T : SimpleGraph V) (hT : T.IsAcyclic) (P : Finset V → V → Prop)
    (point : ∀ r, P {r} r)
    (plant : ∀ (B : Finset V) r s, r ∉ B → s ∈ B → (∀ y ∈ B, T.Adj r y → y = s) →
      P B s → P (insert r B) r)
    (merge : ∀ (A B : Finset V) r, r ∈ A → r ∈ B → A ∩ B = {r} →
      (∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = r ∨ y = r) →
      P A r → P B r → P (A ∪ B) r)
    (S : Finset V) (r : V) (hr : r ∈ S) : P S r := by
  classical
  by_cases h : S = {r}
  · simpa [h] using point r
  obtain ⟨A, B, s, hrA, hsB, hd, hu, hcross⟩ := split T hT S r hr h
  have hrn : r ∉ B := Finset.disjoint_left.mp hd hrA
  have hA : A.card < S.card := by
    rw [← hu, card_union_of_disjoint hd]; have := card_pos.mpr ⟨s,hsB⟩; omega
  have hB : B.card < S.card := by
    rw [← hu, card_union_of_disjoint hd]; have := card_pos.mpr ⟨r,hrA⟩; omega
  have pA := induction T hT P point plant merge A r hrA
  have pB := induction T hT P point plant merge B s hsB
  have pB' := plant B r s hrn hsB (fun y hy ha ↦ (hcross r hrA y hy ha).2) pB
  have hcap : A ∩ insert r B = {r} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx,h'⟩ ↦ h'.elim id (fun hx' ↦ (Finset.disjoint_left.mp hd hx hx').elim),
      fun he ↦ ⟨he ▸ hrA, Or.inl he⟩⟩
  have hcross' (x) (hx : x ∈ A) (y) (hy : y ∈ insert r B) (ha : T.Adj x y) : x = r ∨ y = r :=
    (mem_insert.mp hy).elim Or.inr (fun hy' ↦ Or.inl (hcross x hx y hy' ha).1)
  have hres := merge A (insert r B) r hrA (mem_insert_self _ _) hcap hcross' pA pB'
  have eq' : A ∪ insert r B = S := by
    rw [← hu]; ext x; simp only [mem_union, mem_insert]; grind
  simpa [eq'] using hres
termination_by S.card

/-- Rooted realization of a target mask, placing nonroot vertices in the allowed reservoir. -/
def Fits (T : SimpleGraph V) (G : SimpleGraph W) (U : Finset V) (r : V) (u : W) (S : Finset W) : Prop :=
  ∃ f : V → W, f r = u ∧ Set.InjOn f (U : Set V) ∧
    (∀ ⦃a b⦄, a ∈ U → b ∈ U → T.Adj a b → G.Adj (f a) (f b)) ∧
    ∀ ⦃a⦄, a ∈ U → a ≠ r → f a ∈ S

variable {T : SimpleGraph V} {G : SimpleGraph W} {M N : Finset V} {r c : V} {u v : W} {S U : Finset W}

omit [DecidableEq V] [DecidableEq W] in
lemma Fits.mono (h : Fits T G M r u S) (hSU : S ⊆ U) : Fits T G M r u U := by
  obtain ⟨f, hfr, hf, he, hs⟩ := h
  exact ⟨f, hfr, hf, he, fun {_} ha han ↦ hSU (hs ha han)⟩

omit [DecidableEq V] [DecidableEq W] in
lemma Fits.single (T : SimpleGraph V) (G : SimpleGraph W) (r : V) (u : W) (S : Finset W) :
    Fits T G {r} r u S := by
  refine ⟨fun _ ↦ u, rfl, ?_, ?_, ?_⟩ <;> simp [Set.InjOn]

lemma Fits.plant (hp : r ∉ M) (_hc : c ∈ M) (hsole : ∀ x ∈ M, T.Adj r x → x = c)
    (huv : G.Adj u v) (huS : u ∉ S) (h : Fits T G M c v S) :
    Fits T G (insert r M) r u (insert v S) := by
  obtain ⟨f, hfc, hf, he, hs⟩ := h
  let F : V → W := fun a ↦ if a = r then u else f a
  have hFp : F r = u := by simp [F]
  have hFM {a} (ha : a ∈ M) : F a = f a := by
    have hne : a ≠ r := fun hh ↦ hp (hh ▸ ha); simp [F, hne]
  have havo {a} (ha : a ∈ M) : f a ≠ u := by
    by_cases h : a = c
    · simpa [h, hfc] using huv.ne.symm
    · exact fun hu ↦ huS (hu ▸ hs ha h)
  refine ⟨F, hFp, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    change a ∈ insert r M at ha
    change b ∈ insert r M at hb
    have hcross : ∀ {x}, x ∈ M → F x ≠ F r := fun {_} hx h ↦
      havo hx ((hFM hx).symm.trans (h.trans hFp))
    rcases mem_insert.mp ha with hpa | ham
    · subst a
      rcases mem_insert.mp hb with hpb | hbm
      · exact hpb.symm
      · exact (hcross hbm hab.symm).elim
    rcases mem_insert.mp hb with hpb | hbm
    · subst b; exact (hcross ham hab).elim
    · exact hf ham hbm ((hFM ham).symm.trans (hab.trans (hFM hbm)))
  · intro a b ha hb hab
    rcases mem_insert.mp ha with hpa | ham
    · subst a
      have hbm := (mem_insert.mp hb).resolve_left hab.ne.symm
      rw [hFp, hFM hbm, hsole _ hbm hab, hfc]; exact huv
    rcases mem_insert.mp hb with hpb | hbm
    · subst b
      rw [hFM ham, hFp, hsole _ ham hab.symm, hfc]; exact huv.symm
    · rw [hFM ham, hFM hbm]; exact he ham hbm hab
  · intro a ha han
    have haM := (mem_insert.mp ha).resolve_left han
    rw [hFM haM]; by_cases h : a = c
    · simp [h, hfc]
    · exact mem_insert_of_mem (hs haM h)

lemma Fits.merge (hmr : r ∈ M) (hnr : r ∈ N) (ho : M ∩ N = {r})
    (he : ∀ a ∈ M, ∀ b ∈ N, T.Adj a b → a = r ∨ b = r) (hd : Disjoint S U)
    (hm : Fits T G M r u S) (hn : Fits T G N r u U) : Fits T G (M ∪ N) r u (S ∪ U) := by
  obtain ⟨f, hfr, hf, hfe, hfs⟩ := hm
  obtain ⟨g, hgr, hg, hge, hgs⟩ := hn
  let F := fun a ↦ if a ∈ M then f a else g a
  have hFM {a} (ha : a ∈ M) : F a = f a := by simp [F, ha]
  have hFN {a} (ha : a ∈ N) : F a = g a := by
    by_cases h : a ∈ M
    · have e : a ∈ M ∩ N := mem_inter.mpr ⟨h,ha⟩
      rw [ho, mem_singleton] at e
      simp [F, e, hmr, hfr, hgr]
    · simp [F, h]
  refine ⟨F, (hFM hmr).trans hfr, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    change a ∈ M ∪ N at ha; change b ∈ M ∪ N at hb
    have hcross {x y} (hx : x ∈ M) (hy : y ∈ N) (hxy : F x = F y) : x = y := by
      rw [hFM hx, hFN hy] at hxy
      by_cases hxr : x = r
      · subst x; exact hg hnr hy (hgr.trans (hfr.symm.trans hxy))
      by_cases h : y = r
      · subst y; exact hf hx hmr (hxy.trans (hgr.trans hfr.symm))
      exact False.elim (Finset.disjoint_left.mp hd (hfs hx hxr) (hxy.symm ▸ hgs hy h))
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hf ha hb ((hFM ha).symm.trans (hab.trans (hFM hb)))
    · exact hcross ha hb hab
    · exact (hcross hb ha hab.symm).symm
    · exact hg ha hb ((hFN ha).symm.trans (hab.trans (hFN hb)))
  · intro a b ha hb hab
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · simpa [hFM ha, hFM hb] using hfe ha hb hab
    · rcases he a ha b hb hab with rfl|rfl
      · simpa [hFN hnr, hFN hb] using hge hnr hb hab
      · simpa [hFM ha, hFM hmr] using hfe ha hmr hab
    · rcases he b hb a ha hab.symm with rfl|rfl
      · simpa [hFN ha, hFN hnr] using hge ha hnr hab
      · simpa [hFM hmr, hFM hb] using hfe hmr hb hab
    · simpa [hFN ha,hFN hb] using hge ha hb hab
  · intro a ha han
    rcases mem_union.mp ha with ha|ha
    · rw [hFM ha]; exact mem_union_left _ (hfs ha han)
    · rw [hFN ha]; exact mem_union_right _ (hgs ha han)

omit [DecidableEq V] [DecidableEq W] in
lemma Fits.contained [Fintype V] (h : Fits T G univ r u S) : T.IsContained G := by
  obtain ⟨f, _, hf, he, _⟩ := h
  exact ⟨⟨⟨f, fun hab ↦ he (mem_univ _) (mem_univ _) hab⟩,
    fun _ _ e ↦ hf (mem_univ _) (mem_univ _) e⟩⟩

end Erdos548.Branches
