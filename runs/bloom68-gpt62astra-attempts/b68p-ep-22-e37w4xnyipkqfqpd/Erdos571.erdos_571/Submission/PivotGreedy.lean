import Submission.PathFamily
/-! Greedy embeddings that avoid a common forbidden set. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {I A J W : Type}

theorem sum_inj {f : I → W} {g : J → W} (hf : Injective f) (hg : Injective g)
    (hfg : ∀ i j, f i ≠ g j) : Injective (Sum.elim f g) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (hf h)
  · exact (hfg a b h).elim
  · exact (hfg b a h.symm).elim
  · exact congrArg Sum.inr (hg h)

/-- Embed a finite ranked forest in specified layers, avoiding `F`. Its parent
function is relevant only at non-roots. -/
theorem forest [Fintype I] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (rank : I → ℕ) (par : I → I)
    (hpar : ∀ i, rank i ≠ 0 → rank (par i)+1 = rank i) (V : ℕ → Finset W) (F : Finset W)
    (h0 : F.card + Fintype.card I < (V 0).card)
    (hs : ∀ n w, w ∈ V n → F.card + Fintype.card I < ((V (n+1)).filter (G.Adj w)).card) :
    ∃ f : I ↪ W, (∀ i, f i ∈ V (rank i) ∧ f i ∉ F) ∧
      ∀ i, rank i ≠ 0 → G.Adj (f (par i)) (f i) := by
  classical
  have go (T : Finset I) (hc : ∀ i ∈ T, rank i ≠ 0 → par i ∈ T) :
      ∃ f : I → W, (T : Set I).InjOn f ∧ (∀ i ∈ T, f i ∈ V (rank i) ∧ f i ∉ F) ∧
        ∀ i ∈ T, rank i ≠ 0 → G.Adj (f (par i)) (f i) := by
    induction hn : T.card using Nat.strong_induction_on generalizing T with
    | h n ih =>
      by_cases ht : T.Nonempty
      · obtain ⟨i,hi,hmax⟩ := T.exists_max_image rank ht
        let U := T.erase i
        have hne {b} (hb : b ∈ T) (hr : rank b ≠ 0) : par b ≠ i := by
          have h₁ := hmax b hb; have h₂ := hpar b hr; intro he; rw [he] at h₂; omega
        have hc' : ∀ b ∈ U, rank b ≠ 0 → par b ∈ U := fun b hb hr => mem_erase.mpr
          ⟨hne (mem_erase.mp hb).2 hr,hc b (mem_erase.mp hb).2 hr⟩
        obtain ⟨f,hf,hV,hG⟩ := ih _ (hn ▸ card_erase_lt_of_mem hi) U hc' rfl
        let D := F ∪ U.image f
        have hD : D.card ≤ F.card + Fintype.card I := (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans (card_le_univ _)) _)
        have hv : ∃ v ∉ D, v ∈ V (rank i) ∧ (rank i ≠ 0 → G.Adj (f (par i)) v) := by
          by_cases hr : rank i = 0
          · obtain ⟨v,hv,hnv⟩ := exists_mem_notMem_of_card_lt_card (hD.trans_lt h0)
            exact ⟨v,hnv,hr ▸ hv,by simp [hr]⟩
          · obtain ⟨v,hv,hnv⟩ := exists_mem_notMem_of_card_lt_card (hD.trans_lt (hs _ _ (hV (par i) (mem_erase.mpr ⟨hne hi hr,hc i hi hr⟩)).1))
            exact ⟨v,hnv,hpar i hr ▸ (mem_filter.mp hv).1,fun _ => (mem_filter.mp hv).2⟩
        obtain ⟨v,hv,hvi,hva⟩ := hv
        have hdiff {b} (hb : b ∈ U) : f b ≠ v := by intro he; exact hv (mem_union_right _ (mem_image.mpr ⟨b,hb,he⟩))
        let g := update f i v
        have gi : g i = v := update_self ..
        have gb {b} (hb : b ≠ i) : g b = f b := update_of_ne hb ..
        refine ⟨g,?_,?_,?_⟩
        · intro a ha b hb he; by_cases hai : a = i <;> by_cases hbi : b = i
          · exact hai.trans hbi.symm
          · rw [hai,gi,gb hbi] at he; exact (hdiff (mem_erase.mpr ⟨hbi,hb⟩) he.symm).elim
          · rw [hbi,gi,gb hai] at he; exact (hdiff (mem_erase.mpr ⟨hai,ha⟩) he).elim
          · rw [gb hai,gb hbi] at he; exact hf (mem_erase.mpr ⟨hai,ha⟩) (mem_erase.mpr ⟨hbi,hb⟩) he
        · intro b hb; by_cases he : b = i
          · subst b; rw [gi]; exact ⟨hvi,fun h => hv (mem_union_left _ h)⟩
          · rw [gb he]; exact hV b (mem_erase.mpr ⟨he,hb⟩)
        · intro b hb hr; rw [gb (hne hb hr)]; by_cases he : b = i
          · subst b; rw [gi]; exact hva hr
          · rw [gb he]; exact hG b (mem_erase.mpr ⟨he,hb⟩) hr
      · exact ⟨fun _ => Classical.arbitrary W,by simp [not_nonempty_iff_eq_empty.mp ht],by simp [not_nonempty_iff_eq_empty.mp ht],by simp [not_nonempty_iff_eq_empty.mp ht]⟩
  obtain ⟨f,hf,hV,hG⟩ := go univ (by simp)
  exact ⟨⟨f,by simpa using hf⟩,fun i => hV i (mem_univ _),fun i => hG i (mem_univ _)⟩

/-- Greedy simultaneous private lifts, for gadgets with `J` internal roles. -/
theorem pack [Fintype I] [Fintype J] [Nonempty A] (Q : I → A → Prop) (foot : A → J → W)
    (F : Finset W) (h : ∀ i (D : Finset W), D.card ≤ F.card + Fintype.card I * Fintype.card J →
      ∃ a, Q i a ∧ Injective (foot a) ∧ ∀ j, foot a j ∉ D) :
    ∃ p : I → A, (∀ i, Q i (p i)) ∧ Injective (fun z : I × J => foot (p z.1) z.2) ∧
      ∀ i j, foot (p i) j ∉ F := by
  classical
  have go (T : Finset I) : ∃ p : I → A, (∀ i ∈ T, Q i (p i)) ∧
      (∀ i ∈ T, ∀ k ∈ T, ∀ j b, foot (p i) j = foot (p k) b → i = k ∧ j = b) ∧
      ∀ i ∈ T, ∀ j, foot (p i) j ∉ F := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary A,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨p,hQ,hI,hF⟩ := ih
      let D := F ∪ (T ×ˢ univ).image (fun z : I × J => foot (p z.1) z.2)
      have hD : D.card ≤ F.card + Fintype.card I * Fintype.card J := by
        apply (card_union_le ..).trans; gcongr; exact card_image_le.trans (by simp only [card_product,card_univ]; gcongr; apply card_le_univ)
      obtain ⟨a,ha,hai,hD'⟩ := h i D hD
      have hsep (j) {k} (hk : k ∈ T) (b) : foot a j ≠ foot (p k) b := by
        intro he; exact hD' j (mem_union_right _ (mem_image.mpr ⟨(k,b),mem_product.mpr ⟨hk,mem_univ _⟩,he.symm⟩))
      refine ⟨update p i a,?_,?_,?_⟩
      · intro k hk; rcases mem_insert.mp hk with rfl|hk
        · simpa using ha
        · simpa [update_of_ne (ne_of_mem_of_not_mem hk hi)] using hQ k hk
      · intro k hk b hb j t he
        by_cases hk' : k = i <;> by_cases hb' : b = i
        · subst k; subst b; exact ⟨rfl,hai (by simpa using he)⟩
        · subst k; exact (hsep j ((mem_insert.mp hb).resolve_left hb') t (by simpa [update_of_ne hb'] using he)).elim
        · subst b; exact (hsep t ((mem_insert.mp hk).resolve_left hk') j (by simpa [update_of_ne hk'] using he.symm)).elim
        · apply hI k ((mem_insert.mp hk).resolve_left hk') b ((mem_insert.mp hb).resolve_left hb'); simpa [update_of_ne hk',update_of_ne hb'] using he
      · intro k hk j; rcases mem_insert.mp hk with rfl|hk
        · simpa using (fun hh => hD' j (mem_union_left _ hh) : foot a j ∉ F)
        · simpa [update_of_ne (ne_of_mem_of_not_mem hk hi)] using hF k hk j
  obtain ⟨p,hQ,hI,hF⟩ := go univ
  exact ⟨p,fun i => hQ i (mem_univ _),fun z b he => Prod.ext (hI _ (mem_univ _) _ (mem_univ _) _ _ he).1 (hI _ (mem_univ _) _ (mem_univ _) _ _ he).2,fun i => hF i (mem_univ _)⟩
end
end E571.Route
