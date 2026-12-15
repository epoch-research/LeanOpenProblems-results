import Submission.Shifting

/-!
# Erdős 1020: Frankl's shadow theorem

If a family `G` of `l`-sets (`l ≥ 1`) contains no `s+1` pairwise disjoint members, then
`|G| ≤ s * |∂G|`.  (P. Frankl, *Improved bounds for Erdős' Matching Conjecture*, 2013.)
-/

namespace Erdos1020

open Finset

/-- direct form of shiftedness -/
def IsShifted (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ i j : ℕ, i < j → j ∈ A → i ∉ A → insert i (A.erase j) ∈ F

lemma Shifted.isShifted {F : Finset (Finset ℕ)} (hF : Shifted F) : IsShifted F :=
  fun _ hA _ _ hij hj hi => hF.mem_of_shift hA hij hj hi

lemma shadow_double_count {n l : ℕ} (hl : 1 ≤ l) (G : Finset (Finset ℕ))
    (hG : ∀ A ∈ G, A.card = l ∧ A ⊆ range n) :
    G.card * l ≤ (shadow G).card * (n - l + 1) := by
  apply Finset.card_mul_le_card_mul (fun A B => B ⊆ A)
  · intro A hA
    have h1 : (A.image (fun a => A.erase a)) ⊆
        (shadow G).bipartiteAbove (fun A B => B ⊆ A) A := by
      intro B hB
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hB
      rw [Finset.mem_bipartiteAbove]
      exact ⟨erase_mem_shadow hA ha, erase_subset _ _⟩
    have h2 : (A.image (fun a => A.erase a)).card = l := by
      rw [card_image_of_injOn, (hG A hA).1]
      intro a ha b hb hab
      by_contra hne
      have h3 : a ∈ A.erase b := mem_erase.mpr ⟨hne, ha⟩
      have hab' : A.erase a = A.erase b := hab
      rw [← hab'] at h3
      exact (notMem_erase a A) h3
    calc l = (A.image (fun a => A.erase a)).card := h2.symm
      _ ≤ _ := card_le_card h1
  · intro B hB
    have hBcard : B.card = l - 1 ∧ B ⊆ range n := by
      obtain ⟨A, hA, a, ha, rfl⟩ := mem_shadow_iff.mp hB
      exact ⟨by rw [card_erase_of_mem ha, (hG A hA).1], (erase_subset _ _).trans (hG A hA).2⟩
    have h1 : G.bipartiteBelow (fun A B => B ⊆ A) B ⊆
        (range n \ B).image (fun x => insert x B) := by
      intro A hA
      rw [mem_bipartiteBelow] at hA
      obtain ⟨hAG, hBA⟩ := hA
      have hc : (A \ B).card = 1 := by
        rw [card_sdiff_of_subset hBA, (hG A hAG).1, hBcard.1]; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp hc
      have hxA : x ∈ A \ B := by rw [hx]; exact mem_singleton_self x
      rw [mem_sdiff] at hxA
      refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨(hG A hAG).2 hxA.1, hxA.2⟩, ?_⟩
      rw [← sdiff_union_of_subset hBA, hx]
      rfl
    calc (G.bipartiteBelow (fun A B => B ⊆ A) B).card
        ≤ ((range n \ B).image (fun x => insert x B)).card := card_le_card h1
      _ ≤ (range n \ B).card := card_image_le
      _ ≤ n - l + 1 := by
        rw [card_sdiff_of_subset hBcard.2, card_range, hBcard.1]
        omega

lemma shadow_l1 {s : ℕ} (G : Finset (Finset ℕ)) (hG : ∀ A ∈ G, A.card = 1)
    (hM : NoMatching G (s + 1)) : G.card ≤ s * (shadow G).card := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · simp
  · have h1 : 1 ≤ (shadow G).card := by
      obtain ⟨a, ha⟩ := card_eq_one.mp (hG A hA)
      apply card_pos.mpr
      exact ⟨A.erase a, erase_mem_shadow hA (by rw [ha]; exact mem_singleton_self a)⟩
    have h2 : G.card ≤ s := by
      by_contra hcon
      obtain ⟨ℳ, hℳ, hc⟩ := exists_subset_card_eq (show s + 1 ≤ G.card by omega)
      apply hM ℳ hℳ hc
      intro X hX Y hY hne
      have hd : Disjoint X Y := by
        obtain ⟨x, rfl⟩ := card_eq_one.mp (hG X (hℳ hX))
        obtain ⟨y, rfl⟩ := card_eq_one.mp (hG Y (hℳ hY))
        rw [disjoint_singleton]
        intro h; exact hne (by rw [h])
      exact hd
    calc G.card ≤ s := h2
      _ = s * 1 := (mul_one s).symm
      _ ≤ s * (shadow G).card := Nat.mul_le_mul_left s h1

lemma lift_matching {G : Finset (Finset ℕ)} (hG : IsShifted G) (t : ℕ) :
    ∀ (ℳ : Finset (Finset ℕ)) (Free : Finset ℕ), ℳ.card ≤ Free.card →
      (ℳ : Set (Finset ℕ)).PairwiseDisjoint id →
      (∀ B ∈ ℳ, insert t B ∈ G ∧ t ∉ B ∧ Disjoint B Free) → (∀ x ∈ Free, x < t) →
      ∃ ℳ' : Finset (Finset ℕ), ℳ' ⊆ G ∧ ℳ'.card = ℳ.card ∧
        (ℳ' : Set (Finset ℕ)).PairwiseDisjoint id ∧ ℳ'.biUnion id ⊆ ℳ.biUnion id ∪ Free := by
  intro ℳ
  induction ℳ using Finset.induction_on with
  | empty => intro Free _ _ _ _; exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | insert B ℳ hB ih =>
    intro Free hcard hdisj hmem hlt
    rw [card_insert_of_notMem hB] at hcard
    obtain ⟨x, hx⟩ : Free.Nonempty := card_pos.mp (by omega)
    have hdisj' : (ℳ : Set (Finset ℕ)).PairwiseDisjoint id :=
      hdisj.subset (coe_subset.mpr (subset_insert B ℳ))
    obtain ⟨ℳ', hsub, hc, hd, hU⟩ := ih (Free.erase x)
      (by rw [card_erase_of_mem hx]; omega) hdisj'
      (fun C hC => ⟨(hmem C (mem_insert_of_mem hC)).1, (hmem C (mem_insert_of_mem hC)).2.1,
        (hmem C (mem_insert_of_mem hC)).2.2.mono_right (erase_subset _ _)⟩)
      (fun y hy => hlt y (mem_of_mem_erase hy))
    obtain ⟨hBG, htB, hBF⟩ := hmem B (mem_insert_self B ℳ)
    have hxB : x ∉ B := fun h => (disjoint_left.mp hBF h) hx
    have hnew : insert x B ∈ G := by
      have h := hG (insert t B) hBG x t (hlt x hx) (mem_insert_self t B)
        (fun h => by
          rcases mem_insert.mp h with h | h
          · exact absurd h (hlt x hx).ne
          · exact hxB h)
      rwa [erase_insert htB] at h
    have hdis : Disjoint (insert x B) (ℳ'.biUnion id) := by
      apply Disjoint.mono_right hU
      rw [disjoint_union_right]
      constructor
      · rw [disjoint_biUnion_right]
        intro C hC
        rw [disjoint_insert_left]
        constructor
        · intro hxC
          exact (disjoint_left.mp (hmem C (mem_insert_of_mem hC)).2.2 hxC) hx
        · have hne : B ≠ C := fun h => hB (h ▸ hC)
          exact hdisj (mem_coe.mpr (mem_insert_self B ℳ)) (mem_coe.mpr (mem_insert_of_mem hC)) hne
      · rw [disjoint_insert_left]
        exact ⟨notMem_erase x Free, hBF.mono_right (erase_subset _ _)⟩
    obtain ⟨hnm, hpd⟩ := insert_matching hd hdis (insert_nonempty x B)
    refine ⟨insert (insert x B) ℳ', ?_, ?_, hpd, ?_⟩
    · intro C hC
      rcases mem_insert.mp hC with rfl | hC
      · exact hnew
      · exact hsub hC
    · rw [card_insert_of_notMem hnm, card_insert_of_notMem hB, hc]
    · rw [biUnion_insert, biUnion_insert]
      intro y hy
      simp only [id_eq, mem_union, mem_insert] at hy ⊢
      rcases hy with (h | hy) | hy
      · rw [h]; exact Or.inr hx
      · exact Or.inl (Or.inl hy)
      · have h := hU hy
        simp only [mem_union, mem_erase] at h
        rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h.2

lemma noMatching_link {G : Finset (Finset ℕ)} {n' l s : ℕ} (hG : IsShifted G)
    (hsz : ∀ A ∈ G, A.card = l ∧ A ⊆ range (n' + 1)) (hn : (s + 1) * l ≤ n' + 1) (hl : 1 ≤ l)
    (hM : NoMatching G (s + 1)) :
    NoMatching ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n')) (s + 1) := by
  intro ℳ hℳ hc hpd
  have hmem : ∀ B ∈ ℳ, insert n' B ∈ G ∧ n' ∉ B ∧ B.card = l - 1 ∧ B ⊆ range n' := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (hℳ hB)
    obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
    refine ⟨by rwa [insert_erase hnA], notMem_erase n' A,
      by rw [card_erase_of_mem hnA, (hsz A hAG).1], ?_⟩
    intro x hx
    have hx' := mem_erase.mp hx
    have := mem_range.mp ((hsz A hAG).2 hx'.2)
    have := hx'.1
    exact mem_range.mpr (by omega)
  obtain ⟨B₀, hB₀⟩ : ℳ.Nonempty := card_pos.mp (by omega)
  have hUcard : (ℳ.biUnion id).card ≤ (s + 1) * (l - 1) := by
    have hall : ∀ B ∈ ℳ, (id B).card = l - 1 := fun B hB => (hmem B hB).2.2.1
    calc (ℳ.biUnion id).card ≤ ∑ B ∈ ℳ, (id B).card := card_biUnion_le
      _ = ∑ B ∈ ℳ, (l - 1) := sum_congr rfl hall
      _ = (s + 1) * (l - 1) := by rw [sum_const, hc, smul_eq_mul]
  have hFc : s ≤ (range n' \ ℳ.biUnion id).card := by
    have h1 := le_card_sdiff (ℳ.biUnion id) (range n')
    rw [card_range] at h1
    have h2 : (s + 1) * l = (s + 1) * (l - 1) + (s + 1) := by
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    omega
  have hpd1 : ((ℳ.erase B₀ : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id :=
    hpd.subset (coe_subset.mpr (erase_subset _ _))
  obtain ⟨ℳ', hsub, hc', hd', hU'⟩ := lift_matching hG n' (ℳ.erase B₀)
    (range n' \ ℳ.biUnion id)
    (by rw [card_erase_of_mem hB₀, hc]; simpa using hFc) hpd1
    (fun B hB => ⟨(hmem B (mem_of_mem_erase hB)).1, (hmem B (mem_of_mem_erase hB)).2.1,
      Disjoint.mono_left (subset_biUnion_of_mem id (mem_of_mem_erase hB)) disjoint_sdiff⟩)
    (fun x hx => mem_range.mp (mem_sdiff.mp hx).1)
  have hdis : Disjoint (insert n' B₀) (ℳ'.biUnion id) := by
    apply Disjoint.mono_right hU'
    rw [disjoint_union_right, disjoint_insert_left, disjoint_insert_left]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro h
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp h
      exact (hmem B (mem_of_mem_erase hB)).2.1 hxB
    · rw [disjoint_biUnion_right]
      intro C hC
      have hC' := mem_erase.mp hC
      exact hpd (mem_coe.mpr hB₀) (mem_coe.mpr hC'.2) (fun h => hC'.1 h.symm)
    · intro h
      have := mem_range.mp (mem_sdiff.mp h).1
      omega
    · exact Disjoint.mono_left (subset_biUnion_of_mem id hB₀) disjoint_sdiff
  obtain ⟨hnm, hpd2⟩ := insert_matching hd' hdis (insert_nonempty n' B₀)
  apply hM (insert (insert n' B₀) ℳ')
  · intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact (hmem B₀ hB₀).1
    · exact hsub hC
  · rw [card_insert_of_notMem hnm, hc', card_erase_of_mem hB₀, hc]; omega
  · exact hpd2

theorem shadow_aux (s : ℕ) : ∀ (n l : ℕ) (G : Finset (Finset ℕ)), 1 ≤ l →
    (∀ A ∈ G, A.card = l ∧ A ⊆ range n) → IsShifted G → NoMatching G (s + 1) →
    G.card ≤ s * (shadow G).card := by
  intro n
  induction n with
  | zero =>
    intro l G hl hsz _ _
    have hG : G = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A hA
      have h := hsz A hA
      have hA0 : A = ∅ := by simpa using h.2
      rw [hA0] at h
      simp at h
      omega
    rw [hG]; simp
  | succ n' ih =>
    intro l G hl hsz hsh hM
    rcases G.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
    · simp
    have hln : l ≤ n' + 1 := by
      have h := hsz A₀ hA₀
      have h' := card_le_card h.2
      rw [card_range, h.1] at h'
      exact h'
    by_cases hl1 : l = 1
    · exact shadow_l1 G (fun A hA => by rw [(hsz A hA).1, hl1]) hM
    by_cases hbase : n' + 1 - l + 1 ≤ s * l
    · have h := shadow_double_count hl G hsz
      have h2 : G.card * l ≤ (s * (shadow G).card) * l := by
        calc G.card * l ≤ (shadow G).card * (n' + 1 - l + 1) := h
          _ ≤ (shadow G).card * (s * l) := Nat.mul_le_mul_left _ hbase
          _ = (s * (shadow G).card) * l := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by omega)
    · have hn : (s + 1) * l ≤ n' + 1 := by
        have h3 : (s + 1) * l = s * l + l := by ring
        rw [h3]
        omega
      have h0 : (G.filter (fun A => n' ∉ A)).card ≤
          s * (shadow (G.filter (fun A => n' ∉ A))).card := by
        apply ih l _ hl
        · intro A hA
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          refine ⟨(hsz A hAG).1, ?_⟩
          intro x hx
          have := mem_range.mp ((hsz A hAG).2 hx)
          have hne : x ≠ n' := fun h => hnA (h ▸ hx)
          exact mem_range.mpr (by omega)
        · intro A hA i j hij hj hi
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          refine mem_filter.mpr ⟨hsh A hAG i j hij hj hi, ?_⟩
          intro h
          rcases mem_insert.mp h with h | h
          · have := mem_range.mp ((hsz A hAG).2 hj)
            omega
          · exact hnA (mem_of_mem_erase h)
        · intro ℳ hℳ hc hpd
          exact hM ℳ (hℳ.trans (filter_subset _ _)) hc hpd
      have h1 : ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n')).card ≤
          s * (shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).card := by
        apply ih (l - 1) _ (by omega)
        · intro B hB
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          refine ⟨by rw [card_erase_of_mem hnA, (hsz A hAG).1], ?_⟩
          intro x hx
          have hx' := mem_erase.mp hx
          have := mem_range.mp ((hsz A hAG).2 hx'.2)
          have := hx'.1
          exact mem_range.mpr (by omega)
        · intro B hB i j hij hj hi
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
          obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
          have hj' := mem_erase.mp hj
          have hjlt := mem_range.mp ((hsz A hAG).2 hj'.2)
          have hi' : i ∉ A := fun h => hi (mem_erase.mpr ⟨by omega, h⟩)
          have hnew := hsh A hAG i j hij hj'.2 hi'
          have hjn := hj'.1
          refine mem_image.mpr ⟨insert i (A.erase j), mem_filter.mpr ⟨hnew, ?_⟩, ?_⟩
          · exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hjn h.symm, hnA⟩)
          · ext x
            simp only [mem_erase, mem_insert]
            constructor
            · rintro ⟨hxn, h | ⟨hxj, hxA⟩⟩
              · exact Or.inl h
              · exact Or.inr ⟨hxj, hxn, hxA⟩
            · rintro (h | ⟨hxj, hxn, hxA⟩)
              · exact ⟨by omega, Or.inl h⟩
              · exact ⟨hxn, Or.inr ⟨hxj, hxA⟩⟩
        · exact noMatching_link hsh hsz hn hl hM
      have hcard : G.card = (G.filter (fun A => n' ∉ A)).card +
          ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n')).card := by
        rw [card_image_of_injOn]
        · have h := card_filter_add_card_filter_not (s := G) (p := fun A => n' ∈ A)
          rw [add_comm]
          exact h.symm
        · intro A hA A' hA' h
          have hA := (mem_filter.mp (mem_coe.mp hA)).2
          have hA' := (mem_filter.mp (mem_coe.mp hA')).2
          have h : A.erase n' = A'.erase n' := h
          rw [← insert_erase hA, ← insert_erase hA', h]
      have hsh0 : shadow (G.filter (fun A => n' ∉ A)) ⊆ shadow G :=
        shadow_monotone (filter_subset _ _)
      have hsh1 : (shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).image
          (fun B => insert n' B) ⊆ shadow G := by
        intro C hC
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
        obtain ⟨B', hB', a, ha, rfl⟩ := mem_shadow_iff.mp hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB'
        obtain ⟨hAG, hnA⟩ := mem_filter.mp hA
        have ha' := mem_erase.mp ha
        rw [mem_shadow_iff]
        refine ⟨A, hAG, a, ha'.2, ?_⟩
        ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hxa, hxA⟩
          by_cases hxn : x = n'
          · exact Or.inl hxn
          · exact Or.inr ⟨hxa, hxn, hxA⟩
        · rintro (h | ⟨hxa, hxn, hxA⟩)
          · rw [h]; exact ⟨fun h' => ha'.1 h'.symm, hnA⟩
          · exact ⟨hxa, hxA⟩
      have hnB : ∀ B ∈ shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n')),
          n' ∉ B := by
        intro B hB
        obtain ⟨B', hB', a, ha, rfl⟩ := mem_shadow_iff.mp hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hB'
        intro h
        exact notMem_erase n' A (mem_of_mem_erase h)
      have hdisj : Disjoint (shadow (G.filter (fun A => n' ∉ A)))
          ((shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).image
          (fun B => insert n' B)) := by
        rw [disjoint_left]
        intro C hC0 hC1
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hC1
        obtain ⟨A, hA, a, ha, hAB⟩ := mem_shadow_iff.mp hC0
        have hnA := (mem_filter.mp hA).2
        have h : n' ∈ A.erase a := by rw [hAB]; exact mem_insert_self _ _
        exact hnA (mem_of_mem_erase h)
      have hinj : ((shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).image
          (fun B => insert n' B)).card =
          (shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).card := by
        apply card_image_of_injOn
        intro B hB B' hB' h
        have h : insert n' B = insert n' B' := h
        rw [← erase_insert (hnB B (mem_coe.mp hB)), h, erase_insert (hnB B' (mem_coe.mp hB'))]
      have hshadow : (shadow (G.filter (fun A => n' ∉ A))).card +
          (shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).card ≤
          (shadow G).card := by
        rw [← hinj, ← card_union_of_disjoint hdisj]
        exact card_le_card (union_subset hsh0 hsh1)
      calc G.card = _ := hcard
        _ ≤ s * (shadow (G.filter (fun A => n' ∉ A))).card +
            s * (shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).card :=
          Nat.add_le_add h0 h1
        _ = s * ((shadow (G.filter (fun A => n' ∉ A))).card +
            (shadow ((G.filter (fun A => n' ∈ A)).image (fun A => A.erase n'))).card) := by ring
        _ ≤ s * (shadow G).card := Nat.mul_le_mul_left s hshadow

/-- **Frankl's shadow theorem**: a family of `l`-sets with no `s+1` pairwise disjoint members
has at most `s` times as many members as its shadow. -/
theorem shadow_theorem (s l n : ℕ) (hl : 1 ≤ l) (G : Finset (Finset ℕ))
    (hsz : ∀ A ∈ G, A.card = l ∧ A ⊆ range n) (hM : NoMatching G (s + 1)) :
    G.card ≤ s * (shadow G).card := by
  obtain ⟨G', hsz', hM', hc, hsh, hS⟩ := exists_shifted G l n (s + 1) hsz hM
  calc G.card = G'.card := hc.symm
    _ ≤ s * (shadow G').card := shadow_aux s n l G' hl hsz' hS.isShifted hM'
    _ ≤ s * (shadow G).card := Nat.mul_le_mul_left s hsh

end Erdos1020
