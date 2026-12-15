import Submission.CrossDep

/-!
# Erdős 1020: Frankl's range `n ≥ (2s+1)k - s`

In the notation of the Lean statement (`r` = uniformity, `k` = forbidden matching size) we prove
`erdos_1020` under the extra hypothesis `(2*k-1)*r ≤ n + (k-1)`.
(P. Frankl, *Improved bounds for Erdős' Matching Conjecture*, JCTA 2013.)
-/

namespace Erdos1020

open Finset

lemma card_pull {β : Type*} [Fintype β] [DecidableEq β] (e : β ↪ ℕ) (L : Finset (Finset ℕ))
    (hL : ∀ A ∈ L, ∀ x ∈ A, ∃ b, e b = x) :
    (univ.filter (fun B : Finset β => B.map e ∈ L)).card = L.card := by
  apply Finset.card_bij (fun B _ => B.map e)
  · intro B hB
    exact (mem_filter.mp hB).2
  · intro B _ B' _ h
    exact Finset.map_injective e h
  · intro A hA
    have hmap : (univ.filter (fun b => e b ∈ A)).map e = A := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro hx
        obtain ⟨b, rfl⟩ := hL A hA x hx
        exact ⟨b, hx, rfl⟩
    exact ⟨_, mem_filter.mpr ⟨mem_univ _, by rw [hmap]; exact hA⟩, hmap⟩

lemma star_count (s k n : ℕ) (hk : 1 ≤ k) (hsn : s + 1 ≤ n) (F2 : Finset (Finset ℕ))
    (hF2 : ∀ A ∈ F2, A.card = k ∧ A ⊆ range n ∧ 2 ≤ (A ∩ range (s + 1)).card) :
    F2.card + s * (n - (s + 1)).choose (k - 1) ≤ n.choose k - (n - s).choose k := by
  have hinjP : Set.InjOn (fun p : ℕ × Finset ℕ => insert p.1 p.2)
      ((range s ×ˢ powersetCard (k - 1) (Ico (s + 1) n) : Finset (ℕ × Finset ℕ)) :
        Set (ℕ × Finset ℕ)) := by
    rintro ⟨i, B⟩ hp ⟨i', B'⟩ hp' h
    have hp1 := mem_product.mp (mem_coe.mp hp)
    have hp1' := mem_product.mp (mem_coe.mp hp')
    have hi : i < s := mem_range.mp hp1.1
    have hi' : i' < s := mem_range.mp hp1'.1
    have hB : ∀ x ∈ B, s + 1 ≤ x :=
      fun x hx => (mem_Ico.mp ((mem_powersetCard.mp hp1.2).1 hx)).1
    have hB' : ∀ x ∈ B', s + 1 ≤ x :=
      fun x hx => (mem_Ico.mp ((mem_powersetCard.mp hp1'.2).1 hx)).1
    have h : insert i B = insert i' B' := h
    have hii : i = i' := by
      have h1 : i ∈ insert i' B' := h ▸ mem_insert_self i B
      rcases mem_insert.mp h1 with h1 | h1
      · exact h1
      · have := hB' i h1; omega
    subst hii
    have hiB : i ∉ B := fun hx => by have := hB i hx; omega
    have hiB' : i ∉ B' := fun hx => by have := hB' i hx; omega
    have hBB : B = B' := by rw [← erase_insert hiB, h, erase_insert hiB']
    rw [hBB]
  have hcardP : ((range s ×ˢ powersetCard (k - 1) (Ico (s + 1) n)).image
      (fun p : ℕ × Finset ℕ => insert p.1 p.2)).card = s * (n - (s + 1)).choose (k - 1) := by
    rw [card_image_of_injOn hinjP, card_product, card_range, card_powersetCard, Nat.card_Ico]
  have hStar : (powersetCard k (range n) \ powersetCard k (Ico s n)).card =
      n.choose k - (n - s).choose k := by
    rw [card_sdiff_of_subset (powersetCard_mono (fun x hx => mem_range.mpr (mem_Ico.mp hx).2)),
      card_powersetCard, card_powersetCard, card_range, Nat.card_Ico]
  have hsub1 : F2 ⊆ powersetCard k (range n) \ powersetCard k (Ico s n) := by
    intro A hA
    obtain ⟨hAc, hAn, hA2⟩ := hF2 A hA
    rw [mem_sdiff, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨hAn, hAc⟩, ?_⟩
    rintro ⟨hAI, -⟩
    have hsub : A ∩ range (s + 1) ⊆ {s} := by
      intro x hx
      obtain ⟨hxA, hxr⟩ := mem_inter.mp hx
      have h1 := (mem_Ico.mp (hAI hxA)).1
      have h2 := mem_range.mp hxr
      exact mem_singleton.mpr (by omega)
    have h3 := card_le_card hsub
    rw [card_singleton] at h3
    omega
  have hsub2 : (range s ×ˢ powersetCard (k - 1) (Ico (s + 1) n)).image
      (fun p : ℕ × Finset ℕ => insert p.1 p.2) ⊆
      powersetCard k (range n) \ powersetCard k (Ico s n) := by
    intro A hA
    obtain ⟨⟨i, B⟩, hp, rfl⟩ := mem_image.mp hA
    obtain ⟨hi, hB⟩ := mem_product.mp hp
    have hi : i < s := mem_range.mp hi
    obtain ⟨hBsub, hBc⟩ := mem_powersetCard.mp hB
    have hiB : i ∉ B := fun hx => by have := (mem_Ico.mp (hBsub hx)).1; omega
    rw [mem_sdiff, mem_powersetCard, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with h | h
      · exact mem_range.mpr (by omega)
      · exact mem_range.mpr (mem_Ico.mp (hBsub h)).2
    · show (insert i B).card = k
      rw [card_insert_of_notMem hiB, hBc]; omega
    · rintro ⟨hAI, -⟩
      have := (mem_Ico.mp (hAI (mem_insert_self i B))).1
      omega
  have hdisj : Disjoint F2 ((range s ×ˢ powersetCard (k - 1) (Ico (s + 1) n)).image
      (fun p : ℕ × Finset ℕ => insert p.1 p.2)) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨⟨i, B⟩, hp, rfl⟩ := mem_image.mp hA'
    obtain ⟨hi, hB⟩ := mem_product.mp hp
    obtain ⟨hBsub, hBc⟩ := mem_powersetCard.mp hB
    have hA2 := (hF2 _ hA).2.2
    have hsub : insert i B ∩ range (s + 1) ⊆ {i} := by
      intro x hx
      obtain ⟨hxA, hxr⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with h | h
      · exact mem_singleton.mpr h
      · have h1 := (mem_Ico.mp (hBsub h)).1
        have h2 := mem_range.mp hxr
        omega
    have h3 := card_le_card hsub
    rw [card_singleton] at h3
    have hA2' : 2 ≤ (insert i B ∩ range (s + 1)).card := hA2
    omega
  calc F2.card + s * (n - (s + 1)).choose (k - 1)
      = (F2 ∪ (range s ×ˢ powersetCard (k - 1) (Ico (s + 1) n)).image
          (fun p : ℕ × Finset ℕ => insert p.1 p.2)).card := by
        rw [card_union_of_disjoint hdisj, hcardP]
    _ ≤ (powersetCard k (range n) \ powersetCard k (Ico s n)).card :=
        card_le_card (union_subset hsub1 hsub2)
    _ = n.choose k - (n - s).choose k := hStar

lemma card_three_parts (F : Finset (Finset ℕ)) (T : Finset ℕ) :
    F.card = (F.filter (fun A => (A ∩ T).card = 0)).card +
      (F.filter (fun A => (A ∩ T).card = 1)).card +
      (F.filter (fun A => 2 ≤ (A ∩ T).card)).card := by
  have h1 := card_filter_add_card_filter_not (s := F) (p := fun A => (A ∩ T).card = 0)
  have h2 := card_filter_add_card_filter_not (s := F.filter (fun A => ¬ (A ∩ T).card = 0))
    (p := fun A => (A ∩ T).card = 1)
  rw [filter_filter, filter_filter] at h2
  have e1 : F.filter (fun A => ¬ (A ∩ T).card = 0 ∧ (A ∩ T).card = 1) =
      F.filter (fun A => (A ∩ T).card = 1) := by
    apply filter_congr; intro A _; omega
  have e2 : F.filter (fun A => ¬ (A ∩ T).card = 0 ∧ ¬ (A ∩ T).card = 1) =
      F.filter (fun A => 2 ≤ (A ∩ T).card) := by
    apply filter_congr; intro A _; omega
  rw [e1, e2] at h2
  omega

lemma card_filter_one (F : Finset (Finset ℕ)) (T : Finset ℕ) :
    (F.filter (fun A => (A ∩ T).card = 1)).card =
      ∑ i ∈ T, (F.filter (fun A => A ∩ T = {i})).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun A : Finset ℕ => ∑ x ∈ A ∩ T, x)
    (s := F.filter (fun A => (A ∩ T).card = 1)) (t := T) (by
      intro A hA
      have hA' := (mem_filter.mp (mem_coe.mp hA)).2
      obtain ⟨x, hx⟩ := card_eq_one.mp hA'
      have hxT : x ∈ A ∩ T := by rw [hx]; exact mem_singleton_self x
      show (∑ y ∈ A ∩ T, y) ∈ (T : Set ℕ)
      rw [hx, sum_singleton]
      exact mem_coe.mpr (mem_inter.mp hxT).2)
  rw [hfib]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext A
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hAF, hA1⟩, hsum⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp hA1
    rw [hx, sum_singleton] at hsum
    exact ⟨hAF, by rw [hx, hsum]⟩
  · rintro ⟨hAF, hAi⟩
    exact ⟨⟨hAF, by rw [hAi, card_singleton]⟩, by rw [hAi, sum_singleton]⟩

/-- the link of `F` at `i` relative to `range (s+1)` -/
def link (F : Finset (Finset ℕ)) (s i : ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun A => A ∩ range (s + 1) = {i})).image (fun A => A.erase i)

lemma card_link (F : Finset (Finset ℕ)) (s i : ℕ) :
    (link F s i).card = (F.filter (fun A => A ∩ range (s + 1) = {i})).card := by
  unfold link
  apply card_image_of_injOn
  intro A hA A' hA' h
  have hmem : ∀ C ∈ F.filter (fun A => A ∩ range (s + 1) = {i}), i ∈ C := by
    intro C hC
    have h1 := (mem_filter.mp hC).2
    have h2 : i ∈ C ∩ range (s + 1) := by rw [h1]; exact mem_singleton_self i
    exact (mem_inter.mp h2).1
  have h : A.erase i = A'.erase i := h
  rw [← insert_erase (hmem A (mem_coe.mp hA)), ← insert_erase (hmem A' (mem_coe.mp hA')), h]

lemma mem_link_iff {F : Finset (Finset ℕ)} {s i : ℕ} (hi : i ≤ s) {B : Finset ℕ} :
    B ∈ link F s i ↔ insert i B ∈ F ∧ ∀ x ∈ B, s + 1 ≤ x := by
  unfold link
  constructor
  · intro hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    obtain ⟨hAF, hAT⟩ := mem_filter.mp hA
    have hiA : i ∈ A := by
      have h2 : i ∈ A ∩ range (s + 1) := by rw [hAT]; exact mem_singleton_self i
      exact (mem_inter.mp h2).1
    refine ⟨by rwa [insert_erase hiA], ?_⟩
    intro x hx
    obtain ⟨hxi, hxA⟩ := mem_erase.mp hx
    by_contra hlt
    have h2 : x ∈ A ∩ range (s + 1) := mem_inter.mpr ⟨hxA, mem_range.mpr (by omega)⟩
    rw [hAT] at h2
    exact hxi (mem_singleton.mp h2)
  · rintro ⟨hF, hB⟩
    have hiB : i ∉ B := fun h => by have := hB i h; omega
    refine mem_image.mpr ⟨insert i B, mem_filter.mpr ⟨hF, ?_⟩, erase_insert hiB⟩
    ext x
    simp only [mem_inter, mem_insert, mem_range, mem_singleton]
    constructor
    · rintro ⟨h | h, hlt⟩
      · exact h
      · have := hB x h; omega
    · intro h
      exact ⟨Or.inl h, by omega⟩

lemma frankl_A (s k n : ℕ) (hk : 1 ≤ k) (F : Finset (Finset ℕ))
    (hsz : ∀ A ∈ F, A.card = k ∧ A ⊆ range n) (hsh : IsShifted F)
    (hM : NoMatching F (s + 1)) :
    (F.filter (fun A => (A ∩ range (s + 1)).card = 0)).card ≤
      s * (F.filter (fun A => A ∩ range (s + 1) = {s})).card := by
  have h1 := shadow_theorem s k n hk (F.filter (fun A => (A ∩ range (s + 1)).card = 0))
    (fun A hA => hsz A (mem_filter.mp hA).1)
    (fun ℳ hℳ hc hpd => hM ℳ (hℳ.trans (filter_subset _ _)) hc hpd)
  refine le_trans h1 (Nat.mul_le_mul_left s ?_)
  have hfacts : ∀ B ∈ shadow (F.filter (fun A => (A ∩ range (s + 1)).card = 0)),
      insert s B ∈ F ∧ ∀ x ∈ B, s + 1 ≤ x := by
    intro B hB
    obtain ⟨A, hA, a, ha, rfl⟩ := mem_shadow_iff.mp hB
    obtain ⟨hAF, hA0⟩ := mem_filter.mp hA
    have hdisj : ∀ x ∈ A, s + 1 ≤ x := by
      intro x hx
      by_contra hlt
      have h2 : x ∈ A ∩ range (s + 1) := mem_inter.mpr ⟨hx, mem_range.mpr (by omega)⟩
      rw [card_eq_zero.mp hA0] at h2
      exact absurd h2 (notMem_empty x)
    have hsA : s ∉ A := fun h => by have := hdisj s h; omega
    exact ⟨hsh A hAF s a (by have := hdisj a ha; omega) ha hsA,
      fun x hx => hdisj x (mem_of_mem_erase hx)⟩
  apply card_le_card_of_injOn (fun B => insert s B)
  · intro B hB
    have hB' : B ∈ shadow (F.filter (fun A => (A ∩ range (s + 1)).card = 0)) := hB
    obtain ⟨hF, hx⟩ := hfacts B hB'
    have hgoal : insert s B ∈ F.filter (fun A => A ∩ range (s + 1) = {s}) := by
      refine mem_filter.mpr ⟨hF, ?_⟩
      ext x
      simp only [mem_inter, mem_insert, mem_range, mem_singleton]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact h
        · have := hx x h; omega
      · intro h
        exact ⟨Or.inl h, by omega⟩
    exact hgoal
  · intro B hB B' hB' h
    have hB1 : B ∈ shadow (F.filter (fun A => (A ∩ range (s + 1)).card = 0)) := hB
    have hB1' : B' ∈ shadow (F.filter (fun A => (A ∩ range (s + 1)).card = 0)) := hB'
    have hsB : s ∉ B := fun h => by have := (hfacts B hB1).2 s h; omega
    have hsB' : s ∉ B' := fun h => by have := (hfacts B' hB1').2 s h; omega
    have h : insert s B = insert s B' := h
    rw [← erase_insert hsB, h, erase_insert hsB']

lemma frankl_B (s k n : ℕ) (hk : 2 ≤ k) (hn : (2 * s + 1) * k ≤ n + s)
    (F : Finset (Finset ℕ)) (hsz : ∀ A ∈ F, A.card = k ∧ A ⊆ range n) (hsh : IsShifted F)
    (hM : NoMatching F (s + 1)) :
    ∑ i ∈ range s, (F.filter (fun A => A ∩ range (s + 1) = {i})).card +
      (s + 1) * (F.filter (fun A => A ∩ range (s + 1) = {s})).card ≤
      s * (n - (s + 1)).choose (k - 1) := by
  classical
  have hY : ∀ i ≤ s, ∀ B ∈ link F s i, ∀ x ∈ B, x ∈ Ico (s + 1) n := by
    intro i hi B hB x hx
    obtain ⟨hF, hB'⟩ := (mem_link_iff hi).mp hB
    have h1 := mem_range.mp ((hsz _ hF).2 (mem_insert_of_mem hx))
    exact mem_Ico.mpr ⟨hB' x hx, h1⟩
  have hcardL : ∀ i ≤ s, ∀ B ∈ link F s i, B.card = k - 1 := by
    intro i hi B hB
    obtain ⟨hF, hB'⟩ := (mem_link_iff hi).mp hB
    have hiB : i ∉ B := fun h => by have := hB' i h; omega
    have h1 := (hsz _ hF).1
    rw [card_insert_of_notMem hiB] at h1
    omega
  have hnestL : ∀ i j, i ≤ j → j ≤ s → link F s j ⊆ link F s i := by
    intro i j hij hjs B hB
    obtain ⟨hF, hB'⟩ := (mem_link_iff hjs).mp hB
    rw [mem_link_iff (hij.trans hjs)]
    refine ⟨?_, hB'⟩
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact hF
    · have hjB : j ∉ B := fun h => by have := hB' j h; omega
      have hiB : i ∉ B := fun h => by have := hB' i h; omega
      have h := hsh (insert j B) hF i j hlt (mem_insert_self j B)
        (fun h => by
          rcases mem_insert.mp h with h | h
          · omega
          · exact hiB h)
      rwa [erase_insert hjB] at h
  have hcrossL : ¬ ∃ D : ℕ → Finset ℕ, (∀ i ≤ s, D i ∈ link F s i) ∧
      (∀ i ≤ s, ∀ j ≤ s, i ≠ j → Disjoint (D i) (D j)) := by
    rintro ⟨D, hD, hDd⟩
    have hDF : ∀ i ≤ s, insert i (D i) ∈ F ∧ ∀ x ∈ D i, s + 1 ≤ x :=
      fun i hi => (mem_link_iff hi).mp (hD i hi)
    have hdisj : ∀ i ≤ s, ∀ j ≤ s, i ≠ j → Disjoint (insert i (D i)) (insert j (D j)) := by
      intro i hi j hj hne
      rw [disjoint_insert_left, disjoint_insert_right]
      refine ⟨?_, ?_, hDd i hi j hj hne⟩
      · intro h
        rcases mem_insert.mp h with h | h
        · exact hne h
        · have := (hDF j hj).2 i h; omega
      · intro h
        have := (hDF i hi).2 j h; omega
    have hinj : Set.InjOn (fun i => insert i (D i)) (range (s + 1) : Set ℕ) := by
      intro i hi j hj h
      by_contra hne
      have hi' : i ≤ s := by have := mem_range.mp (mem_coe.mp hi); omega
      have hj' : j ≤ s := by have := mem_range.mp (mem_coe.mp hj); omega
      have hd := hdisj i hi' j hj' hne
      have h : insert i (D i) = insert j (D j) := h
      rw [h] at hd
      exact (insert_ne_empty j (D j)) ((disjoint_self_iff_empty _).mp hd)
    apply hM ((range (s + 1)).image (fun i => insert i (D i)))
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      exact (hDF i (by have := mem_range.mp hi; omega)).1
    · rw [card_image_of_injOn hinj, card_range]
    · intro A hA A' hA' hne
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_coe.mp hA)
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_coe.mp hA')
      exact hdisj i (by have := mem_range.mp hi; omega) j (by have := mem_range.mp hj; omega)
        (fun h => hne (by rw [h]))
  -- pull back to the subtype
  let e : {x // x ∈ Ico (s + 1) n} ↪ ℕ := Function.Embedding.subtype _
  have hGcard : ∀ i ≤ s, (univ.filter
      (fun B : Finset {x // x ∈ Ico (s + 1) n} => B.map e ∈ link F s i)).card =
      (link F s i).card := by
    intro i hi
    apply card_pull e
    intro A hA x hx
    exact ⟨⟨x, hY i hi A hA x hx⟩, rfl⟩
  have hmain := cross_weighted (α := {x // x ∈ Ico (s + 1) n}) s (k - 1) (by omega)
    (by
      rw [Fintype.card_coe, Nat.card_Ico]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h1 : (2 * s + 1) * (k' + 1) = (2 * s + 1) * k' + (2 * s + 1) := by ring
      rw [Nat.add_sub_cancel]
      omega)
    (fun i => univ.filter (fun B : Finset {x // x ∈ Ico (s + 1) n} => B.map e ∈ link F s i))
    (fun i hi B hB => by
      have h1 := hcardL i hi _ (mem_filter.mp hB).2
      rwa [card_map] at h1)
    (fun i j hij hjs B hB => by
      rw [mem_filter] at hB ⊢
      exact ⟨hB.1, hnestL i j hij hjs hB.2⟩)
    (by
      rintro ⟨D, hD, hDd⟩
      apply hcrossL
      refine ⟨fun i => (D i).map e, fun i hi => (mem_filter.mp (hD i hi)).2,
        fun i hi j hj hne => ?_⟩
      exact (disjoint_map e).mpr (hDd i hi j hj hne))
  rw [Fintype.card_coe, Nat.card_Ico] at hmain
  rw [sum_congr rfl (fun i hi => hGcard i (mem_range.mp hi).le), hGcard s le_rfl] at hmain
  rw [sum_congr rfl (fun i _ => card_link F s i), card_link F s s] at hmain
  exact hmain

/-- Frankl's theorem for shifted families on `ℕ`. -/
theorem frankl_shifted (s k n : ℕ) (hk : 2 ≤ k) (hn : (2 * s + 1) * k ≤ n + s)
    (F : Finset (Finset ℕ)) (hsz : ∀ A ∈ F, A.card = k ∧ A ⊆ range n) (hsh : IsShifted F)
    (hM : NoMatching F (s + 1)) : F.card ≤ n.choose k - (n - s).choose k := by
  have hsn : s + 1 ≤ n := by
    have h1 : (2 * s + 1) * 2 ≤ (2 * s + 1) * k := Nat.mul_le_mul_left _ hk
    omega
  have hP := card_three_parts F (range (s + 1))
  have hA := frankl_A s k n (by omega) F hsz hsh hM
  have hB := frankl_B s k n hk hn F hsz hsh hM
  have hC := card_filter_one F (range (s + 1))
  rw [sum_range_succ] at hC
  have hS := star_count s k n (by omega) hsn
    (F.filter (fun A => 2 ≤ (A ∩ range (s + 1)).card))
    (fun A hA => ⟨(hsz A (mem_filter.mp hA).1).1, (hsz A (mem_filter.mp hA).1).2,
      (mem_filter.mp hA).2⟩)
  have e : (s + 1) * (F.filter (fun A => A ∩ range (s + 1) = {s})).card =
      s * (F.filter (fun A => A ∩ range (s + 1) = {s})).card +
        (F.filter (fun A => A ∩ range (s + 1) = {s})).card := by ring
  omega

/-- Frankl's theorem on `ℕ` (no shiftedness assumption). -/
theorem frankl_nat (s k n : ℕ) (hk : 2 ≤ k) (hn : (2 * s + 1) * k ≤ n + s)
    (F : Finset (Finset ℕ)) (hsz : ∀ A ∈ F, A.card = k ∧ A ⊆ range n)
    (hM : NoMatching F (s + 1)) : F.card ≤ n.choose k - (n - s).choose k := by
  obtain ⟨G, hszG, hMG, hc, -, hS⟩ := exists_shifted F k n (s + 1) hsz hM
  rw [← hc]
  exact frankl_shifted s k n hk hn G hszG hS.isShifted hMG

/-- Frankl's theorem for families on `Fin n`. -/
theorem frankl_fin (s k n : ℕ) (hk : 2 ≤ k) (hn : (2 * s + 1) * k ≤ n + s)
    (𝒜 : Finset (Finset (Fin n))) (hsz : ∀ A ∈ 𝒜, A.card = k)
    (hM : ∀ ℳ ⊆ 𝒜, ℳ.card = s + 1 → ¬ (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝒜.card ≤ n.choose k - (n - s).choose k := by
  classical
  let e : Fin n ↪ ℕ := Fin.valEmbedding
  have hinj : Function.Injective (fun A : Finset (Fin n) => A.map e) := Finset.map_injective e
  have hcard : (𝒜.image (fun A => A.map e)).card = 𝒜.card := card_image_of_injective _ hinj
  rw [← hcard]
  apply frankl_nat s k n hk hn
  · intro A hA
    obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
    refine ⟨by rw [card_map]; exact hsz A' hA', ?_⟩
    intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact mem_range.mpr y.isLt
  · intro ℳ hℳ hc hpd
    apply hM (𝒜.filter (fun A => A.map e ∈ ℳ))
    · exact filter_subset _ _
    · rw [← hc]
      apply Finset.card_bij (fun A _ => A.map e)
      · intro A hA; exact (mem_filter.mp hA).2
      · intro A _ A' _ h; exact hinj h
      · intro B hB
        obtain ⟨A, hA, rfl⟩ := mem_image.mp (hℳ hB)
        exact ⟨A, mem_filter.mpr ⟨hA, hB⟩, rfl⟩
    · intro A hA A' hA' hne
      have hA1 := (mem_filter.mp (mem_coe.mp hA)).2
      have hA1' := (mem_filter.mp (mem_coe.mp hA')).2
      have hd := hpd (mem_coe.mpr hA1) (mem_coe.mpr hA1') (fun h => hne (hinj h))
      exact (disjoint_map e).mp hd

/-- Erdős 1020 in Frankl's range `n ≥ (2k-1)r - (k-1)`. -/
theorem erdos_1020_frankl (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n)
    (hn : (2 * k - 1) * r ≤ n + (k - 1)) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  apply le_antisymm
  · refine le_trans ?_ (le_max_right _ _)
    apply f_le
    intro 𝒜 hsz hM
    obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
    have h := frankl_fin s r n (by omega) (by
      have h1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
      rw [h1] at hn
      simpa using hn) 𝒜 hsz hM
    have h3 : 3 * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right _ hr
    have e : n - (s + 1) + 1 = n - s := by omega
    rw [e]
    exact h
  · exact lower_bound r hr n k hk hrk

end Erdos1020
