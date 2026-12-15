import Submission.LargeN

/-!
# Shifting (compression) for families of finite subsets of `ℕ`

The `(i,j)`-shift (`UV.compression {i} {j}`) does not create matchings, preserves cardinality,
uniformity and the ground set, and does not increase the shadow.  Every family can be replaced
by a shifted one.
-/

namespace Erdos1020

open Finset

/-- move `j` to `i` if possible -/
def sh (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

lemma compress_eq_sh {i j : ℕ} (hij : i ≠ j) (A : Finset ℕ) :
    UV.compress {i} {j} A = sh i j A := by
  unfold UV.compress sh
  by_cases h : j ∈ A ∧ i ∉ A
  · rw [if_pos h, if_pos]
    · ext x
      simp only [Finset.sup_eq_union, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hx | hx, hxj⟩
        · exact Or.inr ⟨hxj, hx⟩
        · exact Or.inl hx
      · rintro (hx | ⟨hxj, hx⟩)
        · exact ⟨Or.inr hx, by rw [hx]; exact hij⟩
        · exact ⟨Or.inl hx, hxj⟩
    · exact ⟨Finset.disjoint_singleton_left.mpr h.2, by simpa using h.1⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨by simpa using h2, Finset.disjoint_singleton_left.mp h1⟩

/-- the `(i,j)`-shift of a family -/
def shift (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := UV.compression {i} {j} F

lemma mem_shift {i j : ℕ} (hij : i ≠ j) {F : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ shift i j F ↔ (A ∈ F ∧ sh i j A ∈ F) ∨ (A ∉ F ∧ ∃ B ∈ F, sh i j B = A) := by
  unfold shift
  rw [UV.mem_compression]
  simp only [compress_eq_sh hij]

lemma card_shift (i j : ℕ) (F : Finset (Finset ℕ)) : (shift i j F).card = F.card :=
  UV.card_compression _ _ _

lemma card_sh (i j : ℕ) (A : Finset ℕ) : (sh i j A).card = A.card := by
  unfold sh
  by_cases h : j ∈ A ∧ i ∉ A
  · rw [if_pos h, Finset.card_insert_of_notMem, Finset.card_erase_of_mem h.1]
    · have := Finset.card_pos.mpr ⟨j, h.1⟩
      omega
    · exact fun hi => h.2 (Finset.mem_of_mem_erase hi)
  · rw [if_neg h]

lemma sh_subset_range {i j n : ℕ} (hij : i < j) {A : Finset ℕ} (hA : A ⊆ Finset.range n) :
    sh i j A ⊆ Finset.range n := by
  unfold sh
  by_cases h : j ∈ A ∧ i ∉ A
  · rw [if_pos h]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have := Finset.mem_range.mp (hA h.1)
      exact Finset.mem_range.mpr (by omega)
    · exact hA (Finset.mem_of_mem_erase hx)
  · rw [if_neg h]; exact hA

lemma pairwiseDisjoint_insert' {α : Type*} [DecidableEq α] {ℳ : Finset (Finset α)}
    {A : Finset α} (hℳ : (ℳ : Set (Finset α)).PairwiseDisjoint id)
    (hA : ∀ B ∈ ℳ, Disjoint A B) :
    ((insert A ℳ : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
  rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
  exact ⟨hℳ, fun B hB _ => hA B (Finset.mem_coe.mp hB)⟩

/-- Shifting does not create matchings. -/
lemma noMatching_shift {i j : ℕ} (hij : i ≠ j) {F : Finset (Finset ℕ)} {t : ℕ}
    (hM : NoMatching F t) : NoMatching (shift i j F) t := by
  classical
  intro ℳ hℳ hcard hdisj
  by_cases hall : ∀ B ∈ ℳ, B ∈ F
  · exact hM ℳ hall hcard hdisj
  · push Not at hall
    obtain ⟨B₁, hB₁ℳ, hB₁F⟩ := hall
    rcases (mem_shift hij).mp (hℳ hB₁ℳ) with ⟨h, -⟩ | ⟨-, A₁, hA₁F, hA₁⟩
    · exact absurd h hB₁F
    have hmoved : j ∈ A₁ ∧ i ∉ A₁ := by
      by_contra hnot
      unfold sh at hA₁
      rw [if_neg hnot] at hA₁
      exact hB₁F (hA₁ ▸ hA₁F)
    have hB₁eq : B₁ = insert i (A₁.erase j) := by
      rw [← hA₁]; unfold sh; rw [if_pos hmoved]
    have hiB₁ : i ∈ B₁ := by rw [hB₁eq]; exact Finset.mem_insert_self _ _
    have hother : ∀ B ∈ ℳ, B ≠ B₁ → i ∉ B ∧ B ∈ F := by
      intro B hB hne
      have hd : Disjoint B B₁ := hdisj hB hB₁ℳ hne
      have hiB : i ∉ B := fun h => Finset.disjoint_left.mp hd h hiB₁
      refine ⟨hiB, ?_⟩
      rcases (mem_shift hij).mp (hℳ hB) with ⟨h, -⟩ | ⟨-, C, hCF, hC⟩
      · exact h
      · unfold sh at hC
        by_cases hm : j ∈ C ∧ i ∉ C
        · rw [if_pos hm] at hC
          exact absurd (hC ▸ Finset.mem_insert_self _ _) hiB
        · rw [if_neg hm] at hC
          exact hC ▸ hCF
    have hA₁sub : ∀ x ∈ A₁, x ∈ B₁ ∨ x = j := by
      intro x hx
      by_cases hxj : x = j
      · exact Or.inr hxj
      · left; rw [hB₁eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩)
    by_cases hj : ∃ B₂ ∈ ℳ, B₂ ≠ B₁ ∧ j ∈ B₂
    · obtain ⟨B₂, hB₂ℳ, hB₂ne, hjB₂⟩ := hj
      obtain ⟨hiB₂, hB₂F⟩ := hother B₂ hB₂ℳ hB₂ne
      have hB₂' : insert i (B₂.erase j) ∈ F := by
        rcases (mem_shift hij).mp (hℳ hB₂ℳ) with ⟨-, h⟩ | ⟨h, -⟩
        · unfold sh at h; rwa [if_pos ⟨hjB₂, hiB₂⟩] at h
        · exact absurd hB₂F h
      have hB₂'sub : ∀ x ∈ insert i (B₂.erase j), x = i ∨ (x ≠ j ∧ x ∈ B₂) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_erase.mp h)
      have hrest : ∀ B ∈ (ℳ.erase B₁).erase B₂, B ∈ ℳ ∧ B ≠ B₁ ∧ B ≠ B₂ := by
        intro B hB
        have h1 := Finset.mem_erase.mp hB
        have h2 := Finset.mem_erase.mp h1.2
        exact ⟨h2.2, h2.1, h1.1⟩
      have hrestij : ∀ B ∈ (ℳ.erase B₁).erase B₂,
          i ∉ B ∧ j ∉ B ∧ Disjoint B B₁ ∧ Disjoint B B₂ := by
        intro B hB
        obtain ⟨hBℳ, hne1, hne2⟩ := hrest B hB
        have hd1 : Disjoint B B₁ := hdisj hBℳ hB₁ℳ hne1
        have hd2 : Disjoint B B₂ := hdisj hBℳ hB₂ℳ hne2
        exact ⟨fun h => Finset.disjoint_left.mp hd1 h hiB₁,
          fun h => Finset.disjoint_left.mp hd2 h hjB₂, hd1, hd2⟩
      have hd12 : Disjoint B₁ B₂ := hdisj hB₁ℳ hB₂ℳ (Ne.symm hB₂ne)
      refine hM (insert A₁ (insert (insert i (B₂.erase j)) ((ℳ.erase B₁).erase B₂))) ?_ ?_ ?_
      · intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hA₁F
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hB₂'
        · exact (hother B (hrest B hB).1 (hrest B hB).2.1).2
      · have hn1 : insert i (B₂.erase j) ∉ (ℳ.erase B₁).erase B₂ := by
          intro h
          exact (hrestij _ h).1 (Finset.mem_insert_self _ _)
        have hn2 : A₁ ∉ insert (insert i (B₂.erase j)) ((ℳ.erase B₁).erase B₂) := by
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · have hj' : j ∈ insert i (B₂.erase j) := h ▸ hmoved.1
            rcases hB₂'sub j hj' with h' | h'
            · exact hij h'.symm
            · exact h'.1 rfl
          · exact (hrestij _ h).2.1 hmoved.1
        rw [Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1]
        have hc1 : (ℳ.erase B₁).card = ℳ.card - 1 := Finset.card_erase_of_mem hB₁ℳ
        have hc2 : ((ℳ.erase B₁).erase B₂).card = (ℳ.erase B₁).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hB₂ne, hB₂ℳ⟩)
        have hpos : 2 ≤ ℳ.card := by
          have hsub : ({B₁, B₂} : Finset (Finset ℕ)) ⊆ ℳ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hB₁ℳ
            · rw [Finset.mem_singleton.mp hx]; exact hB₂ℳ
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_pair (Ne.symm hB₂ne)] at hle
        omega
      · apply pairwiseDisjoint_insert'
        · apply pairwiseDisjoint_insert'
          · exact hdisj.subset (fun B hB => Finset.mem_coe.mpr (hrest B (Finset.mem_coe.mp hB)).1)
          · intro B hB
            rw [Finset.disjoint_left]
            intro x hx hxB
            rcases hB₂'sub x hx with h | h
            · exact (hrestij B hB).1 (h ▸ hxB)
            · exact Finset.disjoint_left.mp (hrestij B hB).2.2.2 hxB h.2
        · intro B hB
          rw [Finset.disjoint_left]
          intro x hx hxB
          rcases Finset.mem_insert.mp hB with rfl | hB
          · rcases hA₁sub x hx with h1 | h1 <;> rcases hB₂'sub x hxB with h2 | h2
            · exact hmoved.2 (h2 ▸ hx)
            · exact Finset.disjoint_left.mp hd12 h1 h2.2
            · exact hij (h2.symm.trans h1)
            · exact h2.1 h1
          · rcases hA₁sub x hx with h1 | h1
            · exact Finset.disjoint_left.mp (hrestij B hB).2.2.1 hxB h1
            · exact (hrestij B hB).2.1 (h1 ▸ hxB)
    · push Not at hj
      refine hM (insert A₁ (ℳ.erase B₁)) ?_ ?_ ?_
      · intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hA₁F
        · exact (hother B (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB)).2
      · have hn : A₁ ∉ ℳ.erase B₁ := by
          intro h
          exact hj A₁ (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h) hmoved.1
        rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hB₁ℳ]
        have := Finset.card_pos.mpr ⟨B₁, hB₁ℳ⟩
        omega
      · apply pairwiseDisjoint_insert'
        · exact hdisj.subset (fun B hB => Finset.mem_coe.mpr
            (Finset.mem_of_mem_erase (Finset.mem_coe.mp hB)))
        · intro B hB
          rw [Finset.disjoint_left]
          intro x hx hxB
          have hBℳ := Finset.mem_of_mem_erase hB
          have hBne := Finset.ne_of_mem_erase hB
          rcases hA₁sub x hx with h1 | h1
          · exact Finset.disjoint_left.mp (hdisj hBℳ hB₁ℳ hBne) hxB h1
          · exact hj B hBℳ hBne (h1 ▸ hxB)

/-- weight of a family -/
def wt (F : Finset (Finset ℕ)) : ℕ := ∑ A ∈ F, ∑ a ∈ A, a

lemma sum_sh_lt {i j : ℕ} (hij : i < j) {A : Finset ℕ} (h : sh i j A ≠ A) :
    ∑ a ∈ sh i j A, a < ∑ a ∈ A, a := by
  unfold sh at h ⊢
  by_cases hm : j ∈ A ∧ i ∉ A
  · rw [if_pos hm]
    rw [Finset.sum_insert (fun hi => hm.2 (Finset.mem_of_mem_erase hi))]
    have := Finset.add_sum_erase A (fun x => x) hm.1
    omega
  · rw [if_neg hm] at h
    exact absurd rfl h

lemma wt_shift_lt {i j : ℕ} (hij : i < j) {F : Finset (Finset ℕ)} (h : shift i j F ≠ F) :
    wt (shift i j F) < wt F := by
  classical
  have hne : i ≠ j := by omega
  set S := F.filter (fun a => UV.compress {i} {j} a ∈ F) with hS
  set M := F.filter (fun a => UV.compress {i} {j} a ∉ F) with hM
  have hN : (F.image (UV.compress {i} {j})).filter (fun a => a ∉ F)
      = M.image (UV.compress {i} {j}) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image, hM]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hb⟩
      exact ⟨a, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hb⟩
  have hshift : shift i j F = S ∪ M.image (UV.compress {i} {j}) := by
    unfold shift UV.compression
    rw [hN]
  have hdisj : Disjoint S (M.image (UV.compress {i} {j})) := by
    rw [← hN]
    exact UV.compress_disjoint
  have hMne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h
    rw [hshift, hemp, Finset.image_empty, Finset.union_empty, hS]
    apply Finset.filter_true_of_mem
    intro a ha
    by_contra hc
    have hin : a ∈ M := Finset.mem_filter.mpr ⟨ha, hc⟩
    rw [hemp] at hin
    exact absurd hin (Finset.notMem_empty a)
  unfold wt
  rw [hshift, Finset.sum_union hdisj, Finset.sum_image UV.compress_injOn]
  have hF : ∑ A ∈ F, ∑ a ∈ A, a = ∑ A ∈ S, ∑ a ∈ A, a + ∑ A ∈ M, ∑ a ∈ A, a := by
    rw [hS, hM, Finset.sum_filter_add_sum_filter_not]
  rw [hF]
  apply Nat.add_lt_add_left
  apply Finset.sum_lt_sum_of_nonempty hMne
  intro A hA
  have hA' := Finset.mem_filter.mp hA
  rw [compress_eq_sh hne]
  apply sum_sh_lt hij
  intro heq
  apply hA'.2
  rw [compress_eq_sh hne, heq]
  exact hA'.1

lemma card_shadow_shift_le (i j : ℕ) (F : Finset (Finset ℕ)) :
    (Finset.shadow (shift i j F)).card ≤ (Finset.shadow F).card := by
  have h := UV.shadow_compression_subset_compression_shadow (𝒜 := F) {i} {j} (by
    intro x hx
    refine ⟨j, Finset.mem_singleton_self j, ?_⟩
    rw [Finset.mem_singleton.mp hx]
    simp only [Finset.erase_singleton]
    exact UV.isCompressed_self _ _)
  exact le_trans (Finset.card_le_card h) (le_of_eq (UV.card_compression _ _ _))

/-- A family is shifted if all `(i,j)`-shifts with `i < j` fix it. -/
def Shifted (F : Finset (Finset ℕ)) : Prop := ∀ i j, i < j → shift i j F = F

lemma shift_uniform {i j n k : ℕ} (hij : i < j) {F : Finset (Finset ℕ)}
    (hF : ∀ A ∈ F, A.card = k ∧ A ⊆ Finset.range n) :
    ∀ A ∈ shift i j F, A.card = k ∧ A ⊆ Finset.range n := by
  intro A hA
  rcases (mem_shift (by omega)).mp hA with ⟨h, -⟩ | ⟨-, B, hB, rfl⟩
  · exact hF A h
  · exact ⟨by rw [card_sh]; exact (hF B hB).1, sh_subset_range hij (hF B hB).2⟩

/-- Every uniform family on `range n` without a `t`-matching can be replaced by a shifted one
of the same size, with no larger shadow. -/
theorem exists_shifted (F : Finset (Finset ℕ)) (k n t : ℕ)
    (hF : ∀ A ∈ F, A.card = k ∧ A ⊆ Finset.range n) (hM : NoMatching F t) :
    ∃ G : Finset (Finset ℕ), (∀ A ∈ G, A.card = k ∧ A ⊆ Finset.range n) ∧ NoMatching G t ∧
      G.card = F.card ∧ (Finset.shadow G).card ≤ (Finset.shadow F).card ∧ Shifted G := by
  classical
  let P : Finset (Finset ℕ) → Prop := fun G =>
    (∀ A ∈ G, A.card = k ∧ A ⊆ Finset.range n) ∧ NoMatching G t ∧
      G.card = F.card ∧ (Finset.shadow G).card ≤ (Finset.shadow F).card
  let cand := ((Finset.range n).powerset.powerset).filter P
  have hmemcand : ∀ G, P G → G ∈ cand := by
    intro G hG
    refine Finset.mem_filter.mpr ⟨?_, hG⟩
    rw [Finset.mem_powerset]
    intro A hA
    exact Finset.mem_powerset.mpr (hG.1 A hA).2
  have hFc : F ∈ cand := hmemcand F ⟨hF, hM, rfl, le_rfl⟩
  obtain ⟨G, hG, hmin⟩ := Finset.exists_min_image cand wt ⟨F, hFc⟩
  have hPG : P G := (Finset.mem_filter.mp hG).2
  refine ⟨G, hPG.1, hPG.2.1, hPG.2.2.1, hPG.2.2.2, ?_⟩
  intro i j hij
  by_contra hne
  have hlt := wt_shift_lt hij hne
  have hP' : P (shift i j G) := ⟨shift_uniform hij hPG.1, noMatching_shift (by omega) hPG.2.1,
    by rw [card_shift]; exact hPG.2.2.1, le_trans (card_shadow_shift_le i j G) hPG.2.2.2⟩
  have := hmin _ (hmemcand _ hP')
  omega

lemma Shifted.mem_of_shift {F : Finset (Finset ℕ)} (hF : Shifted F) {A : Finset ℕ} (hA : A ∈ F)
    {i j : ℕ} (hij : i < j) (hj : j ∈ A) (hi : i ∉ A) : insert i (A.erase j) ∈ F := by
  have h := hF i j hij
  have hA' : A ∈ shift i j F := by rw [h]; exact hA
  rcases (mem_shift (by omega)).mp hA' with ⟨-, h2⟩ | ⟨h2, -⟩
  · unfold sh at h2
    rwa [if_pos ⟨hj, hi⟩] at h2
  · exact absurd hA h2

end Erdos1020
