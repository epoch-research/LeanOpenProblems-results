import FormalConjecturesUtil

/-!
# Erdős Problem 20

*References:*
* [erdosproblems.com/20](https://www.erdosproblems.com/20)
* [Wikipedia](https://en.wikipedia.org/wiki/Sunflower_(mathematics))
* [ErRa60] Erdős, Paul and Rado, Richard. Intersection theorems for systems of sets.
  J. London Math. Soc. 35 (1960), 85--90.

-/
namespace Erdos20

/--
Let $f(n,k)$ be minimal such that every $F$ family of $n$-uniform sets with $|F| \ge f(n,k)$
contains a $k$-sunflower.
-/
noncomputable def f (n k : ℕ) : ℕ :=
  sInf {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ f ∈ F, f.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S}

lemma isSunflower_pair {α : Type*} (A B : Set α) : IsSunflower ({A, B} : Set (Set α)) := by
  refine ⟨A ∩ B, ?_⟩
  intro X hX Y hY hXY
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · exact (hXY rfl).elim
  · rfl
  · exact Set.inter_comm _ _
  · exact (hXY rfl).elim

lemma isSunflower_image_union {α : Type*} {S' : Set (Set α)} {T : Set α}
    (hS' : IsSunflower S') : IsSunflower ((fun B ↦ B ∪ T) '' S') := by
  rcases hS' with ⟨K', hK'⟩
  refine ⟨K' ∪ T, ?_⟩
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
  have hBne : B₁ ≠ B₂ := by
    intro h
    subst h
    exact hne rfl
  have hinter : B₁ ∩ B₂ = K' := hK' hB₁ hB₂ hBne
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, ← hinter]
  tauto

lemma isSunflower_of_subset {α : Type*} {S F : Set (Set α)} (hSF : S ⊆ F) (hF : IsSunflower F) :
    IsSunflower S := by
  rcases hF with ⟨K, hK⟩
  exact ⟨K, hK.mono hSF⟩

lemma isSunflower_of_ncard_eq_one {α : Type*} {F : Set (Set α)} (hF : ∀ A ∈ F, A.ncard = 1) :
    IsSunflower F := by
  refine ⟨∅, ?_⟩
  intro A hA B hB hAB
  obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (hF A hA)
  obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp (hF B hB)
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl rfl
  exact hAB rfl

lemma f_le_of_forall {n k m : ℕ}
    (hm : ∀ {α : Type} (F : Set (Set α)),
      ((∀ f ∈ F, f.ncard = n) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S) :
    f n k ≤ m :=
  Nat.sInf_le hm

lemma f_zero_le (n : ℕ) : f n 0 ≤ 0 := by
  apply f_le_of_forall
  intro α F _
  exact ⟨∅, Set.empty_subset F, Set.ncard_empty (Set α), isSunflower_empty⟩

lemma f_one_le (n : ℕ) : f n 1 ≤ 1 := by
  apply f_le_of_forall
  intro α F ⟨_, hcard⟩
  have hne : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  rcases hne with ⟨A, hA⟩
  exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton A, isSunflower_singleton A⟩

lemma f_two_le (n : ℕ) : f n 2 ≤ 2 := by
  apply f_le_of_forall
  intro α F ⟨_, hcard⟩
  have hF : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have h1 : 1 < F.ncard := by omega
  obtain ⟨A, B, hA, hB, hAB⟩ := (Set.one_lt_ncard_iff hF).mp h1
  refine ⟨{A, B}, ?_, Set.ncard_pair hAB, isSunflower_pair A B⟩
  intro X hX
  rcases hX with rfl | rfl <;> assumption

lemma f_one_left_le (k : ℕ) : f 1 k ≤ k := by
  apply f_le_of_forall
  intro α F ⟨hunif, hcard⟩
  obtain ⟨S, hSF, hScard⟩ := Set.exists_subset_card_eq hcard
  exact ⟨S, hSF, hScard, isSunflower_of_subset hSF (isSunflower_of_ncard_eq_one hunif)⟩

/-- The link of `T` in `F`: sets in `F` containing `T`, with `T` removed. -/
def link {α : Type*} (F : Set (Set α)) (T : Set α) : Set (Set α) :=
  (fun A ↦ A \ T) '' {A ∈ F | T ⊆ A}

lemma injOn_diff_of_subset {α : Type*} (F : Set (Set α)) (T : Set α) :
    Set.InjOn (fun A ↦ A \ T) {A ∈ F | T ⊆ A} := by
  intro A₁ ⟨_, hT₁⟩ A₂ ⟨_, hT₂⟩ hdiff
  have h1 : A₁ \ T ∪ T = A₂ \ T ∪ T := congrArg (· ∪ T) hdiff
  rwa [Set.sdiff_union_of_subset hT₁, Set.sdiff_union_of_subset hT₂] at h1

lemma ncard_link {α : Type*} (F : Set (Set α)) (T : Set α) :
    (link F T).ncard = {A ∈ F | T ⊆ A}.ncard :=
  (injOn_diff_of_subset F T).ncard_image

lemma ncard_mem_link {α : Type*} {F : Set (Set α)} {T : Set α} {n : ℕ} (hn : n > 0)
    (hunif : ∀ A ∈ F, A.ncard = n) {B : Set α} (hB : B ∈ link F T) :
    B.ncard = n - T.ncard := by
  rcases hB with ⟨A, ⟨hAF, hTA⟩, rfl⟩
  have hAn : A.ncard = n := hunif A hAF
  have hAfin : A.Finite := Set.finite_of_ncard_pos (by omega)
  dsimp only
  rw [Set.ncard_sdiff hTA (hAfin.subset hTA), hAn]

lemma exists_sunflower_of_link {α : Type*} {F : Set (Set α)} {T : Set α} {k : ℕ}
    (h : ∃ S' ⊆ link F T, S'.ncard = k ∧ IsSunflower S') :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  rcases h with ⟨S', hS'link, hS'card, hS'sun⟩
  refine ⟨(fun B ↦ B ∪ T) '' S', ?_, ?_, isSunflower_image_union hS'sun⟩
  · rintro _ ⟨B, hBS', rfl⟩
    obtain ⟨A, ⟨hAF, hTA⟩, rfl⟩ := hS'link hBS'
    dsimp only
    rw [Set.sdiff_union_of_subset hTA]
    exact hAF
  · have hinj : Set.InjOn (fun B ↦ B ∪ T) S' := by
      intro B₁ hB₁ B₂ hB₂ h_eq
      obtain ⟨A₁, _, rfl⟩ := hS'link hB₁
      obtain ⟨A₂, _, rfl⟩ := hS'link hB₂
      have h1 : (A₁ \ T ∪ T) \ T = (A₂ \ T ∪ T) \ T := congrArg (· \ T) h_eq
      simpa using h1
    rw [hinj.ncard_image, hS'card]

lemma ncard_filter_subset_eq_n_le_one {α : Type*} {F : Set (Set α)} {T : Set α} {n : ℕ}
    (hn : n > 0) (hunif : ∀ A ∈ F, A.ncard = n) (hT : T.ncard = n) :
    {A ∈ F | T ⊆ A}.ncard ≤ 1 := by
  by_cases hne : {A ∈ F | T ⊆ A}.Nonempty
  · rcases hne with ⟨A₀, hA₀F, hTA₀⟩
    have hA₀fin : A₀.Finite := Set.finite_of_ncard_pos (by rw [hunif A₀ hA₀F]; exact hn)
    have hsub : {A ∈ F | T ⊆ A} ⊆ {T} := by
      intro A ⟨hAF, hTA⟩
      have hAfin : A.Finite := Set.finite_of_ncard_pos (by rw [hunif A hAF]; exact hn)
      have heq : T = A := Set.eq_of_subset_of_ncard_le hTA (by rw [hunif A hAF, hT]) hAfin
      exact Set.mem_singleton_iff.mpr heq.symm
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton T)).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le 1

lemma spread_reduction_step {α : Type} {F : Set (Set α)} {n k ck : ℕ}
    (hn : n > 0) (hunif : ∀ A ∈ F, A.ncard = n)
    (ih : ∀ m < n, m > 0 → ∀ {β : Type} (G : Set (Set β)),
      (∀ B ∈ G, B.ncard = m) → ck ^ m ≤ G.ncard + 1 → ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S)
    (T : Set α) (hT_pos : 0 < T.ncard) (hT_lt : T.ncard < n)
    (hT_dense : ck ^ (n - T.ncard) ≤ {A ∈ F | T ⊆ A}.ncard + 1) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  apply exists_sunflower_of_link (T := T)
  apply ih (n - T.ncard) (by omega) (by omega) (link F T)
  · intro B hB
    exact ncard_mem_link hn hunif hB
  · rw [ncard_link]
    exact hT_dense

lemma ncard_link_filter_subset {α : Type*} (F : Set (Set α)) (W Z : Set α) (hWZ : Disjoint W Z) :
    {B ∈ link F W | Z ⊆ B}.ncard = {A ∈ F | W ∪ Z ⊆ A}.ncard := by
  have h_eq : {B ∈ link F W | Z ⊆ B} = (fun A ↦ A \ W) '' {A ∈ F | W ∪ Z ⊆ A} := by
    ext B
    simp only [Set.mem_sep_iff, link, Set.mem_image, Set.union_subset_iff]
    constructor
    · rintro ⟨⟨A, ⟨hAF, hWA⟩, rfl⟩, hZB⟩
      refine ⟨A, ⟨hAF, hWA, hZB.trans Set.sdiff_subset⟩, rfl⟩
    · rintro ⟨A, ⟨hAF, hWA, hZA⟩, rfl⟩
      refine ⟨⟨A, ⟨hAF, hWA⟩, rfl⟩, Set.subset_sdiff.mpr ⟨hZA, hWZ.symm⟩⟩
  rw [h_eq]
  have hinj : Set.InjOn (fun A ↦ A \ W) {A ∈ F | W ∪ Z ⊆ A} := by
    apply (injOn_diff_of_subset F W).mono
    intro A ⟨hAF, hWZA⟩
    exact ⟨hAF, Set.subset_union_left.trans hWZA⟩
  exact hinj.ncard_image

lemma exists_spread_core_link {α : Type*} {K_fam : Set (Set α)} {m r : ℕ}
    (hr : r > 0) (hK_fin : K_fam.Finite) (hK_ne : K_fam.Nonempty)
    (h_mem_fin : ∀ K ∈ K_fam, K.Finite) (h_mem_card : ∀ K ∈ K_fam, K.ncard ≤ m) :
    ∃ W, W.Finite ∧ W.ncard ≤ m ∧ (link K_fam W).Nonempty ∧
      K_fam.ncard ≤ r ^ W.ncard * (link K_fam W).ncard ∧
      (W ∈ K_fam ∨
        ((∀ B ∈ link K_fam W, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ m - W.ncard) ∧
         (∀ Z : Set α, r ^ Z.ncard * {B ∈ link K_fam W | Z ⊆ B}.ncard ≤ (link K_fam W).ncard))) := by
  let P₀ : Set (Set α) := ⋃ K ∈ K_fam, 𝒫 K
  have hP₀_fin : P₀.Finite := hK_fin.biUnion (fun K hK ↦ (h_mem_fin K hK).powerset)
  have h_empty_mem : ∅ ∈ P₀ := by
    rcases hK_ne with ⟨K₀, hK₀⟩
    exact Set.mem_biUnion hK₀ (Set.empty_subset K₀)
  let Φ : Set α → ℕ := fun W ↦ r ^ W.ncard * {K ∈ K_fam | W ⊆ K}.ncard
  obtain ⟨W, hWP₀, hW_max⟩ := hP₀_fin.exists_maximalFor Φ P₀ ⟨∅, h_empty_mem⟩
  rcases Set.mem_iUnion₂.mp hWP₀ with ⟨K₁, hK₁, hWK₁⟩
  have hW_fin : W.Finite := (h_mem_fin K₁ hK₁).subset hWK₁
  have hW_card : W.ncard ≤ m :=
    (Set.ncard_le_ncard hWK₁ (h_mem_fin K₁ hK₁)).trans (h_mem_card K₁ hK₁)
  have hlink_ne : (link K_fam W).Nonempty := ⟨K₁ \ W, K₁, ⟨hK₁, hWK₁⟩, rfl⟩
  have h_empty_le : Φ ∅ ≤ Φ W :=
    le_of_not_gt (fun h_gt ↦ not_le_of_gt h_gt (hW_max h_empty_mem h_gt.le))
  have h_ncard_le : K_fam.ncard ≤ r ^ W.ncard * (link K_fam W).ncard := by
    dsimp only [Φ] at h_empty_le
    have h_all : {K ∈ K_fam | (∅ : Set α) ⊆ K} = K_fam := by
      ext K
      simp
    rw [Set.ncard_empty, pow_zero, one_mul, h_all, ← ncard_link] at h_empty_le
    exact h_empty_le
  refine ⟨W, hW_fin, hW_card, hlink_ne, h_ncard_le, ?_⟩
  by_cases hW_mem : W ∈ K_fam
  · exact Or.inl hW_mem
  · refine Or.inr ⟨?_, ?_⟩
    · rintro B ⟨K, ⟨hK, hWK⟩, rfl⟩
      dsimp only
      have hKfin : K.Finite := h_mem_fin K hK
      refine ⟨Set.nonempty_iff_ne_empty.mpr ?_, hKfin.sdiff, ?_⟩
      · intro h_empty
        have hKW : K ⊆ W := fun x hx ↦ by
          by_contra hxW
          exact Set.eq_empty_iff_forall_notMem.mp h_empty x ⟨hx, hxW⟩
        have h_eq : W = K := Set.Subset.antisymm hWK hKW
        subst h_eq
        exact hW_mem hK
      · rw [Set.ncard_sdiff hWK hW_fin]
        exact Nat.sub_le_sub_right (h_mem_card K hK) W.ncard
    · intro Z
      by_cases hWZ : Disjoint W Z
      · rw [ncard_link_filter_subset K_fam W Z hWZ, ncard_link]
        by_cases hWZ_ne : {K ∈ K_fam | W ∪ Z ⊆ K}.Nonempty
        · rcases hWZ_ne with ⟨K₂, hK₂, hWZK₂⟩
          have hK₂_fin : K₂.Finite := h_mem_fin K₂ hK₂
          have hZ_fin : Z.Finite := hK₂_fin.subset (Set.subset_union_right.trans hWZK₂)
          have hWZ_P₀ : W ∪ Z ∈ P₀ := Set.mem_biUnion hK₂ hWZK₂
          have h_le : Φ (W ∪ Z) ≤ Φ W :=
            le_of_not_gt (fun h_gt ↦ not_le_of_gt h_gt (hW_max hWZ_P₀ h_gt.le))
          dsimp only [Φ] at h_le
          rw [Set.ncard_union_eq hWZ hW_fin hZ_fin, pow_add, mul_assoc] at h_le
          exact Nat.le_of_mul_le_mul_left h_le (pow_pos hr W.ncard)
        · rw [Set.not_nonempty_iff_eq_empty.mp hWZ_ne, Set.ncard_empty, mul_zero]
          exact Nat.zero_le _
      · have h_empty : {B ∈ link K_fam W | Z ⊆ B} = ∅ := by
          ext B
          simp only [Set.mem_sep_iff, link, Set.mem_image, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨K, _, rfl⟩, hZB⟩
          exact hWZ (Set.disjoint_sdiff_right.mono_right hZB)
        rw [h_empty, Set.ncard_empty, mul_zero]
        exact Nat.zero_le _

lemma exists_spread_link_of_gt_pow {α : Type*} {F : Set (Set α)} {n r : ℕ}
    (hn : n > 0) (hr : r > 0) (hunif : ∀ A ∈ F, A.ncard = n) (hcard : r ^ n < F.ncard) :
    ∃ W, W.Finite ∧ W.ncard < n ∧ (link F W).Nonempty ∧
      F.ncard ≤ r ^ W.ncard * (link F W).ncard ∧
      (∀ B ∈ link F W, B.ncard = n - W.ncard) ∧
      (∀ Z : Set α, r ^ Z.ncard * {B ∈ link F W | Z ⊆ B}.ncard ≤ (link F W).ncard) := by
  have hF_fin : F.Finite := Set.finite_of_ncard_pos (by omega)
  have hF_ne : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have h_mem_fin : ∀ A ∈ F, A.Finite := fun A hA ↦
    Set.finite_of_ncard_pos (by rw [hunif A hA]; exact hn)
  have h_mem_card : ∀ A ∈ F, A.ncard ≤ n := fun A hA ↦ (hunif A hA).le
  obtain ⟨W, hW_fin, _, hlink_ne, h_ncard_le, hW_or⟩ :=
    exists_spread_core_link hr hF_fin hF_ne h_mem_fin h_mem_card
  rcases hW_or with hW_in | ⟨hB_props, h_spread⟩
  · exfalso
    have hWn : W.ncard = n := hunif W hW_in
    have h_le_one : (link F W).ncard ≤ 1 := by
      rw [ncard_link]
      exact ncard_filter_subset_eq_n_le_one hn hunif hWn
    have h_le : F.ncard ≤ r ^ n := by
      calc F.ncard ≤ r ^ W.ncard * (link F W).ncard := h_ncard_le
        _ ≤ r ^ n * 1 := by rw [hWn]; exact Nat.mul_le_mul_left (r ^ n) h_le_one
        _ = r ^ n := Nat.mul_one _
    omega
  · rcases hlink_ne with ⟨B₀, hB₀⟩
    have hB₀_ne : B₀.Nonempty := (hB_props B₀ hB₀).1
    have hB₀_fin : B₀.Finite := (hB_props B₀ hB₀).2.1
    have hB₀_pos : 0 < B₀.ncard := Set.ncard_pos hB₀_fin |>.mpr hB₀_ne
    have hB₀_eq : B₀.ncard = n - W.ncard := ncard_mem_link hn hunif hB₀
    refine ⟨W, hW_fin, by omega, ⟨B₀, hB₀⟩, h_ncard_le, ?_, h_spread⟩
    intro B hB
    exact ncard_mem_link hn hunif hB

/-- The base constant for `k` petals before doubling. -/
irreducible_def c_base (k : ℕ) : ℕ := (64 * (k + 3) ^ 3) ^ (16 * (k + 3))

lemma c_base_ge_four (k : ℕ) : 4 ≤ c_base k := by
  rw [c_base_def]
  have h0 : 1 ≤ (k + 3) ^ 3 := Nat.one_le_pow 3 (k + 3) (by omega)
  have h1 : 4 ≤ 64 * (k + 3) ^ 3 := by omega
  have h2 : 1 ≤ 16 * (k + 3) := by omega
  have h3 : (64 * (k + 3) ^ 3) ^ 1 ≤ (64 * (k + 3) ^ 3) ^ (16 * (k + 3)) :=
    Nat.pow_le_pow_right (by omega) h2
  rw [pow_one] at h3
  exact le_trans h1 h3

lemma k_lt_c_base (k : ℕ) : k < c_base k := by
  rw [c_base_def]
  have h0 : k + 3 ≤ (k + 3) ^ 3 := Nat.le_self_pow (by omega) (k + 3)
  have h1 : k < 64 * (k + 3) ^ 3 := by omega
  have h2 : (64 * (k + 3) ^ 3) ^ 1 ≤ (64 * (k + 3) ^ 3) ^ (16 * (k + 3)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_one] at h2
  exact lt_of_lt_of_le h1 h2

lemma ncard_ge_pow_of_spread {α : Type*} {G : Set (Set α)} {m r : ℕ}
    (hm : m > 0) (hG_ne : G.Nonempty) (hunif : ∀ B ∈ G, B.ncard = m)
    (h_spread : ∀ Z : Set α, r ^ Z.ncard * {B ∈ G | Z ⊆ B}.ncard ≤ G.ncard) :
    r ^ m ≤ G.ncard := by
  rcases hG_ne with ⟨B₀, hB₀⟩
  have hB₀_m : B₀.ncard = m := hunif B₀ hB₀
  have hB₀_fin : B₀.Finite := Set.finite_of_ncard_pos (by omega)
  have h_filter_fin : {B ∈ G | B₀ ⊆ B}.Finite := by
    have h_sub : {B ∈ G | B₀ ⊆ B} ⊆ {B₀} := by
      intro B ⟨hBG, hB₀B⟩
      have hB_fin : B.Finite := Set.finite_of_ncard_pos (by rw [hunif B hBG]; exact hm)
      have heq : B₀ = B := Set.eq_of_subset_of_ncard_le hB₀B (by rw [hunif B hBG, hB₀_m]) hB_fin
      exact Set.mem_singleton_iff.mpr heq.symm
    exact (Set.finite_singleton B₀).subset h_sub
  have h_filter_ne : {B ∈ G | B₀ ⊆ B}.Nonempty := ⟨B₀, hB₀, Set.Subset.rfl⟩
  have h_pos : 1 ≤ {B ∈ G | B₀ ⊆ B}.ncard := (Set.ncard_pos h_filter_fin).mpr h_filter_ne
  calc r ^ m = r ^ B₀.ncard * 1 := by rw [hB₀_m, mul_one]
    _ ≤ r ^ B₀.ncard * {B ∈ G | B₀ ⊆ B}.ncard := Nat.mul_le_mul_left _ h_pos
    _ ≤ G.ncard := h_spread B₀

lemma exists_core_sunflower_or_singleton {α : Type} {K_fam : Set (Set α)} {s n k : ℕ}
    (hs_lt : s < n) (hK_fin : K_fam.Finite) (hK_ne : K_fam.Nonempty)
    (h_mem_fin : ∀ K ∈ K_fam, K.Finite) (hunif_K : ∀ K ∈ K_fam, K.ncard = s)
    (ih : ∀ m < n, m > 0 → ∀ {β : Type} (G : Set (Set β)),
      (∀ B ∈ G, B.ncard = m) → (c_base k) ^ m < G.ncard → ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S) :
    ∃ (Y_star : Set α) (K_sel : Fin k → Set α),
      (∀ b : Fin k, K_sel b ∈ K_fam) ∧
      (∀ a b : Fin k, a ≠ b → K_sel a ∩ K_sel b = Y_star) := by
  have hr_pos : c_base k + 1 > 0 := by omega
  have h_mem_card : ∀ K ∈ K_fam, K.ncard ≤ s := fun K hK ↦ (hunif_K K hK).le
  obtain ⟨W, _, hW_le, hlink_ne, _, hW_or⟩ :=
    exists_spread_core_link hr_pos hK_fin hK_ne h_mem_fin h_mem_card
  rcases hW_or with hW_in | ⟨hB_props, h_spread⟩
  · refine ⟨W, fun _ ↦ W, fun _ ↦ hW_in, fun _ _ _ ↦ Set.inter_self W⟩
  · rcases hlink_ne with ⟨B₀, hB₀⟩
    have hB₀_ne : B₀.Nonempty := (hB_props B₀ hB₀).1
    have hB₀_fin : B₀.Finite := (hB_props B₀ hB₀).2.1
    have hB₀_pos : 0 < B₀.ncard := (Set.ncard_pos hB₀_fin).mpr hB₀_ne
    have hB₀_le : B₀.ncard ≤ s - W.ncard := (hB_props B₀ hB₀).2.2
    have hs_pos : s > 0 := by omega
    have hm_pos : s - W.ncard > 0 := by omega
    have hm_lt : s - W.ncard < n := by omega
    have hunif_link : ∀ B ∈ link K_fam W, B.ncard = s - W.ncard :=
      fun B hB ↦ ncard_mem_link hs_pos hunif_K hB
    have h_ge_pow : (c_base k + 1) ^ (s - W.ncard) ≤ (link K_fam W).ncard :=
      ncard_ge_pow_of_spread hm_pos ⟨B₀, hB₀⟩ hunif_link h_spread
    have h_lt_pow : (c_base k) ^ (s - W.ncard) < (c_base k + 1) ^ (s - W.ncard) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    obtain ⟨S', hS'_sub, hS'_card, hS'_sf⟩ :=
      ih (s - W.ncard) hm_lt hm_pos (link K_fam W) hunif_link (lt_of_lt_of_le h_lt_pow h_ge_pow)
    obtain ⟨S, hS_sub, hS_card, ⟨Y_star, hY_star⟩⟩ :=
      exists_sunflower_of_link ⟨S', hS'_sub, hS'_card, hS'_sf⟩
    have hS_fin : S.Finite := hK_fin.subset hS_sub
    have : Finite S := hS_fin.to_subtype
    have h_card_coe : Nat.card S = k := by
      rw [Nat.card_coe_set_eq, hS_card]
    have e : Fin k ≃ S := (Finite.equivFinOfCardEq h_card_coe).symm
    refine ⟨Y_star, fun b ↦ (e b).1, fun b ↦ hS_sub (e b).2, ?_⟩
    intro a b hab
    have hne : (e a : Set α) ≠ (e b : Set α) := by
      intro h_eq
      exact hab (e.injective ( Subtype.ext h_eq ))
    exact hY_star (e a).2 (e b).2 hne

lemma exists_sunflower_of_core_sel {α : Type} {F : Set (Set α)} {k : ℕ}
    (Y_star : Set α) (K_sel A_sel : Fin k → Set α)
    (hA_mem : ∀ b : Fin k, A_sel b ∈ F)
    (hK_sub : ∀ b : Fin k, K_sel b ⊆ A_sel b)
    (hP_ne : ∀ b : Fin k, (A_sel b \ K_sel b).Nonempty)
    (hK_sf : ∀ a b : Fin k, a ≠ b → K_sel a ∩ K_sel b = Y_star)
    (hKP_disj : ∀ a b : Fin k, Disjoint (K_sel a) (A_sel b \ K_sel b))
    (hPP_disj : ∀ a b : Fin k, a ≠ b → Disjoint (A_sel a \ K_sel a) (A_sel b \ K_sel b)) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  have h_inj : Function.Injective A_sel := by
    intro a b hab
    by_contra hne
    rcases hP_ne a with ⟨x, hx⟩
    have hx_disj : Disjoint (A_sel a \ K_sel a) (A_sel b \ K_sel b) := hPP_disj a b hne
    have hx_not_b : x ∉ A_sel b \ K_sel b := Set.disjoint_left.mp hx_disj hx
    have hx_not_Kb : x ∉ K_sel b := Set.disjoint_right.mp (hKP_disj b a) hx
    have hx_in_b : x ∈ A_sel b := by rw [← hab]; exact hx.1
    exact hx_not_b ⟨hx_in_b, hx_not_Kb⟩
  refine ⟨Set.range A_sel, ?_, ?_, ⟨Y_star, ?_⟩⟩
  · rintro X ⟨b, rfl⟩
    exact hA_mem b
  · rw [Set.ncard_range_of_injective h_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro X ⟨a, rfl⟩ Y ⟨b, rfl⟩ hXY
    have hab : a ≠ b := fun h ↦ hXY (congrArg A_sel h)
    have hA_eq : ∀ c : Fin k, A_sel c = K_sel c ∪ (A_sel c \ K_sel c) :=
      fun c ↦ (Set.union_sdiff_cancel (hK_sub c)).symm
    rw [hA_eq a, hA_eq b]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hKa | hPa, hKb | hPb⟩
      · rw [← hK_sf a b hab]; exact ⟨hKa, hKb⟩
      · exfalso; exact Set.disjoint_left.mp (hKP_disj a b) hKa hPb
      · exfalso; exact Set.disjoint_left.mp (hKP_disj b a) hKb hPa
      · exfalso; exact Set.disjoint_left.mp (hPP_disj a b hab) hPa hPb
    · intro hxY
      rw [← hK_sf a b hab] at hxY
      exact ⟨Or.inl hxY.1, Or.inl hxY.2⟩

lemma exists_sunflower_of_color_partition {α : Type} {F K_fam : Set (Set α)} {s n k : ℕ}
    (hs_lt : s < n) (hunif : ∀ A ∈ F, A.ncard = n)
    (hK_fin : K_fam.Finite) (hK_ne : K_fam.Nonempty)
    (h_mem_fin : ∀ K ∈ K_fam, K.Finite) (hunif_K : ∀ K ∈ K_fam, K.ncard = s)
    (ih : ∀ m < n, m > 0 → ∀ {β : Type} (G : Set (Set β)),
      (∀ B ∈ G, B.ncard = m) → (c_base k) ^ m < G.ncard → ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S)
    (col : α → Option (Fin k))
    (hK_col : ∀ K ∈ K_fam, ∀ x ∈ K, col x = none)
    (h_realize : ∀ K ∈ K_fam, ∀ b : Fin k, ∃ A ∈ F, K ⊆ A ∧ ∀ x ∈ A \ K, col x = some b) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  obtain ⟨Y_star, K_sel, hK_mem, hK_sf⟩ :=
    exists_core_sunflower_or_singleton hs_lt hK_fin hK_ne h_mem_fin hunif_K ih
  choose A_sel hA_mem hK_sub hA_col using fun b : Fin k ↦ h_realize (K_sel b) (hK_mem b) b
  apply exists_sunflower_of_core_sel Y_star K_sel A_sel hA_mem hK_sub _ hK_sf
  · intro a b
    rw [Set.disjoint_left]
    intro x hxK hxP
    have h1 : col x = none := hK_col (K_sel a) (hK_mem a) x hxK
    have h2 : col x = some b := hA_col b x hxP
    rw [h1] at h2
    nomatch h2
  · intro a b hab
    rw [Set.disjoint_left]
    intro x hxPa hxPb
    have h1 : col x = some a := hA_col a x hxPa
    have h2 : col x = some b := hA_col b x hxPb
    rw [h1] at h2
    exact hab (Option.some.inj h2)
  · intro b
    have hA_fin : (A_sel b).Finite := Set.finite_of_ncard_pos (by rw [hunif (A_sel b) (hA_mem b)]; omega)
    have h_diff_pos : 0 < (A_sel b \ K_sel b).ncard := by
      rw [Set.ncard_sdiff (hK_sub b) (h_mem_fin (K_sel b) (hK_mem b)),
          hunif (A_sel b) (hA_mem b), hunif_K (K_sel b) (hK_mem b)]
      omega
    exact (Set.ncard_pos (hA_fin.sdiff)).mp h_diff_pos

lemma exists_sunflower_of_two_stage {α : Type} {F K_fam : Set (Set α)} {s n k : ℕ}
    (hs_lt : s < n)
    (hK_fin : K_fam.Finite) (hK_ne : K_fam.Nonempty)
    (h_mem_fin : ∀ K ∈ K_fam, K.Finite) (hunif_K : ∀ K ∈ K_fam, K.ncard = s)
    (ih : ∀ m < n, m > 0 → ∀ {β : Type} (G : Set (Set β)),
      (∀ B ∈ G, B.ncard = m) → (c_base k) ^ m < G.ncard → ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S)
    (C₀ : Set α)
    (hK_C₀ : ∀ K ∈ K_fam, K ⊆ C₀)
    (h_stage2 : ∀ (K_sel : Fin k → Set α),
      (∀ b : Fin k, K_sel b ∈ K_fam) →
      (∃ Y_star, ∀ a b : Fin k, a ≠ b → K_sel a ∩ K_sel b = Y_star) →
      ∃ (Y'_star : Set α) (A_sel : Fin k → Set α),
        (∀ b : Fin k, A_sel b ∈ F) ∧
        (∀ b : Fin k, K_sel b ⊆ A_sel b) ∧
        (∀ b : Fin k, Disjoint C₀ (A_sel b \ K_sel b)) ∧
        (∀ a b : Fin k, a ≠ b → A_sel a \ K_sel a ≠ A_sel b \ K_sel b) ∧
        (∀ a b : Fin k, a ≠ b → (A_sel a \ K_sel a) ∩ (A_sel b \ K_sel b) = Y'_star)) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  obtain ⟨Y_star, K_sel, hK_mem, hK_sf⟩ :=
    exists_core_sunflower_or_singleton hs_lt hK_fin hK_ne h_mem_fin hunif_K ih
  obtain ⟨Y'_star, A_sel, hA_mem, hK_sub, hA_disj_C₀, hP_ne_eq, hP_sf⟩ :=
    h_stage2 K_sel hK_mem ⟨Y_star, hK_sf⟩
  have hKP_disj : ∀ a b : Fin k, Disjoint (K_sel a) (A_sel b \ K_sel b) :=
    fun a b ↦ Disjoint.mono_left (hK_C₀ (K_sel a) (hK_mem a)) (hA_disj_C₀ b)
  have h_inj : Function.Injective A_sel := by
    intro a b hab
    by_contra hne
    apply hP_ne_eq a b hne
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨hxA, hxK⟩
      have hx_not_C₀ : x ∉ C₀ :=
        Set.disjoint_right.mp (hA_disj_C₀ a) ⟨hxA, hxK⟩
      have hx_not_Kb : x ∉ K_sel b :=
        fun h ↦ hx_not_C₀ (hK_C₀ (K_sel b) (hK_mem b) h)
      rw [hab] at hxA
      exact ⟨hxA, hx_not_Kb⟩
    · rintro ⟨hxB, hxK⟩
      have hx_not_C₀ : x ∉ C₀ :=
        Set.disjoint_right.mp (hA_disj_C₀ b) ⟨hxB, hxK⟩
      have hx_not_Ka : x ∉ K_sel a :=
        fun h ↦ hx_not_C₀ (hK_C₀ (K_sel a) (hK_mem a) h)
      rw [← hab] at hxB
      exact ⟨hxB, hx_not_Ka⟩
  refine ⟨Set.range A_sel, ?_, ?_, ⟨Y_star ∪ Y'_star, ?_⟩⟩
  · rintro X ⟨b, rfl⟩
    exact hA_mem b
  · rw [Set.ncard_range_of_injective h_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro X ⟨a, rfl⟩ Y ⟨b, rfl⟩ hXY
    have hab : a ≠ b := fun h ↦ hXY (congrArg A_sel h)
    have hA_eq : ∀ c : Fin k, A_sel c = K_sel c ∪ (A_sel c \ K_sel c) :=
      fun c ↦ (Set.union_sdiff_cancel (hK_sub c)).symm
    rw [hA_eq a, hA_eq b]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hKa | hPa, hKb | hPb⟩
      · left; rw [← hK_sf a b hab]; exact ⟨hKa, hKb⟩
      · exfalso; exact Set.disjoint_left.mp (hKP_disj a b) hKa hPb
      · exfalso; exact Set.disjoint_left.mp (hKP_disj b a) hKb hPa
      · right; rw [← hP_sf a b hab]; exact ⟨hPa, hPb⟩
    · rintro (hxY | hxY')
      · rw [← hK_sf a b hab] at hxY
        exact ⟨Or.inl hxY.1, Or.inl hxY.2⟩
      · rw [← hP_sf a b hab] at hxY'
        exact ⟨Or.inr hxY'.1, Or.inr hxY'.2⟩

lemma exists_option_partition_common {α : Type} [DecidableEq α] (s : Finset α) {k T : ℕ}
    (hT : T > 0) (w : Fin k → α → ℕ)
    (h_cap : ∀ b : Fin k, ∀ v ∈ s, w b v ≤ T) :
    ∃ col : α → Option (Fin k),
      (∀ b : Fin k, (∑ u ∈ s with col u = some b, w b u) < 2 * T) ∧
      (∀ c : Fin k, (∑ u ∈ s with col u = some c, w c u) < T →
        (∑ u ∈ s, w c u) ≤ ∑ b : Fin k, ∑ u ∈ s with col u = some b, w b u) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ none, fun _ ↦ by simp; omega, fun _ _ ↦ by simp⟩
  | @insert v s hv ih =>
    have h_cap_s : ∀ b : Fin k, ∀ u ∈ s, w b u ≤ T :=
      fun b u hu ↦ h_cap b u (Finset.mem_insert_of_mem hu)
    obtain ⟨col, h_lt, h_dom⟩ := ih h_cap_s
    let S : Fin k → ℕ := fun b ↦ ∑ u ∈ s with col u = some b, w b u
    let U : Finset (Fin k) := Finset.univ.filter (fun b ↦ S b < T)
    rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
    · refine ⟨Function.update col v none, ?_, ?_⟩
      · intro b
        have h_eq : (∑ u ∈ insert v s with Function.update col v none u = some b, w b u) = S b := by
          rw [Finset.filter_insert]
          simp only [Function.update_self, reduceCtorEq, ↓reduceIte]
          congr 1
          apply Finset.filter_congr
          intro u hu
          have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
          rw [Function.update_of_ne huv]
        rw [h_eq]
        exact h_lt b
      · intro c hc
        have h_eq : (∑ u ∈ insert v s with Function.update col v none u = some c, w c u) = S c := by
          rw [Finset.filter_insert]
          simp only [Function.update_self, reduceCtorEq, ↓reduceIte]
          congr 1
          apply Finset.filter_congr
          intro u hu
          have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
          rw [Function.update_of_ne huv]
        rw [h_eq] at hc
        have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
        rw [hU_emp] at hcU
        exact absurd hcU (Finset.notMem_empty c)
    · obtain ⟨b_star, hb_star_U, hb_star_max⟩ := U.exists_max_image (fun b ↦ w b v) hU_ne
      have hb_star_lt : S b_star < T := (Finset.mem_filter.mp hb_star_U).2
      let col' := Function.update col v (some b_star)
      have h_sum_eq : ∀ b : Fin k,
          (∑ u ∈ insert v s with col' u = some b, w b u) =
            (if b = b_star then w b v else 0) + S b := by
        intro b
        rw [Finset.filter_insert]
        have h_cond : (col' v = some b) ↔ (b = b_star) := by
          dsimp [col']
          rw [Function.update_self]
          exact ⟨fun h ↦ (Option.some.inj h).symm, fun h ↦ h ▸ rfl⟩
        have h_rest : Finset.filter (fun u ↦ col' u = some b) s =
            Finset.filter (fun u ↦ col u = some b) s := by
          apply Finset.filter_congr
          intro u hu
          have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
          dsimp [col']
          rw [Function.update_of_ne huv]
        by_cases hbb : b = b_star
        · rw [if_pos (h_cond.mpr hbb), if_pos hbb, Finset.sum_insert]
          · rw [h_rest]
          · simp [hv]
        · rw [if_neg (mt h_cond.mp hbb), if_neg hbb, zero_add, h_rest]
      refine ⟨col', ?_, ?_⟩
      · intro b
        rw [h_sum_eq b]
        by_cases hbb : b = b_star
        · subst hbb
          rw [if_pos rfl]
          have hwv : w b v ≤ T := h_cap b v (Finset.mem_insert_self v s)
          omega
        · rw [if_neg hbb, zero_add]
          exact h_lt b
      · intro c hc
        rw [h_sum_eq c] at hc
        have hc_lt : S c < T := by
          by_cases hcb : c = b_star <;> [rw [if_pos hcb] at hc; rw [if_neg hcb] at hc] <;> omega
        have hcU : c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_lt⟩
        have hw_le : w c v ≤ w b_star v := hb_star_max c hcU
        have h_ih_c : (∑ u ∈ s, w c u) ≤ ∑ b : Fin k, S b := h_dom c hc_lt
        rw [Finset.sum_insert hv]
        have h_tot : (∑ b : Fin k, ∑ u ∈ insert v s with col' u = some b, w b u) =
            w b_star v + ∑ b : Fin k, S b := by
          simp_rw [h_sum_eq]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ b_star (fun b ↦ w b v)]
          simp
        rw [h_tot]
        omega

lemma exists_option_partition_thresholds {α : Type} [DecidableEq α] (s : Finset α) {k : ℕ}
    (T : Fin k → ℕ) (hT : ∀ b : Fin k, T b > 0) (w : Fin k → α → ℕ)
    (h_cap : ∀ b : Fin k, ∀ v ∈ s, w b v ≤ T b)
    (h_sum : ∀ b : Fin k, 2 * k * T b ≤ ∑ u ∈ s, w b u) :
    ∃ col : α → Option (Fin k),
      ∀ b : Fin k, T b ≤ ∑ u ∈ s with col u = some b, w b u := by
  let P : ℕ := ∏ c : Fin k, T c
  have hP_pos : P > 0 := Finset.prod_pos (fun c _ ↦ hT c)
  let M : Fin k → ℕ := fun b ↦ ∏ c ∈ Finset.univ.erase b, T c
  have hM_pos : ∀ b : Fin k, M b > 0 :=
    fun b ↦ Finset.prod_pos (fun c _ ↦ hT c)
  have hTM : ∀ b : Fin k, T b * M b = P :=
    fun b ↦ Finset.mul_prod_erase Finset.univ T (Finset.mem_univ b)
  let w' : Fin k → α → ℕ := fun b u ↦ w b u * M b
  have h_cap' : ∀ b : Fin k, ∀ v ∈ s, w' b v ≤ P := by
    intro b v hv
    rw [← hTM b]
    exact Nat.mul_le_mul_right (M b) (h_cap b v hv)
  obtain ⟨col, h_lt, h_dom⟩ := exists_option_partition_common s hP_pos w' h_cap'
  refine ⟨col, ?_⟩
  intro c
  by_contra hc_not_le
  have hc_lt : (∑ u ∈ s with col u = some c, w c u) < T c := Nat.lt_of_not_le hc_not_le
  have hc_lt' : (∑ u ∈ s with col u = some c, w' c u) < P := by
    dsimp [w']
    rw [← Finset.sum_mul, ← hTM c]
    exact (Nat.mul_lt_mul_right (hM_pos c)).mpr hc_lt
  have h_dom_c := h_dom c hc_lt'
  have h_sum_c : 2 * k * P ≤ ∑ u ∈ s, w' c u := by
    dsimp [w']
    rw [← Finset.sum_mul, ← hTM c, ← mul_assoc]
    exact Nat.mul_le_mul_right (M c) (h_sum c)
  have h_ub : (∑ b : Fin k, ∑ u ∈ s with col u = some b, w' b u) < 2 * k * P := by
    have h_le : (∑ b : Fin k, (∑ u ∈ s with col u = some b, w' b u + 1)) ≤
        ∑ _b : Fin k, 2 * P :=
      Finset.sum_le_sum (fun b _ ↦ h_lt b)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h_le
    have hk_pos : k > 0 := Fin.pos c
    have h_eq_mul : k * (2 * P) = 2 * k * P := by ring
    omega
  omega

lemma update_injOn_insert_inter {α β : Type*} [DecidableEq α] {A : Set α} {s : Finset α}
    {v : α} {blk : α → β} {c : β}
    (hv_not_s : v ∉ s) (h_inj : Set.InjOn blk (A ∩ ↑s))
    (hc_not_mem : ∀ u ∈ A ∩ ↑s, blk u ≠ c) :
    Set.InjOn (Function.update blk v c) (A ∩ ↑(insert v s)) := by
  intro x hx y hy hxy
  rw [Finset.coe_insert] at hx hy
  have hx_cases : x = v ∨ x ∈ A ∩ ↑s := by
    rcases hx with ⟨hxA, hx_ins⟩
    rcases Set.mem_insert_iff.mp hx_ins with rfl | hxs
    · exact Or.inl rfl
    · exact Or.inr ⟨hxA, hxs⟩
  have hy_cases : y = v ∨ y ∈ A ∩ ↑s := by
    rcases hy with ⟨hyA, hy_ins⟩
    rcases Set.mem_insert_iff.mp hy_ins with rfl | hys
    · exact Or.inl rfl
    · exact Or.inr ⟨hyA, hys⟩
  rcases hx_cases with rfl | hxs <;> rcases hy_cases with rfl | hys
  · rfl
  · have hy_ne : y ≠ x := fun h ↦ hv_not_s (h ▸ Finset.mem_coe.mp hys.2)
    rw [Function.update_self, Function.update_of_ne hy_ne] at hxy
    exact absurd hxy.symm (hc_not_mem y hys)
  · have hx_ne : x ≠ y := fun h ↦ hv_not_s (h ▸ Finset.mem_coe.mp hxs.2)
    rw [Function.update_of_ne hx_ne, Function.update_self] at hxy
    exact absurd hxy (hc_not_mem x hxs)
  · have hx_ne : x ≠ v := fun h ↦ hv_not_s (h ▸ Finset.mem_coe.mp hxs.2)
    have hy_ne : y ≠ v := fun h ↦ hv_not_s (h ▸ Finset.mem_coe.mp hys.2)
    rw [Function.update_of_ne hx_ne, Function.update_of_ne hy_ne] at hxy
    exact h_inj hxs hys hxy

noncomputable def wInj {α β : Type*} (blk : α → β) (s : Finset α) (A : Set α) : ℕ :=
  @ite ℕ (Set.InjOn blk (A ∩ ↑s)) (Classical.propDecidable _) (2 ^ (A ∩ ↑s).ncard) 0

lemma wInj_pos {α β : Type*} {blk : α → β} {s : Finset α} {A : Set α}
    (h : Set.InjOn blk (A ∩ ↑s)) : wInj blk s A = 2 ^ (A ∩ ↑s).ncard := by
  unfold wInj
  exact if_pos h

lemma wInj_neg {α β : Type*} {blk : α → β} {s : Finset α} {A : Set α}
    (h : ¬ Set.InjOn blk (A ∩ ↑s)) : wInj blk s A = 0 := by
  unfold wInj
  exact if_neg h

lemma exists_injOn_block_map_aux {α : Type} [DecidableEq α]
    (F_fin : Finset (Set α)) (s : Finset α) {n : ℕ} (hn : n > 0)
    (h_fin : ∀ A ∈ F_fin, A.Finite) (h_card : ∀ A ∈ F_fin, A.ncard ≤ n) :
    ∃ blk : α → Fin (2 * n),
      F_fin.card ≤ ∑ A ∈ F_fin, wInj blk s A := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ ⟨0, by omega⟩, ?_⟩
    have h_one : ∀ A ∈ F_fin, wInj (fun _ : α ↦ (⟨0, by omega⟩ : Fin (2 * n))) ∅ A = 1 := by
      intro A _
      rw [wInj_pos]
      · simp
      · simp [Set.injOn_empty]
    rw [Finset.sum_congr rfl h_one, Finset.sum_const, smul_eq_mul, mul_one]
  | @insert v s hv ih =>
    obtain ⟨blk, h_ih⟩ := ih
    have h_step_A : ∀ A ∈ F_fin,
        (2 * n) * wInj blk s A ≤ ∑ c : Fin (2 * n), wInj (Function.update blk v c) (insert v s) A := by
      intro A hA
      by_cases h_inj : Set.InjOn blk (A ∩ ↑s)
      · rw [wInj_pos h_inj]
        by_cases hvA : v ∈ A
        · have hAs_sub : A ∩ ↑s ⊆ A \ {v} := by
            intro u ⟨huA, hus⟩
            exact ⟨huA, fun h ↦ hv (h ▸ hus)⟩
          have hA_fin : A.Finite := h_fin A hA
          have hAs_fin : (A ∩ ↑s).Finite := hA_fin.subset Set.inter_subset_left
          have hv_sub : ({v} : Set α) ⊆ A := Set.singleton_subset_iff.mpr hvA
          have hAs_card : (A ∩ ↑s).ncard < n := by
            have h1 : (A ∩ ↑s).ncard ≤ (A \ {v}).ncard := Set.ncard_le_ncard hAs_sub (hA_fin.sdiff)
            have h2 : (A \ {v}).ncard = A.ncard - 1 := by
              rw [Set.ncard_sdiff hv_sub (Set.finite_singleton v), Set.ncard_singleton]
            have h3 : 0 < A.ncard := (Set.ncard_pos hA_fin).mpr ⟨v, hvA⟩
            have h4 : A.ncard ≤ n := h_card A hA
            omega
          have h_ins_eq : A ∩ ↑(insert v s) = insert v (A ∩ ↑s) := by
            ext u
            simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
            exact ⟨fun ⟨huA, huv⟩ ↦ huv.elim Or.inl (fun hus ↦ Or.inr ⟨huA, hus⟩),
                   fun huv ↦ huv.elim (fun h ↦ ⟨h ▸ hvA, Or.inl h⟩) (fun ⟨huA, hus⟩ ↦ ⟨huA, Or.inr hus⟩)⟩
          have hv_not_As : v ∉ A ∩ ↑s := fun ⟨_, hvs⟩ ↦ hv hvs
          have h_ins_ncard : (A ∩ ↑(insert v s)).ncard = (A ∩ ↑s).ncard + 1 := by
            rw [h_ins_eq, Set.ncard_insert_of_notMem hv_not_As hAs_fin]
          let used : Finset (Fin (2 * n)) := (hAs_fin.toFinset).image blk
          have h_used_card : used.card < n := by
            have h1 : used.card ≤ (hAs_fin.toFinset).card := Finset.card_image_le
            have h2 : (hAs_fin.toFinset).card = (A ∩ ↑s).ncard := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            omega
          let free : Finset (Fin (2 * n)) := Finset.univ \ used
          have h_free_card : n ≤ free.card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, Fintype.card_fin]
            omega
          have h_free_le : ∀ c ∈ free,
              2 * 2 ^ (A ∩ ↑s).ncard ≤ wInj (Function.update blk v c) (insert v s) A := by
            intro c hc
            have hc_not : ∀ u ∈ A ∩ ↑s, blk u ≠ c := by
              intro u hu h_eq
              have hc_used : c ∈ used :=
                Finset.mem_image.mpr ⟨u, (Set.Finite.mem_toFinset hAs_fin).mpr hu, h_eq⟩
              exact (Finset.mem_sdiff.mp hc).2 hc_used
            rw [wInj_pos (update_injOn_insert_inter hv h_inj hc_not), h_ins_ncard, pow_succ']
          have h_sum_free : (∑ c ∈ free, (2 * 2 ^ (A ∩ ↑s).ncard)) ≤
              ∑ c : Fin (2 * n), wInj (Function.update blk v c) (insert v s) A := by
            calc ∑ c ∈ free, (2 * 2 ^ (A ∩ ↑s).ncard)
                ≤ ∑ c ∈ free, wInj (Function.update blk v c) (insert v s) A :=
                  Finset.sum_le_sum h_free_le
              _ ≤ ∑ c : Fin (2 * n), wInj (Function.update blk v c) (insert v s) A :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
          rw [Finset.sum_const, smul_eq_mul] at h_sum_free
          calc (2 * n) * 2 ^ (A ∩ ↑s).ncard
              = n * (2 * 2 ^ (A ∩ ↑s).ncard) := by ring
            _ ≤ free.card * (2 * 2 ^ (A ∩ ↑s).ncard) := Nat.mul_le_mul_right _ h_free_card
            _ ≤ _ := h_sum_free
        · have h_ins_eq : A ∩ ↑(insert v s) = A ∩ ↑s := by
            ext u
            simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
            exact ⟨fun ⟨huA, huv⟩ ↦ ⟨huA, huv.resolve_left (fun h ↦ hvA (h ▸ huA))⟩,
                   fun ⟨huA, hus⟩ ↦ ⟨huA, Or.inr hus⟩⟩
          have h_term : ∀ c : Fin (2 * n),
              wInj (Function.update blk v c) (insert v s) A = 2 ^ (A ∩ ↑s).ncard := by
            intro c
            rw [wInj_pos, h_ins_eq]
            rw [h_ins_eq]
            intro x hx y hy hxy
            have hx_ne : x ≠ v := fun h ↦ hv (h ▸ Finset.mem_coe.mp hx.2)
            have hy_ne : y ≠ v := fun h ↦ hv (h ▸ Finset.mem_coe.mp hy.2)
            rw [Function.update_of_ne hx_ne, Function.update_of_ne hy_ne] at hxy
            exact h_inj hx hy hxy
          simp_rw [h_term]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      · rw [wInj_neg h_inj, mul_zero]
        exact Nat.zero_le _
    have h_sum_all : (2 * n) * (∑ A ∈ F_fin, wInj blk s A) ≤
        ∑ c : Fin (2 * n), ∑ A ∈ F_fin, wInj (Function.update blk v c) (insert v s) A := by
      rw [Finset.mul_sum, ← Finset.sum_comm]
      exact Finset.sum_le_sum h_step_A
    have h_univ_ne : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨c_star, _, hc_max⟩ :=
      Finset.univ.exists_max_image (fun c ↦ ∑ A ∈ F_fin, wInj (Function.update blk v c) (insert v s) A) h_univ_ne
    have h_ub : (∑ c : Fin (2 * n), ∑ A ∈ F_fin, wInj (Function.update blk v c) (insert v s) A) ≤
        (2 * n) * ∑ A ∈ F_fin, wInj (Function.update blk v c_star) (insert v s) A := by
      calc ∑ c : Fin (2 * n), ∑ A ∈ F_fin, wInj (Function.update blk v c) (insert v s) A
          ≤ ∑ _c : Fin (2 * n), ∑ A ∈ F_fin, wInj (Function.update blk v c_star) (insert v s) A :=
            Finset.sum_le_sum (fun c hc ↦ hc_max c hc)
        _ = (2 * n) * ∑ A ∈ F_fin, wInj (Function.update blk v c_star) (insert v s) A := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h_le_c_star : (∑ A ∈ F_fin, wInj blk s A) ≤
        ∑ A ∈ F_fin, wInj (Function.update blk v c_star) (insert v s) A :=
      Nat.le_of_mul_le_mul_left (le_trans h_sum_all h_ub) (by omega)
    exact ⟨Function.update blk v c_star, le_trans h_ih h_le_c_star⟩

lemma exists_injOn_block_map {α : Type} {F : Set (Set α)} {n : ℕ}
    (hn : n > 0) (hF_fin : F.Finite) (hunif : ∀ A ∈ F, A.ncard = n) :
    ∃ blk : α → Fin (2 * n),
      F.ncard ≤ 2 ^ n * {A ∈ F | Set.InjOn blk A}.ncard := by
  classical
  have h_mem_fin : ∀ A ∈ F, A.Finite := fun A hA ↦
    Set.finite_of_ncard_pos (by rw [hunif A hA]; exact hn)
  have hU_fin : (⋃₀ F).Finite := hF_fin.sUnion h_mem_fin
  let F_fin : Finset (Set α) := hF_fin.toFinset
  let s : Finset α := hU_fin.toFinset
  have h_fin' : ∀ A ∈ F_fin, A.Finite := fun A hA ↦
    h_mem_fin A ((Set.Finite.mem_toFinset hF_fin).mp hA)
  have h_card' : ∀ A ∈ F_fin, A.ncard ≤ n := fun A hA ↦
    (hunif A ((Set.Finite.mem_toFinset hF_fin).mp hA)).le
  obtain ⟨blk, h_le⟩ := exists_injOn_block_map_aux F_fin s hn h_fin' h_card'
  refine ⟨blk, ?_⟩
  have hF_card : F_fin.card = F.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have h_term : ∀ A ∈ F_fin,
      wInj blk s A = if Set.InjOn blk A then 2 ^ n else 0 := by
    intro A hA
    have hAF : A ∈ F := (Set.Finite.mem_toFinset hF_fin).mp hA
    have hAs : A ∩ ↑s = A := by
      rw [Set.Finite.coe_toFinset, Set.inter_eq_self_of_subset_left (Set.subset_sUnion_of_mem hAF)]
    by_cases h_inj : Set.InjOn blk A
    · rw [if_pos h_inj, wInj_pos (by rw [hAs]; exact h_inj), hAs, hunif A hAF]
    · rw [if_neg h_inj, wInj_neg (by rw [hAs]; exact h_inj)]
  rw [hF_card, Finset.sum_congr rfl h_term, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_comm] at h_le
  have h_filter_card : (F_fin.filter (fun A ↦ Set.InjOn blk A)).card =
      {A ∈ F | Set.InjOn blk A}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext A
    dsimp [F_fin]
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
  rw [h_filter_card] at h_le
  exact h_le

noncomputable def wSep {α : Type*} (C₀ : Set α) (s : Finset α) (K A : Set α) : ℕ :=
  @ite ℕ (A ∩ ↑s ∩ C₀ = K ∩ ↑s) (Classical.propDecidable _) (2 ^ (A ∩ ↑s).ncard) 0

lemma wSep_pos {α : Type*} {C₀ : Set α} {s : Finset α} {K A : Set α}
    (h : A ∩ ↑s ∩ C₀ = K ∩ ↑s) : wSep C₀ s K A = 2 ^ (A ∩ ↑s).ncard := by
  unfold wSep
  exact if_pos h

lemma wSep_neg {α : Type*} {C₀ : Set α} {s : Finset α} {K A : Set α}
    (h : A ∩ ↑s ∩ C₀ ≠ K ∩ ↑s) : wSep C₀ s K A = 0 := by
  unfold wSep
  exact if_neg h

lemma exists_sep_partition_aux {α : Type} [DecidableEq α]
    {ι : Type} (J : Finset ι) (S_fam : ι → Finset (Set α)) (K_map : ι → Set α)
    (s : Finset α)
    (h_fin : ∀ j ∈ J, ∀ A ∈ S_fam j, A.Finite)
    (h_sub : ∀ j ∈ J, ∀ A ∈ S_fam j, K_map j ⊆ A) :
    ∃ C₀ : Set α,
      (∑ j ∈ J, (S_fam j).card) ≤
        ∑ j ∈ J, ∑ A ∈ S_fam j, wSep C₀ s (K_map j) A := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_⟩
    apply Finset.sum_le_sum
    intro j _
    have h_one : ∀ A ∈ S_fam j, wSep (∅ : Set α) ∅ (K_map j) A = 1 := by
      intro A _
      rw [wSep_pos] <;> simp
    rw [Finset.sum_congr rfl h_one, Finset.sum_const, smul_eq_mul, mul_one]
  | @insert v s hv ih =>
    obtain ⟨C₀, h_ih⟩ := ih
    let C₁ : Set α := insert v C₀
    let C₂ : Set α := C₀ \ {v}
    have h_step : ∀ j ∈ J, ∀ A ∈ S_fam j,
        2 * wSep C₀ s (K_map j) A ≤
          wSep C₁ (insert v s) (K_map j) A + wSep C₂ (insert v s) (K_map j) A := by
      intro j hj A hA
      by_cases h_eq : A ∩ ↑s ∩ C₀ = K_map j ∩ ↑s
      · rw [wSep_pos h_eq]
        have hA_fin : A.Finite := h_fin j hj A hA
        have hAs_fin : (A ∩ ↑s).Finite := hA_fin.subset Set.inter_subset_left
        have hK_sub_A : K_map j ⊆ A := h_sub j hj A hA
        by_cases hvA : v ∈ A
        · have h_ins_eq : A ∩ ↑(insert v s) = insert v (A ∩ ↑s) := by
            ext u
            simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
            exact ⟨fun ⟨huA, huv⟩ ↦ huv.elim Or.inl (fun hus ↦ Or.inr ⟨huA, hus⟩),
                   fun huv ↦ huv.elim (fun h ↦ ⟨h ▸ hvA, Or.inl h⟩) (fun ⟨huA, hus⟩ ↦ ⟨huA, Or.inr hus⟩)⟩
          have hv_not_As : v ∉ A ∩ ↑s := fun ⟨_, hvs⟩ ↦ hv hvs
          have h_ins_ncard : (A ∩ ↑(insert v s)).ncard = (A ∩ ↑s).ncard + 1 := by
            rw [h_ins_eq, Set.ncard_insert_of_notMem hv_not_As hAs_fin]
          by_cases hvK : v ∈ K_map j
          · have hC₁_eq : A ∩ ↑(insert v s) ∩ C₁ = K_map j ∩ ↑(insert v s) := by
              ext u
              simp only [C₁, Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
              constructor
              · rintro ⟨⟨huA, rfl | hus⟩, huv | huC₀⟩
                · exact ⟨hvK, Or.inl rfl⟩
                · exact ⟨hvK, Or.inl rfl⟩
                · subst huv; exact ⟨hvK, Or.inl rfl⟩
                · have huK : u ∈ K_map j ∩ ↑s := by rw [← h_eq]; exact ⟨⟨huA, hus⟩, huC₀⟩
                  exact ⟨huK.1, Or.inr huK.2⟩
              · rintro ⟨huK, rfl | hus⟩
                · exact ⟨⟨hvA, Or.inl rfl⟩, Or.inl rfl⟩
                · have huAsC : u ∈ A ∩ ↑s ∩ C₀ := by rw [h_eq]; exact ⟨huK, hus⟩
                  exact ⟨⟨huAsC.1.1, Or.inr huAsC.1.2⟩, Or.inr huAsC.2⟩
            rw [wSep_pos hC₁_eq, h_ins_ncard, pow_succ']
            omega
          · have hC₂_eq : A ∩ ↑(insert v s) ∩ C₂ = K_map j ∩ ↑(insert v s) := by
              ext u
              simp only [C₂, Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff,
                Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨huA, rfl | hus⟩, ⟨huC₀, huv⟩⟩
                · exact absurd rfl huv
                · have huK : u ∈ K_map j ∩ ↑s := by rw [← h_eq]; exact ⟨⟨huA, hus⟩, huC₀⟩
                  exact ⟨huK.1, Or.inr huK.2⟩
              · rintro ⟨huK, rfl | hus⟩
                · exact absurd huK hvK
                · have huAsC : u ∈ A ∩ ↑s ∩ C₀ := by rw [h_eq]; exact ⟨huK, hus⟩
                  have huv : u ≠ v := fun h ↦ hv (h ▸ hus)
                  exact ⟨⟨huAsC.1.1, Or.inr huAsC.1.2⟩, ⟨huAsC.2, huv⟩⟩
            rw [wSep_pos hC₂_eq, h_ins_ncard, pow_succ']
            omega
        · have hvK : v ∉ K_map j := fun h ↦ hvA (hK_sub_A h)
          have h_ins_A : A ∩ ↑(insert v s) = A ∩ ↑s := by
            ext u
            simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
            exact ⟨fun ⟨huA, huv⟩ ↦ ⟨huA, huv.resolve_left (fun h ↦ hvA (h ▸ huA))⟩,
                   fun ⟨huA, hus⟩ ↦ ⟨huA, Or.inr hus⟩⟩
          have h_ins_K : K_map j ∩ ↑(insert v s) = K_map j ∩ ↑s := by
            ext u
            simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff]
            exact ⟨fun ⟨huK, huv⟩ ↦ ⟨huK, huv.resolve_left (fun h ↦ hvK (h ▸ huK))⟩,
                   fun ⟨huK, hus⟩ ↦ ⟨huK, Or.inr hus⟩⟩
          have hC₁_eq : A ∩ ↑(insert v s) ∩ C₁ = K_map j ∩ ↑(insert v s) := by
            rw [h_ins_A, h_ins_K, ← h_eq]
            ext u
            simp only [C₁, Set.mem_inter_iff, Set.mem_insert_iff]
            exact ⟨fun ⟨⟨huA, hus⟩, huv⟩ ↦ ⟨⟨huA, hus⟩, huv.resolve_left (fun h ↦ hvA (h ▸ huA))⟩,
                   fun ⟨huAs, huC₀⟩ ↦ ⟨huAs, Or.inr huC₀⟩⟩
          have hC₂_eq : A ∩ ↑(insert v s) ∩ C₂ = K_map j ∩ ↑(insert v s) := by
            rw [h_ins_A, h_ins_K, ← h_eq]
            ext u
            simp only [C₂, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨fun ⟨huAs, ⟨huC₀, _⟩⟩ ↦ ⟨huAs, huC₀⟩,
                   fun ⟨⟨huA, hus⟩, huC₀⟩ ↦ ⟨⟨huA, hus⟩, ⟨huC₀, fun h ↦ hvA (h ▸ huA)⟩⟩⟩
          rw [wSep_pos hC₁_eq, wSep_pos hC₂_eq, h_ins_A]
          omega
      · rw [wSep_neg h_eq, mul_zero]
        exact Nat.zero_le _
    have h_sum_step : 2 * (∑ j ∈ J, ∑ A ∈ S_fam j, wSep C₀ s (K_map j) A) ≤
        (∑ j ∈ J, ∑ A ∈ S_fam j, wSep C₁ (insert v s) (K_map j) A) +
        (∑ j ∈ J, ∑ A ∈ S_fam j, wSep C₂ (insert v s) (K_map j) A) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (h_step j hj)
    rcases le_total
        (∑ j ∈ J, ∑ A ∈ S_fam j, wSep C₁ (insert v s) (K_map j) A)
        (∑ j ∈ J, ∑ A ∈ S_fam j, wSep C₂ (insert v s) (K_map j) A) with h12 | h21
    · refine ⟨C₂, ?_⟩
      omega
    · refine ⟨C₁, ?_⟩
      omega

lemma exists_fiber_le_mul_ncard {β γ : Type*} {G : Set β} {P : Set γ} (f : β → γ)
    (hG_fin : G.Finite) (hP_fin : P.Finite) (hP_ne : P.Nonempty)
    (hf : ∀ x ∈ G, f x ∈ P) :
    ∃ y ∈ P, G.ncard ≤ P.ncard * {x ∈ G | f x = y}.ncard := by
  classical
  let G_fin := hG_fin.toFinset
  let P_fin := hP_fin.toFinset
  have hP_fin_ne : P_fin.Nonempty := by
    rcases hP_ne with ⟨y₀, hy₀⟩
    exact ⟨y₀, (Set.Finite.mem_toFinset hP_fin).mpr hy₀⟩
  obtain ⟨y_star, hy_star_P, hy_max⟩ :=
    P_fin.exists_max_image (fun y ↦ (G_fin.filter (fun x ↦ f x = y)).card) hP_fin_ne
  refine ⟨y_star, (Set.Finite.mem_toFinset hP_fin).mp hy_star_P, ?_⟩
  have hG_card : G.ncard = G_fin.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hP_card : P.ncard = P_fin.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have h_fib_card : ∀ y, {x ∈ G | f x = y}.ncard = (G_fin.filter (fun x ↦ f x = y)).card := by
    intro y
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [G_fin]
  rw [hG_card, hP_card, h_fib_card y_star]
  have h_maps : ∀ x ∈ G_fin, f x ∈ P_fin := fun x hx ↦
    (Set.Finite.mem_toFinset hP_fin).mpr (hf x ((Set.Finite.mem_toFinset hG_fin).mp hx))
  rw [Finset.card_eq_sum_card_fiberwise h_maps]
  calc ∑ y ∈ P_fin, (G_fin.filter (fun x ↦ f x = y)).card
      ≤ ∑ _y ∈ P_fin, (G_fin.filter (fun x ↦ f x = y_star)).card :=
        Finset.sum_le_sum (fun y hy ↦ hy_max y hy)
    _ = P_fin.card * (G_fin.filter (fun x ↦ f x = y_star)).card := by
        rw [Finset.sum_const, smul_eq_mul]

lemma exists_injOn_fin_n_block_map {α : Type} {F : Set (Set α)} {n : ℕ}
    (hn : n > 0) (hF_fin : F.Finite) (hF_ne : F.Nonempty) (hunif : ∀ A ∈ F, A.ncard = n) :
    ∃ blk : α → Fin n,
      F.ncard ≤ 8 ^ n * {A ∈ F | Set.InjOn blk A}.ncard := by
  classical
  obtain ⟨blk₀, h_le₀⟩ := exists_injOn_block_map hn hF_fin hunif
  let G₀ : Set (Set α) := {A ∈ F | Set.InjOn blk₀ A}
  have hG₀_fin : G₀.Finite := hF_fin.subset (fun _ h ↦ h.1)
  let P : Set (Set (Fin (2 * n))) := Set.univ
  have hP_fin : P.Finite := Set.finite_univ
  have hP_ne : P.Nonempty := ⟨∅, Set.mem_univ ∅⟩
  obtain ⟨I, _, hI_le⟩ :=
    exists_fiber_le_mul_ncard (fun A ↦ blk₀ '' A) hG₀_fin hP_fin hP_ne (fun _ _ ↦ Set.mem_univ _)
  have hP_ncard : P.ncard = 4 ^ n := by
    dsimp [P]
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
    have : 2 ^ (2 * n) = (2 ^ 2) ^ n := pow_mul 2 2 n
    exact this
  rw [hP_ncard] at hI_le
  have hF_pos : 0 < F.ncard := (Set.ncard_pos hF_fin).mpr hF_ne
  have h8 : 8 ^ n = 2 ^ n * 4 ^ n := by rw [← mul_pow]; rfl
  have h_fib_pos : 0 < {A ∈ G₀ | blk₀ '' A = I}.ncard := by
    by_contra h0
    have h_eq0 : {A ∈ G₀ | blk₀ '' A = I}.ncard = 0 := by omega
    rw [h_eq0, mul_zero] at hI_le
    have hG₀_eq0 : G₀.ncard = 0 := by omega
    rw [hG₀_eq0, mul_zero] at h_le₀
    omega
  have h_fib_ne : {A ∈ G₀ | blk₀ '' A = I}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  rcases h_fib_ne with ⟨A₀, ⟨hA₀F, hA₀_inj⟩, hA₀_I⟩
  have hI_ncard : I.ncard = n := by
    rw [← hA₀_I, hA₀_inj.ncard_image, hunif A₀ hA₀F]
  have hI_fin : I.Finite := Set.toFinite I
  have : Finite I := hI_fin.to_subtype
  have hI_card_coe : Nat.card I = n := by rw [Nat.card_coe_set_eq, hI_ncard]
  have e : I ≃ Fin n := Finite.equivFinOfCardEq hI_card_coe
  let proj : Fin (2 * n) → Fin n := fun y ↦ if hy : y ∈ I then e ⟨y, hy⟩ else ⟨0, hn⟩
  let blk : α → Fin n := fun x ↦ proj (blk₀ x)
  refine ⟨blk, ?_⟩
  have h_sub : {A ∈ G₀ | blk₀ '' A = I} ⊆ {A ∈ F | Set.InjOn blk A} := by
    intro A ⟨⟨hAF, hA_inj⟩, hA_I⟩
    refine ⟨hAF, ?_⟩
    intro x hx y hy hxy
    have hxI : blk₀ x ∈ I := by rw [← hA_I]; exact ⟨x, hx, rfl⟩
    have hyI : blk₀ y ∈ I := by rw [← hA_I]; exact ⟨y, hy, rfl⟩
    dsimp [blk, proj] at hxy
    rw [dif_pos hxI, dif_pos hyI] at hxy
    have h_eq_sub : (⟨blk₀ x, hxI⟩ : I) = ⟨blk₀ y, hyI⟩ := e.injective hxy
    have h_eq_blk₀ : blk₀ x = blk₀ y := Subtype.ext_iff.mp h_eq_sub
    exact hA_inj hx hy h_eq_blk₀
  have h_ncard_sub : {A ∈ G₀ | blk₀ '' A = I}.ncard ≤ {A ∈ F | Set.InjOn blk A}.ncard :=
    Set.ncard_le_ncard h_sub (hF_fin.subset (fun _ h ↦ h.1))
  calc F.ncard ≤ 2 ^ n * G₀.ncard := h_le₀
    _ ≤ 2 ^ n * (4 ^ n * {A ∈ G₀ | blk₀ '' A = I}.ncard) := Nat.mul_le_mul_left _ hI_le
    _ = 8 ^ n * {A ∈ G₀ | blk₀ '' A = I}.ncard := by rw [h8, mul_assoc]
    _ ≤ 8 ^ n * {A ∈ F | Set.InjOn blk A}.ncard := Nat.mul_le_mul_left _ h_ncard_sub

lemma image_blk_eq_univ {α : Type} {A : Set α} {n : ℕ} {blk : α → Fin n}
    (hA_card : A.ncard = n) (hA_inj : Set.InjOn blk A) :
    blk '' A = Set.univ := by
  have h_img_card : (blk '' A).ncard = n := by
    rw [hA_inj.ncard_image, hA_card]
  have h_univ_card : (Set.univ : Set (Fin n)).ncard = n := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega) (Set.toFinite _)

lemma sum_block_ncard_eq {α : Type} [DecidableEq α] {H : Set (Set α)} {n k : ℕ}
    {blk : α → Fin n} {s : Finset α} (t : Fin n)
    (hH_fin : H.Finite)
    (hH_unif : ∀ A ∈ H, A.ncard = n)
    (hH_inj : ∀ A ∈ H, Set.InjOn blk A)
    (hH_sub_s : ∀ A ∈ H, A ⊆ ↑s) :
    (∑ u ∈ s.filter (fun u ↦ blk u = t), {A ∈ H | u ∈ A}.ncard) = H.ncard ∧
    ∀ (col_t : α → Option (Fin k)) (b : Fin k),
      (∑ u ∈ (s.filter (fun u ↦ blk u = t)).filter (fun u ↦ col_t u = some b),
        {A ∈ H | u ∈ A}.ncard) =
        {A ∈ H | ∀ x ∈ A, blk x = t → col_t x = some b}.ncard := by
  classical
  let H_fin := hH_fin.toFinset
  let B_t := s.filter (fun u ↦ blk u = t)
  have h_ex : ∀ A ∈ H, ∃ u, B_t.filter (fun v ↦ v ∈ A) = {u} := by
    intro A hA
    have h_univ := image_blk_eq_univ (hH_unif A hA) (hH_inj A hA)
    have ht : t ∈ blk '' A := by rw [h_univ]; exact Set.mem_univ t
    rcases ht with ⟨u, huA, hut⟩
    have hus : u ∈ s := hH_sub_s A hA huA
    refine ⟨u, Finset.ext (fun v ↦ ?_)⟩
    simp only [B_t, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨⟨_, hvt⟩, hvA⟩ ↦ hH_inj A hA hvA huA (hvt.trans hut.symm),
           fun h ↦ h ▸ ⟨⟨hus, hut⟩, huA⟩⟩
  have h_fib : ∀ u, {A ∈ H | u ∈ A}.ncard = ∑ A ∈ H_fin, if u ∈ A then 1 else 0 := by
    intro u
    rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
    congr 1
    ext A
    simp [H_fin]
  constructor
  · simp_rw [h_fib]
    rw [Finset.sum_comm]
    have h_one : ∀ A ∈ H_fin, (∑ x ∈ B_t, if x ∈ A then 1 else 0) = 1 := by
      intro A hA
      rcases h_ex A ((Set.Finite.mem_toFinset hH_fin).mp hA) with ⟨u, hu⟩
      rw [Finset.sum_boole, Nat.cast_id, hu, Finset.card_singleton]
    rw [Finset.sum_congr rfl h_one, Finset.sum_const, smul_eq_mul, mul_one,
        ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  · intro col_t b
    simp_rw [h_fib]
    rw [Finset.sum_comm]
    have h_ind : ∀ A ∈ H_fin,
        (∑ u ∈ B_t.filter (fun u ↦ col_t u = some b), if u ∈ A then 1 else 0) =
          if (∀ x ∈ A, blk x = t → col_t x = some b) then 1 else 0 := by
      intro A hA
      have hAH : A ∈ H := (Set.Finite.mem_toFinset hH_fin).mp hA
      rcases h_ex A hAH with ⟨u, hu⟩
      have hu_mem : u ∈ B_t.filter (fun v ↦ v ∈ A) := by rw [hu]; exact Finset.mem_singleton_self u
      have huB : u ∈ B_t := (Finset.mem_filter.mp hu_mem).1
      have huA : u ∈ A := (Finset.mem_filter.mp hu_mem).2
      have hut : blk u = t := (Finset.mem_filter.mp huB).2
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_comm, hu, Finset.filter_singleton]
      by_cases h_col : col_t u = some b
      · have h_all : ∀ x ∈ A, blk x = t → col_t x = some b := by
          intro x hxA hxt
          have hxu : x = u := hH_inj A hAH hxA huA (hxt.trans hut.symm)
          rw [hxu, h_col]
        rw [if_pos h_col, if_pos h_all, Finset.card_singleton]
      · have h_not_all : ¬ (∀ x ∈ A, blk x = t → col_t x = some b) :=
          fun h ↦ h_col (h u huA hut)
        rw [if_neg h_col, if_neg h_not_all, Finset.card_empty]
    rw [Finset.sum_congr rfl h_ind, Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
    congr 1
    ext A
    simp [H_fin]

lemma exists_block_step {α : Type} [DecidableEq α] {n k : ℕ} (hk : k > 0)
    {blk : α → Fin n} {s : Finset α} (t : Fin n)
    (H : Fin k → Set (Set α))
    (hH_fin : ∀ b, (H b).Finite)
    (hH_ne : ∀ b, (H b).Nonempty)
    (hH_unif : ∀ b, ∀ A ∈ H b, A.ncard = n)
    (hH_inj : ∀ b, ∀ A ∈ H b, Set.InjOn blk A)
    (hH_sub_s : ∀ b, ∀ A ∈ H b, A ⊆ ↑s) :
    (∃ b : Fin k, ∃ v ∈ s.filter (fun u ↦ blk u = t),
      (H b).ncard ≤ 4 * k * {A ∈ H b | v ∈ A}.ncard) ∨
    (∃ col_t : α → Option (Fin k), ∀ b : Fin k,
      (H b).ncard ≤ 8 * k * {A ∈ H b | ∀ x ∈ A, blk x = t → col_t x = some b}.ncard) := by
  classical
  let B_t := s.filter (fun u ↦ blk u = t)
  let T : Fin k → ℕ := fun b ↦ (H b).ncard / (4 * k)
  let w : Fin k → α → ℕ := fun b u ↦ {A ∈ H b | u ∈ A}.ncard
  have h4k_pos : 4 * k > 0 := by omega
  by_cases h_heavy : ∃ b : Fin k, ∃ v ∈ B_t, T b < w b v
  · left
    rcases h_heavy with ⟨b, v, hv, hlt⟩
    refine ⟨b, v, hv, ?_⟩
    have h1 : (H b).ncard < 4 * k * (T b + 1) := Nat.lt_mul_div_succ (H b).ncard h4k_pos
    have h2 : 4 * k * (T b + 1) ≤ 4 * k * w b v := Nat.mul_le_mul_left (4 * k) hlt
    exact (lt_of_lt_of_le h1 h2).le
  · right
    have h_cap : ∀ b : Fin k, ∀ v ∈ B_t, w b v ≤ T b := by
      intro b v hv
      exact not_lt.mp (fun hlt ↦ h_heavy ⟨b, v, hv, hlt⟩)
    have hT_pos : ∀ b : Fin k, T b > 0 := by
      intro b
      rcases hH_ne b with ⟨A₀, hA₀⟩
      have h_univ := image_blk_eq_univ (hH_unif b A₀ hA₀) (hH_inj b A₀ hA₀)
      have ht : t ∈ blk '' A₀ := by rw [h_univ]; exact Set.mem_univ t
      rcases ht with ⟨v₀, hv₀A, hv₀t⟩
      have hv₀B : v₀ ∈ B_t := Finset.mem_filter.mpr ⟨hH_sub_s b A₀ hA₀ hv₀A, hv₀t⟩
      have hv₀_pos : 1 ≤ w b v₀ :=
        (Set.ncard_pos ((hH_fin b).subset (fun _ h ↦ h.1))).mpr ⟨A₀, hA₀, hv₀A⟩
      exact lt_of_lt_of_le (by omega) (h_cap b v₀ hv₀B)
    have h_sum : ∀ b : Fin k, 2 * k * T b ≤ ∑ u ∈ B_t, w b u := by
      intro b
      have h_eq := (sum_block_ncard_eq (k := k) t (hH_fin b) (hH_unif b) (hH_inj b) (hH_sub_s b)).1
      dsimp [w, B_t]
      rw [h_eq]
      calc 2 * k * T b ≤ 4 * k * T b := Nat.mul_le_mul_right (T b) (by omega)
        _ ≤ (H b).ncard := Nat.mul_div_le (H b).ncard (4 * k)
    obtain ⟨col_t, h_col⟩ := exists_option_partition_thresholds B_t T hT_pos w h_cap h_sum
    refine ⟨col_t, ?_⟩
    intro b
    have h_eq := (sum_block_ncard_eq t (hH_fin b) (hH_unif b) (hH_inj b) (hH_sub_s b)).2 col_t b
    have h_le := h_col b
    dsimp [w, B_t] at h_le
    rw [h_eq] at h_le
    have h1 : (H b).ncard < 4 * k * (T b + 1) := Nat.lt_mul_div_succ (H b).ncard h4k_pos
    have h2 : T b + 1 ≤ 2 * T b := by have := hT_pos b; omega
    calc (H b).ncard ≤ 4 * k * (T b + 1) := h1.le
      _ ≤ 4 * k * (2 * T b) := Nat.mul_le_mul_left (4 * k) h2
      _ = 8 * k * T b := by ring
      _ ≤ 8 * k * {A ∈ H b | ∀ x ∈ A, blk x = t → col_t x = some b}.ncard :=
        Nat.mul_le_mul_left (8 * k) h_le

lemma exists_sunflower_of_spread {α : Type} {F : Set (Set α)} {n k : ℕ}
    (hn : 2 ≤ n) (hk : 3 ≤ k) (hF_ne : F.Nonempty) (hunif : ∀ A ∈ F, A.ncard = n)
    (ih : ∀ m < n, m > 0 → ∀ {β : Type} (G : Set (Set β)),
      (∀ B ∈ G, B.ncard = m) → (c_base k) ^ m < G.ncard → ∃ S ⊆ G, S.ncard = k ∧ IsSunflower S)
    (h_spread : ∀ Z : Set α, (c_base k) ^ Z.ncard * {A ∈ F | Z ⊆ A}.ncard ≤ F.ncard) :
    ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  sorry

lemma exists_sunflower_main (n k : ℕ) (hn : n > 0) :
    ∀ {α : Type} (F : Set (Set α)),
      (∀ A ∈ F, A.ncard = n) → (c_base k) ^ n < F.ncard →
      ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α F hunif hcard
    have hc4 : 4 ≤ c_base k := c_base_ge_four k
    have hc_pos : 0 < c_base k := by omega
    have hpow_ge : 4 ≤ (c_base k) ^ n :=
      le_trans hc4 (Nat.le_self_pow (by omega) (c_base k))
    rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · have hk_eq : k = 0 := by omega
      subst hk_eq
      exact ⟨∅, Set.empty_subset F, Set.ncard_empty (Set α), isSunflower_empty⟩
    · have hne : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      rcases hne with ⟨A, hA⟩
      exact ⟨{A}, Set.singleton_subset_iff.mpr hA, Set.ncard_singleton A, isSunflower_singleton A⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
      · have hF : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
        have h1 : 1 < F.ncard := by omega
        obtain ⟨A, B, hA, hB, hAB⟩ := (Set.one_lt_ncard_iff hF).mp h1
        refine ⟨{A, B}, ?_, Set.ncard_pair hAB, isSunflower_pair A B⟩
        intro X hX
        rcases hX with rfl | rfl <;> assumption
      · obtain ⟨W, _, hW_lt, hlink_ne, _, hlink_unif, h_spread⟩ :=
          exists_spread_link_of_gt_pow hn hc_pos hunif hcard
        apply exists_sunflower_of_link (T := W)
        set m := n - W.ncard
        have hm_pos : 0 < m := by omega
        have hm_le : m ≤ n := Nat.sub_le n W.ncard
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
        · have hm_eq : m = 1 := hm1.symm
          have hG_card : (c_base k) ^ 1 ≤ (link F W).ncard := by
            rw [hm_eq] at hlink_unif
            exact ncard_ge_pow_of_spread (by omega) hlink_ne hlink_unif h_spread
          have hk_le : k ≤ (link F W).ncard := by
            have := k_lt_c_base k
            rw [pow_one] at hG_card
            omega
          obtain ⟨S', hS'G, hS'card⟩ := Set.exists_subset_card_eq hk_le
          have h1unif : ∀ B ∈ link F W, B.ncard = 1 := by
            intro B hB
            rw [hlink_unif B hB, hm_eq]
          exact ⟨S', hS'G, hS'card, isSunflower_of_subset hS'G (isSunflower_of_ncard_eq_one h1unif)⟩
        · apply exists_sunflower_of_spread hm2 hk3 hlink_ne hlink_unif _ h_spread
          intro m' hm' hm'_pos β G hG_unif hG_card
          exact ih m' (lt_of_lt_of_le hm' hm_le) hm'_pos G hG_unif hG_card

/--
Is it true that $f(n,k) < c_k^n$ for some constant $c_k>0$ and for all $n > 0$?
-/
theorem erdos_20 : ∃ (c : ℕ → ℕ), ∀ n k, n > 0 → f n k < (c k) ^ n := by
  refine ⟨fun k ↦ 2 * c_base k, ?_⟩
  intro n k hn
  have h_le : f n k ≤ (c_base k) ^ n + 1 := by
    apply f_le_of_forall
    intro α F ⟨hunif, hcard⟩
    exact exists_sunflower_main n k hn F hunif (by omega)
  have hc4 : 4 ≤ c_base k := c_base_ge_four k
  have h_lt : (c_base k) ^ n + 1 < (2 * c_base k) ^ n := by
    rw [mul_pow]
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    have hpow_ge : 4 ≤ (c_base k) ^ n :=
      le_trans hc4 (Nat.le_self_pow (by omega) (c_base k))
    calc (c_base k) ^ n + 1 < 2 * (c_base k) ^ n := by omega
      _ ≤ 2 ^ n * (c_base k) ^ n := Nat.mul_le_mul_right _ h2n
  exact lt_of_le_of_lt h_le h_lt

-- TODO(firsching): add the various known bounds as variants.

end Erdos20

theorem Erdos20.erdos_20.disproof : ¬ (type_of% @Erdos20.erdos_20) := sorry
