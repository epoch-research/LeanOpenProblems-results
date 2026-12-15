import Submission.AgentP_Digits
import Submission.AgentM_Costas

/-!
# Marked mixed-radix stages and their conflict graphs

The marked encoding identifies the unordered pair of stage lengths in every
two-sum, including diagonal sums. An independent set in each stage's graph
against all raw lower stages therefore yields one globally Sidon union. This
is a conditional combinatorial theorem: no large independent sets are
asserted, and it does not prove Erdős problem 39.
-/

namespace AgentP

/-- A finite packed word ignores any number of trailing zero positions. -/
theorem guardPack_trailing_zero (n k : ℕ) (q d : ℕ → ℕ) (hkn : k ≤ n)
    (hz : ∀ i, k ≤ i → d i = 0) :
    AgentM.guardPack n q d = AgentM.guardPack k q d := by
  induction k generalizing n q d with
  | zero =>
    induction n generalizing q d with
    | zero => rfl
    | succ n ih =>
      have htail : ∀ i, 0 ≤ i → d (i+1) = 0 := by
        intro i hi
        exact hz (i+1) (by omega)
      have ht := ih (fun i => q (i+1)) (fun i => d (i+1)) (by omega) htail
      simp [AgentM.guardPack, hz 0 (by omega), ht]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have htail : ∀ i, k ≤ i → d (i+1) = 0 := by
        intro i hi
        exact hz (i+1) (by omega)
      have ht := ih n (fun i => q (i+1)) (fun i => d (i+1)) (by omega) htail
      simpa only [AgentM.guardPack] using congrArg (fun x => d 0 + (2*q 0)*x) ht

/-- Marked digits: the stage is active precisely below its length. -/
def markedWord (B d : ℕ → ℕ) (k i : ℕ) : ℕ :=
  markedDigit (B i) (d i) (decide (i < k))

/-- The variable-radix code; radix at `i` is `4*B i`. -/
def markedCode (B d : ℕ → ℕ) (k : ℕ) : ℕ :=
  AgentM.guardPack k (fun i => 2 * B i) (markedWord B d k)

lemma markedWord_lt (B d : ℕ → ℕ) (k i : ℕ) (hB : 0 < B i)
    (hd : d i < B i) : markedWord B d k i < 2 * B i := by
  unfold markedWord markedDigit
  split <;> simp_all
  omega

/-- The two survival-count functions of initial intervals determine their
unordered pair of lengths, even if some lengths are zero or repeated. -/
theorem threshold_counts_recover_pair (i k j l n : ℕ)
    (hi : i < n) (hk : k < n) (hj : j < n) (hl : l < n)
    (h : ∀ r < n,
      (if r < i then 1 else 0) + (if r < k then 1 else 0) =
      (if r < j then 1 else 0) + (if r < l then 1 else 0)) :
    (i = j ∧ k = l) ∨ (i = l ∧ k = j) := by
  have hright : j ≤ max i k ∧ l ≤ max i k := by
    have hr := h (max i k) (max_lt hi hk)
    have hni : ¬ max i k < i := not_lt_of_ge (le_max_left _ _)
    have hnk : ¬ max i k < k := not_lt_of_ge (le_max_right _ _)
    simp only [hni, hnk, if_false, zero_add] at hr
    constructor
    · by_contra hn
      have hh : max i k < j := Nat.lt_of_not_ge hn
      simp only [hh, if_true] at hr
      omega
    · by_contra hn
      have hh : max i k < l := Nat.lt_of_not_ge hn
      simp only [hh, if_true] at hr
      omega
  have hleft : i ≤ max j l ∧ k ≤ max j l := by
    have hr := h (max j l) (max_lt hj hl)
    have hnj : ¬ max j l < j := not_lt_of_ge (le_max_left _ _)
    have hnl : ¬ max j l < l := not_lt_of_ge (le_max_right _ _)
    simp only [hnj, hnl, if_false, zero_add] at hr
    constructor
    · by_contra hn
      have hh : max j l < i := Nat.lt_of_not_ge hn
      simp only [hh, if_true] at hr
      omega
    · by_contra hn
      have hh : max j l < k := Nat.lt_of_not_ge hn
      simp only [hh, if_true] at hr
      omega
  have hmax : max i k = max j l :=
    le_antisymm (max_le hleft.1 hleft.2) (max_le hright.1 hright.2)
  have hcancel : ∀ u v w, u < n → v < n →
      (∀ r < n, (if r < u then 1 else 0) + (if r < w then 1 else 0) =
        (if r < v then 1 else 0) + (if r < w then 1 else 0)) → u = v := by
    intro u v w hu hv hh
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hh' := hh u hu
      simp only [lt_self_iff_false, if_false, zero_add, hlt, if_true] at hh'
      omega
    · have hh' := hh v hv
      simp only [lt_self_iff_false, if_false, zero_add, hgt, if_true] at hh'
      omega
  rcases le_total i k with hik | hki <;> rcases le_total j l with hjl | hlj
  · have heq : k = l := by simpa [max_eq_right hik, max_eq_right hjl] using hmax
    have heq' : i = j := hcancel i j k hi hj (by
      intro r hr
      have hh := h r hr
      rw [← heq] at hh
      omega)
    exact Or.inl ⟨heq', heq⟩
  · have heq : k = j := by simpa [max_eq_right hik, max_eq_left hlj] using hmax
    have heq' : i = l := hcancel i l k hi hl (by
      intro r hr
      have hh := h r hr
      rw [← heq] at hh
      omega)
    exact Or.inr ⟨heq', heq⟩
  · have heq : i = l := by simpa [max_eq_left hki, max_eq_right hjl] using hmax
    have heq' : k = j := hcancel k j i hk hj (by
      intro r hr
      have hh := h r hr
      rw [← heq] at hh
      omega)
    exact Or.inr ⟨heq, heq'⟩
  · have heq : i = j := by simpa [max_eq_left hki, max_eq_left hlj] using hmax
    have heq' : k = l := hcancel k l i hk hl (by
      intro r hr
      have hh := h r hr
      rw [← heq] at hh
      omega)
    exact Or.inl ⟨heq, heq'⟩

/-- Equal marked-code two-sums identify the unordered pair of stage lengths.
All four words and all four lengths may be unrelated or repeated. -/
theorem markedCode_sum_categories
    (B a b c d : ℕ → ℕ) (i j k l : ℕ)
    (hB : ∀ t, 0 < B t)
    (ha : ∀ t, a t < B t) (hb : ∀ t, b t < B t)
    (hc : ∀ t, c t < B t) (hd : ∀ t, d t < B t)
    (hs : markedCode B a i + markedCode B c k =
      markedCode B b j + markedCode B d l) :
    (i = j ∧ k = l) ∨ (i = l ∧ k = j) := by
  let n := i + j + k + l + 1
  have hpad (e : ℕ → ℕ) (v : ℕ) (hv : v ≤ n) :
      AgentM.guardPack n (fun t => 2 * B t) (markedWord B e v) =
        markedCode B e v := by
    unfold markedCode
    apply guardPack_trailing_zero n v _ _ hv
    intro t ht
    simp [markedWord, markedDigit, Nat.not_lt_of_ge ht]
  have hfull : AgentM.guardPack n (fun t => 2 * B t) (markedWord B a i) +
      AgentM.guardPack n (fun t => 2 * B t) (markedWord B c k) =
      AgentM.guardPack n (fun t => 2 * B t) (markedWord B b j) +
      AgentM.guardPack n (fun t => 2 * B t) (markedWord B d l) := by
    rw [hpad a i (by dsimp [n]; omega), hpad c k (by dsimp [n]; omega),
      hpad b j (by dsimp [n]; omega), hpad d l (by dsimp [n]; omega)]
    exact hs
  have hdigits := AgentM.guardPack_sum_reflects n (fun t => 2 * B t)
    (markedWord B a i) (markedWord B c k) (markedWord B b j) (markedWord B d l)
    (by intro t ht; have := hB t; omega)
    (by intro t ht; exact markedWord_lt B a i t (hB t) (ha t))
    (by intro t ht; exact markedWord_lt B c k t (hB t) (hc t))
    (by intro t ht; exact markedWord_lt B b j t (hB t) (hb t))
    (by intro t ht; exact markedWord_lt B d l t (hB t) (hd t)) hfull
  apply threshold_counts_recover_pair i k j l n <;> try (dsimp [n]; omega)
  intro t ht
  have hh := marked_sum_recovers_count (B t) (a t) (c t) (b t) (d t)
    (decide (t < i)) (decide (t < k)) (decide (t < j)) (decide (t < l))
    (ha t) (hc t) (hb t) (hd t) (by simpa [markedWord] using hdigits t ht)
  simpa [activeCount] using hh

/-- Within one stage, equality of marked-code sums reflects equality of
any weighted sum of the underlying, unmarked digits. -/
theorem markedCode_same_stage_weighted_sum
    (B a b c d w : ℕ → ℕ) (k : ℕ)
    (hB : ∀ t, 0 < B t)
    (ha : ∀ t, a t < B t) (hb : ∀ t, b t < B t)
    (hc : ∀ t, c t < B t) (hd : ∀ t, d t < B t)
    (hs : markedCode B a k + markedCode B c k =
      markedCode B b k + markedCode B d k) :
    (∑ t ∈ Finset.range k, w t * a t) + (∑ t ∈ Finset.range k, w t * c t) =
      (∑ t ∈ Finset.range k, w t * b t) + (∑ t ∈ Finset.range k, w t * d t) := by
  have hfull : AgentM.guardPack k (fun t => 2 * B t) (markedWord B a k) +
      AgentM.guardPack k (fun t => 2 * B t) (markedWord B c k) =
      AgentM.guardPack k (fun t => 2 * B t) (markedWord B b k) +
      AgentM.guardPack k (fun t => 2 * B t) (markedWord B d k) := hs
  have hdigit := AgentM.guardPack_sum_reflects k (fun t => 2 * B t)
    (markedWord B a k) (markedWord B c k) (markedWord B b k) (markedWord B d k)
    (by intro t ht; have := hB t; omega)
    (by intro t ht; exact markedWord_lt B a k t (hB t) (ha t))
    (by intro t ht; exact markedWord_lt B c k t (hB t) (hc t))
    (by intro t ht; exact markedWord_lt B b k t (hB t) (hb t))
    (by intro t ht; exact markedWord_lt B d k t (hB t) (hd t)) hfull
  have hdigit' : ∀ t < k, a t + c t = b t + d t := by
    intro t ht
    have hh := hdigit t ht
    simp [markedWord, markedDigit, ht] at hh
    omega
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hh := hdigit' t (Finset.mem_range.mp ht)
  nlinarith

/-- The `k`th raw block, with arbitrary digit words attached to its labels. -/
def markedStage (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (H : ℕ → Finset ℕ) (k : ℕ) : Finset ℕ :=
  (H k).image (fun x => markedCode B (D k x) k)

/-- If the digits reconstruct an injective cyclic Sidon source, the marked
integer image of a single stage is Sidon, including diagonal pairs. -/
theorem markedStage_sidon_of_reconstruction
    (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (H : ℕ → Finset ℕ)
    (k q : ℕ) (w : ℕ → ℕ) (f : ℕ → ZMod q)
    (hB : ∀ t, 0 < B t)
    (hD : ∀ x ∈ H k, ∀ t, D k x t < B t)
    (hinj : ∀ x ∈ H k, ∀ y ∈ H k, f x = f y → x = y)
    (hsid : IsSidon (f '' (H k : Set ℕ)))
    (hrec : ∀ x ∈ H k,
      f x = ((∑ t ∈ Finset.range k, w t * D k x t : ℕ) : ZMod q)) :
    IsSidon (markedStage B D H k : Set ℕ) := by
  intro a ha b hb c hc d hd hsum
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨w', hw, rfl⟩ := Finset.mem_image.mp hd
  have hnat := markedCode_same_stage_weighted_sum B (D k x) (D k y) (D k z)
    (D k w') w k hB (hD x hx) (hD y hy) (hD z hz) (hD w' hw) hsum
  have hf : f x + f z = f y + f w' := by
    rw [hrec x hx, hrec z hz, hrec y hy, hrec w' hw]
    have hh := congrArg (fun v : ℕ => (v : ZMod q)) hnat
    simpa only [Nat.cast_add] using hh
  have hs := hsid (f x) ⟨x, hx, rfl⟩ (f y) ⟨y, hy, rfl⟩
    (f z) ⟨z, hz, rfl⟩ (f w') ⟨w', hw, rfl⟩ hf
  rcases hs with hs | hs
  · have hxy := hinj x hx y hy hs.1
    have hzw := hinj z hz w' hw hs.2
    subst y
    subst w'
    exact Or.inl ⟨rfl, rfl⟩
  · have hxw := hinj x hx w' hw hs.1
    have hzy := hinj z hz y hy hs.2
    subst w'
    subst y
    exact Or.inr ⟨rfl, rfl⟩

/-- Marker counts prove the exact stage category hypothesis for every raw
block, without assuming the labels or encoded words are distinct. -/
theorem markedStage_categories
    (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (H : ℕ → Finset ℕ)
    (hB : ∀ t, 0 < B t)
    (hD : ∀ k x, x ∈ H k → ∀ t, D k x t < B t) :
    ∀ i k j l, ∀ a ∈ markedStage B D H i, ∀ c ∈ markedStage B D H k,
      ∀ b ∈ markedStage B D H j, ∀ d ∈ markedStage B D H l,
      a + c = b + d → (i = j ∧ k = l) ∨ (i = l ∧ k = j) := by
  intro i k j l a ha c hc b hb d hd hsum
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
  exact markedCode_sum_categories B (D i x) (D j z) (D k y) (D l w) i j k l
    hB (hD i x hx) (hD j z hz) (hD k y hy) (hD l w hw) hsum

/-- A high pair is joined if it matches a difference from some raw lower
stage. The graph is undirected, although this is expressed by ordered sums. -/
def stageConflict (raw : ℕ → Finset ℕ) (i x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ j, j < i ∧ ∃ q ∈ raw j, ∃ s ∈ raw j, x + q = y + s

lemma stageConflict_symm (raw : ℕ → Finset ℕ) (i x y : ℕ)
    (h : stageConflict raw i x y) : stageConflict raw i y x := by
  obtain ⟨hne, j, hj, q, hq, s, hs, heq⟩ := h
  exact ⟨Ne.symm hne, j, hj, s, hs, q, hq, by omega⟩

/-- Independent stage selections give one global Sidon set, provided raw
stage sums reveal their lengths and each raw stage is Sidon. The selections
are protected against *raw* lower stages, so simultaneous choice is safe. -/
theorem independent_stages_global_sidon
    (raw chosen : ℕ → Finset ℕ)
    (hsub : ∀ i, chosen i ⊆ raw i)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : ∀ i k j l, ∀ a ∈ raw i, ∀ c ∈ raw k,
      ∀ b ∈ raw j, ∀ d ∈ raw l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j))
    (hind : ∀ i, ∀ x ∈ chosen i, ∀ y ∈ chosen i, ¬ stageConflict raw i x y) :
    IsSidon (⋃ i, (chosen i : Set ℕ)) := by
  have hpair : ∀ i k, i < k → ∀ x ∈ chosen k, ∀ y ∈ chosen k,
      ∀ q ∈ chosen i, ∀ s ∈ chosen i, x+q=y+s → x=y ∧ q=s := by
    intro i k hik x hx y hy q hq s hs heq
    have hxy : x = y := by
      by_contra hne
      apply hind k x hx y hy
      exact ⟨hne, i, hik, q, hsub i hq, s, hsub i hs, heq⟩
    exact ⟨hxy, by omega⟩
  intro a ha b hb c hc d hd hsum
  obtain ⟨i, ha⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hb⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k, hc⟩ := Set.mem_iUnion.mp hc
  obtain ⟨l, hd⟩ := Set.mem_iUnion.mp hd
  rcases hcat i k j l a (hsub i ha) c (hsub k hc) b (hsub j hb) d (hsub l hd) hsum with
    ⟨hij, hkl⟩ | ⟨hil, hkj⟩
  · subst j
    subst l
    by_cases hik : i = k
    · subst k
      exact hsid i a (hsub i ha) b (hsub i hb) c (hsub i hc) d (hsub i hd) hsum
    · rcases Nat.lt_or_gt_of_ne hik with hlt | hgt
      · have hh := hpair i k hlt c hc d hd a ha b hb (by omega)
        exact Or.inl ⟨hh.2, hh.1⟩
      · have hh := hpair k i hgt a ha b hb c hc d hd hsum
        exact Or.inl hh
  · subst l
    subst j
    by_cases hik : i = k
    · subst k
      exact hsid i a (hsub i ha) b (hsub i hb) c (hsub i hc) d (hsub i hd) hsum
    · rcases Nat.lt_or_gt_of_ne hik with hlt | hgt
      · have hh := hpair i k hlt c hc b hb a ha d hd (by omega)
        exact Or.inr ⟨hh.2, hh.1⟩
      · have hh := hpair k i hgt a ha d hd c hc b hb (by omega)
        exact Or.inr hh

/-- The unoriented high-stage edges, stored once with increasing endpoints. -/
noncomputable def conflictPairs (raw : ℕ → Finset ℕ) (i : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((raw i).product (raw i)).filter (fun xy => xy.1 < xy.2 ∧
    stageConflict raw i xy.1 xy.2)

/-- Delete the smaller endpoint of every conflict edge. -/
noncomputable def deletedVertices (raw : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  (conflictPairs raw i).image Prod.fst

noncomputable def conflictFreeStage (raw : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  raw i \ deletedVertices raw i

theorem conflictFreeStage_subset (raw : ℕ → Finset ℕ) (i : ℕ) :
    conflictFreeStage raw i ⊆ raw i := Finset.sdiff_subset

theorem conflictFreeStage_independent (raw : ℕ → Finset ℕ) (i : ℕ) :
    ∀ x ∈ conflictFreeStage raw i, ∀ y ∈ conflictFreeStage raw i,
      ¬ stageConflict raw i x y := by
  classical
  intro x hx y hy hxy
  have hxR := (Finset.mem_sdiff.mp hx).1
  have hyR := (Finset.mem_sdiff.mp hy).1
  have hxD := (Finset.mem_sdiff.mp hx).2
  have hyD := (Finset.mem_sdiff.mp hy).2
  rcases Nat.lt_or_gt_of_ne hxy.1 with hlt | hgt
  · apply hxD
    apply Finset.mem_image.mpr
    refine ⟨(x,y), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxR, hyR⟩, hlt, hxy⟩
  · apply hyD
    apply Finset.mem_image.mpr
    refine ⟨(y,x), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyR, hxR⟩, hgt,
      stageConflict_symm raw i x y hxy⟩

/-- At most one high element is deleted per edge; this is a deterministic
finite estimate and says nothing by itself about the number of edges. -/
theorem conflictFreeStage_card (raw : ℕ → Finset ℕ) (i : ℕ) :
    (raw i).card ≤ (conflictFreeStage raw i).card + (conflictPairs raw i).card := by
  classical
  have he : (deletedVertices raw i).card ≤ (conflictPairs raw i).card :=
    Finset.card_image_le
  have hh := Finset.card_le_card_sdiff_add_card (s := raw i) (t := deletedVertices raw i)
  change (raw i).card ≤ (conflictFreeStage raw i).card + (deletedVertices raw i).card at hh
  omega

/-- Deleting the smaller endpoint of every raw lower-stage conflict produces
one global Sidon set; the conclusion is unconditional once the two raw
stage hypotheses are established. -/
theorem conflictDeletion_global_sidon
    (raw : ℕ → Finset ℕ)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : ∀ i k j l, ∀ a ∈ raw i, ∀ c ∈ raw k,
      ∀ b ∈ raw j, ∀ d ∈ raw l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j)) :
    IsSidon (⋃ i, (conflictFreeStage raw i : Set ℕ)) :=
  independent_stages_global_sidon raw (conflictFreeStage raw)
    (conflictFreeStage_subset raw) hsid hcat (conflictFreeStage_independent raw)

/-- The marker category condition already makes different raw stages
pairwise disjoint: compare the two diagonal sums of a shared element. -/
theorem stage_categories_disjoint (raw : ℕ → Finset ℕ)
    (hcat : ∀ i k j l, ∀ a ∈ raw i, ∀ c ∈ raw k,
      ∀ b ∈ raw j, ∀ d ∈ raw l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j)) :
    ∀ i j, i ≠ j → Disjoint (raw i) (raw j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  have h := hcat i i j j x hxi x hxi x hxj x hxj rfl
  rcases h with h | h <;> exact hij h.1

/-- Adaptive selections need only avoid the lower stages actually kept,
not the whole raw reservoir. -/
theorem adaptive_stages_global_sidon
    (raw chosen : ℕ → Finset ℕ)
    (hsub : ∀ i, chosen i ⊆ raw i)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : ∀ i k j l, ∀ a ∈ raw i, ∀ c ∈ raw k,
      ∀ b ∈ raw j, ∀ d ∈ raw l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j))
    (hind : ∀ i, ∀ x ∈ chosen i, ∀ y ∈ chosen i, ¬ stageConflict chosen i x y) :
    IsSidon (⋃ i, (chosen i : Set ℕ)) := by
  apply independent_stages_global_sidon chosen chosen (fun _ => Finset.Subset.rfl)
  · intro i
    exact Set.IsSidon.subset (hsid i) (fun x hx => hsub i hx)
  · intro i k j l a ha c hc b hb d hd hs
    exact hcat i k j l a (hsub i ha) c (hsub k hc) b (hsub j hb) d (hsub l hd) hs
  · exact hind

/-- With marker-separated raw stages, adaptive conflict-independence is not
only sufficient but necessary for the global Sidon property. -/
theorem adaptive_stages_sidon_iff
    (raw chosen : ℕ → Finset ℕ)
    (hsub : ∀ i, chosen i ⊆ raw i)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : ∀ i k j l, ∀ a ∈ raw i, ∀ c ∈ raw k,
      ∀ b ∈ raw j, ∀ d ∈ raw l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j)) :
    IsSidon (⋃ i, (chosen i : Set ℕ)) ↔
      ∀ i, ∀ x ∈ chosen i, ∀ y ∈ chosen i, ¬ stageConflict chosen i x y := by
  constructor
  · intro hs i x hx y hy ⟨hne, j, hj, q, hq, s, hs', heq⟩
    have hx' : x ∈ ⋃ i, (chosen i : Set ℕ) := Set.mem_iUnion.mpr ⟨i, hx⟩
    have hy' : y ∈ ⋃ i, (chosen i : Set ℕ) := Set.mem_iUnion.mpr ⟨i, hy⟩
    have hq' : q ∈ ⋃ i, (chosen i : Set ℕ) := Set.mem_iUnion.mpr ⟨j, hq⟩
    have hs'' : s ∈ ⋃ i, (chosen i : Set ℕ) := Set.mem_iUnion.mpr ⟨j, hs'⟩
    rcases hs x hx' y hy' q hq' s hs'' heq with h | h
    · exact hne h.1
    · have hdis := stage_categories_disjoint raw hcat i j (by omega)
      have hsame : x ∈ raw j := by simpa [h.1] using hsub j hs'
      exact (Finset.disjoint_left.mp hdis) (hsub i hx) hsame
  · exact adaptive_stages_global_sidon raw chosen hsub hsid hcat

/-- The largest raw element is never deleted: every deleted endpoint is the
smaller member of some conflict edge. -/
theorem conflictFreeStage_nonempty (raw : ℕ → Finset ℕ) (i : ℕ)
    (h : (raw i).Nonempty) : (conflictFreeStage raw i).Nonempty := by
  classical
  let x := (raw i).max' h
  have hx : x ∈ raw i := Finset.max'_mem _ _
  have hnot : x ∉ deletedVertices raw i := by
    intro hm
    obtain ⟨⟨a,b⟩, hab, heq⟩ := Finset.mem_image.mp hm
    have hlt := (Finset.mem_filter.mp hab).2.1
    have hb : b ∈ raw i := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2
    have hmax := Finset.le_max' (raw i) b hb
    change a = x at heq
    omega
  exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, hnot⟩⟩

/-- If every stage past a fixed index is nonempty, the coherent conflict
filter retains infinitely many distinct integers. This assertion contains no
quantitative density claim. -/
theorem conflictDeletion_infinite_of_nonempty_tail
    (raw : ℕ → Finset ℕ) (start : ℕ)
    (hcat : ∀ i k j l, ∀ a ∈ raw i, ∀ c ∈ raw k,
      ∀ b ∈ raw j, ∀ d ∈ raw l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j))
    (htail : ∀ i, (raw (i+start)).Nonempty) :
    (⋃ i, (conflictFreeStage raw i : Set ℕ)).Infinite := by
  classical
  have hdis := stage_categories_disjoint raw hcat
  let S : ℕ → Finset ℕ := fun i => conflictFreeStage raw (i+start)
  have hS : ∀ i, (S i).Nonempty := by
    intro i
    exact conflictFreeStage_nonempty raw (i+start) (htail i)
  let f : ℕ → ℕ := fun i => (S i).max' (hS i)
  have hmem : ∀ i, f i ∈ raw (i+start) := by
    intro i
    apply conflictFreeStage_subset raw (i+start)
    exact Finset.max'_mem (S i) (hS i)
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hne' : i+start ≠ j+start := by omega
    have hi := hmem i
    have hj : f i ∈ raw (j+start) := by rw [heq]; exact hmem j
    exact (Finset.disjoint_left.mp (hdis _ _ hne')) hi hj
  have hsub : Set.range f ⊆ ⋃ i, (conflictFreeStage raw i : Set ℕ) := by
    rintro _ ⟨i, rfl⟩
    apply Set.mem_iUnion.mpr
    exact ⟨i+start, Finset.max'_mem (S i) (hS i)⟩
  exact Set.Infinite.mono hsub (Set.infinite_range_of_injective hinj)

#print axioms guardPack_trailing_zero
#print axioms threshold_counts_recover_pair
#print axioms markedCode_sum_categories
#print axioms markedCode_same_stage_weighted_sum
#print axioms markedStage_sidon_of_reconstruction
#print axioms markedStage_categories
#print axioms independent_stages_global_sidon
#print axioms conflictFreeStage_card
#print axioms conflictDeletion_global_sidon
#print axioms stage_categories_disjoint
#print axioms adaptive_stages_global_sidon
#print axioms adaptive_stages_sidon_iff
#print axioms conflictFreeStage_nonempty
#print axioms conflictDeletion_infinite_of_nonempty_tail

end AgentP
