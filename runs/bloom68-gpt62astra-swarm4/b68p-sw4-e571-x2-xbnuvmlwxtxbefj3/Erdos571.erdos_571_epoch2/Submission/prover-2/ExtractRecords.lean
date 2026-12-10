import Submission.PathWords

/-!
# Extracting records from light path words

Here `k` counts the *middle vertices*: the full path has `k + 3` edges, and
removing its two exterior edges leaves a path of `k + 1` edges.
-/

namespace Erdos571.Routing
open Function Finset

variable {W : Type*}

/-- The two ends of the link edge represented by a record (not the two apices). -/
def recordPair {k : ℕ} (p : Word W (k + 3)) : W × W :=
  (p ⟨1, by omega⟩, p ⟨k + 2, by omega⟩)

/-- The vertex in a given one of the `k` middle positions of a record. -/
def recordMiddle {k : ℕ} (p : Word W (k + 3)) (i : Fin k) : W :=
  p ⟨2 + i.val, by omega⟩

section Coloring
variable {I : Type*} [Fintype I] [Fintype W]

open Classical in
/-- Overwriting the colors at an injective word to agree with the prescribed roles
loses at most `|I|^|I|` colorings per output: store the overwritten colors. -/
private theorem card_le_mul_card_role_colorings (p : I → W) (hp : Injective p) :
    (univ : Finset (W → I)).card ≤ (Fintype.card I ^ Fintype.card I) *
      (univ.filter (fun χ : W → I ↦ ∀ i, χ (p i) = i)).card := by
  let good := univ.filter (fun χ : W → I ↦ ∀ i, χ (p i) = i)
  let enc (χ : W → I) := (χ ∘ p, Function.extend p id χ)
  have h : (univ : Finset (W → I)).card ≤ ((univ : Finset (I → I)) ×ˢ good).card := by
    apply card_le_card_of_injOn enc
    · intro χ _
      exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr
        ⟨mem_univ _, fun i ↦ hp.extend_apply id χ i⟩⟩
    · intro χ _ ψ _ he
      funext w
      by_cases hw : ∃ i, p i = w
      · obtain ⟨i, rfl⟩ := hw
        exact congrFun (congrArg Prod.fst he) i
      · have h' := congrFun (congrArg Prod.snd he) w
        simpa only [enc, Function.extend_apply' id _ w hw] using h'
  simpa only [card_product, card_univ, Fintype.card_fun, good] using h

open Classical in
/-- Averaging over all role colorings saves a fraction at least `1 / |I|^|I|`
of any family of injective words. -/
theorem exists_position_coloring [Nonempty I] (S : Finset (I → W))
    (hS : ∀ p ∈ S, Injective p) :
    ∃ χ : W → I, S.card ≤ (Fintype.card I ^ Fintype.card I) *
      (S.filter (fun p ↦ ∀ i, χ (p i) = i)).card := by
  let R (p : I → W) (χ : W → I) : Prop := ∀ i, χ (p i) = i
  let C := Fintype.card I ^ Fintype.card I
  let U : Finset (W → I) := univ
  obtain ⟨χ, _, hχ⟩ := exists_max_image U (fun ψ ↦ (S.bipartiteBelow R ψ).card) univ_nonempty
  refine ⟨χ, ?_⟩
  change S.card ≤ C * (S.bipartiteBelow R χ).card
  apply (Nat.mul_le_mul_right_iff (show 0 < U.card from card_pos.mpr univ_nonempty)).mp
  calc
    S.card * U.card = ∑ _p ∈ S, U.card := by simp
    _ ≤ ∑ p ∈ S, C * (U.bipartiteAbove R p).card :=
      sum_le_sum fun p hp ↦ card_le_mul_card_role_colorings p (hS p hp)
    _ = C * ∑ ψ ∈ U, (S.bipartiteBelow R ψ).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ C * ∑ _ψ ∈ U, (S.bipartiteBelow R χ).card := Nat.mul_le_mul_left C (sum_le_sum hχ)
    _ = _ := by simp [Nat.mul_left_comm, Nat.mul_comm]

end Coloring

open Classical in
/-- Pinning to the most frequent value loses at most the size of the codomain. -/
private theorem exists_large_fiber {α β : Type*} [Fintype β] [Nonempty β] (S : Finset α)
    (f : α → β) : ∃ b, S.card ≤ Fintype.card β * (S.filter fun a ↦ f a = b).card := by
  obtain ⟨b, _, hb⟩ := exists_max_image univ (fun b ↦ (S.filter fun a ↦ f a = b).card) univ_nonempty
  exact ⟨b, by simpa only [card_univ, Nat.mul_comm] using
    card_le_mul_card_image_of_maps_to (fun a (_ : a ∈ S) ↦ mem_univ (f a)) _ hb⟩

private theorem eq_at_of_seg_eq {r i m : ℕ} {p q : Word W r} {h : i + m ≤ r}
    (hpq : Word.seg p i m h = Word.seg q i m h) (t : Fin (r + 1))
    (ht₁ : i ≤ t.val) (ht₂ : t.val ≤ i + m) : p t = q t := by
  have he := congrFun hpq (⟨t.val - i, by omega⟩ : Fin (m + 1))
  change p ⟨i + (t.val - i), _⟩ = q ⟨i + (t.val - i), _⟩ at he
  have hidx : (⟨i + (t.val - i), by omega⟩ : Fin (r + 1)) = t := Fin.ext (by dsimp; omega)
  rwa [hidx] at he

private theorem ends_seg_eq {r : ℕ} (p : Word W r) (i m : ℕ) (h : i + m ≤ r) :
    Word.ends (Word.seg p i m h) = (p ⟨i, by omega⟩, p ⟨i + m, by omega⟩) := by
  simp [Word.ends, Word.seg]

open Classical in
/-- At fixed ends, pinning an entry at the split point costs at most the product
of the two endpoint-fiber sizes. No graph structure or validity is needed here. -/
theorem card_pinned_split_le {r : ℕ} (j : ℕ) (hj : j ≤ r) (P : Finset (Word W r))
    (L : Finset (Word W j)) (R : Finset (Word W (r - j))) (u w v : W)
    (he : ∀ p ∈ P, Word.ends p = (u, v))
    (hL : ∀ p ∈ P, Word.seg p 0 j (by omega) ∈ L)
    (hR : ∀ p ∈ P, Word.seg p j (r - j) (by omega) ∈ R) :
    (P.filter (fun p ↦ p ⟨j, by omega⟩ = w)).card ≤
      (L.filter (fun s ↦ Word.ends s = (u, w))).card *
      (R.filter (fun s ↦ Word.ends s = (w, v))).card := by
  rw [← card_product]
  let split (p : Word W r) := (Word.seg p 0 j (by omega), Word.seg p j (r - j) (by omega))
  apply card_le_card_of_injOn split
  · intro p hp
    obtain ⟨hp, hw⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := Prod.mk.inj (he p hp)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨hL p hp, ?_⟩, mem_filter.mpr ⟨hR p hp, ?_⟩⟩
    · dsimp only [split]
      rw [ends_seg_eq]
      exact Prod.ext hu (by simpa only [Nat.zero_add] using hw)
    · dsimp only [split]
      rw [ends_seg_eq]
      refine Prod.ext hw ?_
      exact (congrArg p (Fin.ext (show j + (r - j) = r by omega))).trans hv
  · intro p _ q _ hpq
    funext t
    by_cases ht : t.val ≤ j
    · exact eq_at_of_seg_eq (i := 0) (m := j) (h := by omega)
        (congrArg Prod.fst hpq) t (by omega) (by omega)
    · exact eq_at_of_seg_eq (i := j) (m := r - j) (h := by omega)
        (congrArg Prod.snd hpq) t (by omega) (by omega)

open Classical in
/-- With the outer endpoints pinned, the inner segment alone determines the record. -/
private theorem card_recordPair_le {k : ℕ} (P : Finset (Word W (k + 3)))
    (T : Finset (Word W (k + 1))) (e d : W × W)
    (he : ∀ p ∈ P, Word.ends p = e)
    (hT : ∀ p ∈ P, Word.seg p 1 (k + 1) (by omega) ∈ T) :
    (P.filter (fun p ↦ recordPair p = d)).card ≤ (T.filter (fun q ↦ Word.ends q = d)).card := by
  let inner (p : Word W (k + 3)) := Word.seg p 1 (k + 1) (by omega)
  apply card_le_card_of_injOn inner
  · intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hT p hp, ?_⟩
    dsimp only [inner]
    rw [ends_seg_eq, ← hd]
    refine Prod.ext ?_ ?_
    · rfl
    apply congrArg p
    exact Fin.ext (by dsimp; omega)
  · intro p hp q hq hpq
    have hends := (he p (mem_filter.mp hp).1).trans (he q (mem_filter.mp hq).1).symm
    funext t
    by_cases h₀ : t.val = 0
    · have ht : t = 0 := Fin.ext h₀
      rw [ht]; exact congrArg Prod.fst hends
    by_cases hlast : t.val = k + 3
    · have ht : t = Fin.last (k + 3) := Fin.ext hlast
      rw [ht]; exact congrArg Prod.snd hends
    exact eq_at_of_seg_eq (i := 1) (m := k + 1) (h := by omega) hpq t (by omega) (by omega)

open Classical in
/-- At a middle position both sides of the split have positive length at most `k + 1`. -/
private theorem card_recordMiddle_le {k F : ℕ} (P : Finset (Word W (k + 3)))
    (T : (l : ℕ) → Finset (Word W l)) (u v : W) (he : ∀ p ∈ P, Word.ends p = (u, v))
    (hseg : ∀ p ∈ P, ∀ i l : ℕ, ∀ hi : i + l ≤ k + 3,
      0 < l → l ≤ k + 1 → Word.seg p i l hi ∈ T l)
    (hlight : ∀ l, 0 < l → l ≤ k + 1 → ∀ e : W × W,
      ((T l).filter (fun q ↦ Word.ends q = e)).card ≤ F)
    (i : Fin k) (w : W) : (P.filter (fun p ↦ recordMiddle p i = w)).card ≤ F ^ 2 := by
  let j := 2 + i.val
  have hj : j ≤ k + 3 := by dsimp [j]; omega
  have hl₁ : 0 < j := by dsimp [j]; omega
  have hl₂ : j ≤ k + 1 := by dsimp [j]; omega
  have hr₁ : 0 < k + 3 - j := by omega
  have hr₂ : k + 3 - j ≤ k + 1 := by dsimp [j]; omega
  rw [sq]
  refine (card_pinned_split_le j hj P (T j) (T (k + 3 - j)) u w v he
    (fun p hp ↦ hseg p hp 0 j _ hl₁ hl₂) (fun p hp ↦ hseg p hp j _ _ hr₁ hr₂)).trans ?_
  exact Nat.mul_le_mul (hlight j hl₁ hl₂ _) (hlight _ hr₁ hr₂ _)

section Greedy
variable {α β γ I : Type*}

open Classical in
/-- A greedy independent family for a reflexive symmetric conflict relation.
The bound `D` is on the *closed* neighborhoods, including the selected element. -/
theorem exists_conflict_free_subfamily (R : α → α → Prop) [DecidableRel R]
    (hrefl : ∀ a, R a a)
    (hsymm : ∀ ⦃a b⦄, R a b → R b a) (D : ℕ) (P : Finset α)
    (hdeg : ∀ p ∈ P, (P.filter (R p)).card ≤ D) :
    ∃ A ⊆ P, (A : Set α).Pairwise (fun p q ↦ ¬ R p q) ∧ P.card ≤ D * A.card := by
  induction P using Finset.strongInductionOn with | _ P ih
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp⟩ := hP
    let rest := P.filter fun q ↦ ¬ R p q
    have hsub : rest ⊆ P := filter_subset _ _
    have hlt : rest ⊂ P := filter_ssubset.mpr ⟨p, hp, fun h ↦ h (hrefl p)⟩
    obtain ⟨A, hA, hind, hcount⟩ := ih rest hlt (fun q hq ↦
      (card_le_card (filter_subset_filter (R q) hsub)).trans (hdeg q (hsub hq)))
    have hav : ∀ q ∈ A, ¬ R p q := fun q hq ↦ (mem_filter.mp (hA hq)).2
    have hnot : p ∉ A := fun h ↦ hav p h (hrefl p)
    refine ⟨insert p A, insert_subset hp (hA.trans hsub), ?_, ?_⟩
    · rw [coe_insert]
      exact hind.insert (fun q hq _ ↦ ⟨hav q hq, fun h ↦ hav q hq (hsymm h)⟩)
    · rw [card_insert_of_notMem hnot, Nat.mul_add, Nat.mul_one]
      have he : (P.filter (R p)).card + rest.card = P.card := card_filter_add_card_filter_not _
      have hh := hdeg p hp
      omega
  · rw [not_nonempty_iff_eq_empty.mp hP]
    exact ⟨∅, by simp, by simp, by simp⟩

open Classical in
/-- Select a subfamily on which a key `f` and each coordinate `g · i` are
individually injective. Collisions in different coordinates need not be compared. -/
theorem exists_injective_features [Fintype I] (P : Finset α) (f : α → β) (g : α → I → γ)
    (F M : ℕ) (hf : ∀ b, (P.filter (fun q ↦ f q = b)).card ≤ F)
    (hg : ∀ i w, (P.filter (fun q ↦ g q i = w)).card ≤ M) :
    ∃ A ⊆ P, Set.InjOn f A ∧ (∀ i, Set.InjOn (fun q ↦ g q i) A) ∧
      P.card ≤ (F + Fintype.card I * M) * A.card := by
  let R (p q : α) := f q = f p ∨ ∃ i, g q i = g p i
  have hs : ∀ ⦃p q⦄, R p q → R q p := by
    rintro p q (h | ⟨i, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i, h.symm⟩
  have hdeg (p : α) : (P.filter (R p)).card ≤ F + Fintype.card I * M := by
    let B (i : I) := P.filter (fun q ↦ g q i = g p i)
    let H := P.filter (fun q ↦ f q = f p)
    calc
      _ ≤ (H ∪ univ.biUnion B).card := by
        apply card_le_card
        intro q hq
        obtain ⟨hq, hd | ⟨i, hd⟩⟩ := mem_filter.mp hq
        · exact mem_union_left _ (mem_filter.mpr ⟨hq, hd⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hq, hd⟩⟩)
      _ ≤ H.card + (univ.biUnion B).card := card_union_le _ _
      _ ≤ F + ∑ i : I, (B i).card := Nat.add_le_add (hf _) card_biUnion_le
      _ ≤ F + ∑ _i : I, M := Nat.add_le_add_left (sum_le_sum fun i _ ↦ hg i (g p i)) _
      _ = _ := by simp
  obtain ⟨A, hA, hind, hcount⟩ :=
    exists_conflict_free_subfamily R (fun _ ↦ Or.inl rfl) hs (F + Fintype.card I * M) P
      (fun p _ ↦ hdeg p)
  refine ⟨A, hA, ?_, ?_, hcount⟩
  · intro p hp q hq he
    by_contra hne
    exact hind hp hq hne (Or.inl he.symm)
  · intro i p hp q hq he
    by_contra hne
    exact hind hp hq hne (Or.inr ⟨i, he.symm⟩)

end Greedy

/-- The first factor is the cost of position-coloring. In the fixed-endpoint fiber
the closed conflict neighborhoods have size at most `F + k * F^2`. -/
def extractConst (k F : ℕ) : ℕ := (k + 4) ^ (k + 4) * max 1 (F + k * F ^ 2)

theorem extractConst_pos (k F : ℕ) : 0 < extractConst k F := by
  unfold extractConst
  positivity

open Classical in
/-- Extract ordered records with pinned apices, separated roles, distinct link
edges and globally disjoint middle vertices. The size loss apart from the two
apex pins is independent of the host. This includes the case `k = 0`.

A nonempty vertex type is needed to supply the two pins when `S` is empty.
-/
theorem exists_record_family [Fintype W] [Nonempty W] {G : SimpleGraph W} {k F : ℕ}
    (S : Finset (Word W (k + 3))) (T : (l : ℕ) → Finset (Word W l))
    (hvalid : ∀ p ∈ S, Word.Valid G p)
    (hseg : ∀ p ∈ S, ∀ i l : ℕ, ∀ hi : i + l ≤ k + 3,
      0 < l → l ≤ k + 1 → Word.seg p i l hi ∈ T l)
    (hlight : ∀ l, 0 < l → l ≤ k + 1 → ∀ e : W × W,
      ((T l).filter (fun q ↦ Word.ends q = e)).card ≤ F) :
    ∃ (A : Finset (Word W (k + 3))) (u v : W) (χ : W → Fin (k + 4)),
      A ⊆ S ∧ (∀ p ∈ A, Word.ends p = (u, v)) ∧ (∀ p ∈ A, ∀ i, χ (p i) = i) ∧
      Injective (fun p : {p // p ∈ A} ↦ recordPair p.val) ∧
      Injective (fun z : {p // p ∈ A} × Fin k ↦ recordMiddle z.1.val z.2) ∧
      S.card ≤ extractConst k F * (Fintype.card W) ^ 2 * A.card := by
  obtain ⟨χ, hχ⟩ := exists_position_coloring (I := Fin (k + 4)) S
    (fun p hp ↦ (hvalid p hp).1)
  let B := S.filter fun p ↦ ∀ i, χ (p i) = i
  have hSB : S.card ≤ (k + 4) ^ (k + 4) * B.card := by
    simp only [Fintype.card_fin] at hχ
    convert! hχ using 1
    congr!
  obtain ⟨⟨u, v⟩, hpins⟩ := exists_large_fiber B Word.ends
  let P := B.filter fun p ↦ Word.ends p = (u, v)
  have hBP : B.card ≤ (Fintype.card W) ^ 2 * P.card := by
    rw [sq, ← Fintype.card_prod]
    convert! hpins using 1
    congr!
  have hPB : P ⊆ B := filter_subset _ _
  have hPS : P ⊆ S := hPB.trans (filter_subset _ _)
  have he (p) (hp : p ∈ P) : Word.ends p = (u, v) := (mem_filter.mp hp).2
  have hc (p) (hp : p ∈ P) : ∀ i, χ (p i) = i := (mem_filter.mp (hPB hp)).2
  have hpair (d : W × W) : (P.filter (fun q ↦ recordPair q = d)).card ≤ F :=
    (card_recordPair_le P (T (k + 1)) (u, v) d he
      (fun p hp ↦ hseg p (hPS hp) 1 (k + 1) _ (by omega) (by omega))).trans
      (hlight (k + 1) (by omega) (by omega) d)
  have hmid (i : Fin k) (w : W) : (P.filter (fun q ↦ recordMiddle q i = w)).card ≤ F ^ 2 :=
    card_recordMiddle_le P T u v he (fun p hp ↦ hseg p (hPS hp)) hlight i w
  obtain ⟨A, hA, hf, hg, hsize⟩ := exists_injective_features P recordPair recordMiddle F (F ^ 2)
    (fun b ↦ by convert! hpair b using 1; congr!) hmid
  refine ⟨A, u, v, χ, hA.trans hPS, fun p hp ↦ he p (hA hp), fun p hp ↦ hc p (hA hp),
    fun p q h ↦ Subtype.ext (hf p.2 q.2 h), ?_, ?_⟩
  · -- Colors force equal middle entries to occur at the same position.
    rintro ⟨⟨p, hp⟩, i⟩ ⟨⟨q, hq⟩, j⟩ h
    change recordMiddle p i = recordMiddle q j at h
    have hpos : (⟨2 + i.val, by omega⟩ : Fin (k + 4)) = ⟨2 + j.val, by omega⟩ :=
      (hc p (hA hp) _).symm.trans ((congrArg χ h).trans (hc q (hA hq) _))
    have hij : i = j := Fin.ext (by have heq := congrArg Fin.val hpos; dsimp at heq; omega)
    subst j
    have hpq : p = q := hg i hp hq h
    subst q
    rfl
  · have hPA : P.card ≤ max 1 (F + k * F ^ 2) * A.card :=
      (by simpa only [Fintype.card_fin] using hsize : P.card ≤ (F + k * F ^ 2) * A.card).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _))
    calc
      S.card ≤ (k + 4) ^ (k + 4) * B.card := hSB
      _ ≤ (k + 4) ^ (k + 4) * ((Fintype.card W) ^ 2 * P.card) := Nat.mul_le_mul_left _ hBP
      _ ≤ (k + 4) ^ (k + 4) * ((Fintype.card W) ^ 2 * (max 1 (F + k * F ^ 2) * A.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPA)
      _ = _ := by unfold extractConst; ac_rfl

end Erdos571.Routing
