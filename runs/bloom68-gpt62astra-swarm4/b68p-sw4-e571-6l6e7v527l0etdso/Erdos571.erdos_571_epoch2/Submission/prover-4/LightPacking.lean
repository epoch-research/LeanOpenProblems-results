import Submission.LightDefs

/-! Pack a light batch with fixed anchors by bounding the closed conflict neighborhood of
one route and taking a maximal family of pairwise nonconflicting routes. -/

namespace Erdos571.Anchor

open Finset

universe u
variable {V : Type u} {m k L : ℕ}

/-- Evaluate a cut at the original index corresponding to a local index. -/
private lemma cut_at (p : Seq V m) {s l : ℕ} (hs : s + l ≤ m)
    (a : Fin (l+1)) (b : Fin (m+1)) (hab : s + a.val = b.val) :
    cutSeq p s l hs a = p b := congrArg p (Fin.ext hab)

private lemma cut_mem_windows {P : Finset (Seq V m)} {p : Seq V m} (hp : p ∈ P)
    {s l : ℕ} {hs : s + l ≤ m} {x y : V} (hx : cutSeq p s l hs 0 = x)
    (hy : cutSeq p s l hs (Fin.last l) = y) : cutSeq p s l hs ∈ windows P s l hs x y := by
  classical
  exact mem_filter.mpr ⟨mem_image_of_mem _ hp, hx, hy⟩

private lemma eq_at_of_cut_eq {p q : Seq V m} {s l : ℕ} {hs : s + l ≤ m}
    (he : cutSeq p s l hs = cutSeq q s l hs) (b : Fin (m+1))
    (hb₁ : s ≤ b.val) (hb₂ : b.val ≤ s + l) : p b = q b := by
  let a : Fin (l+1) := ⟨b.val - s, by omega⟩
  have hab : s + a.val = b.val := by dsimp [a]; omega
  exact (cut_at p hs a b hab).symm.trans ((congrFun he a).trans (cut_at q hs a b hab))

/-- With the two anchors and one interior value fixed, a route is specified by two
light windows, split at the interior value. -/
private lemma card_inner_fiber [DecidableEq V] {P : Finset (Seq V (k+2))} {z w : V}
    (hl : LightWindows P k L) (he : ∀ p ∈ P, p 0 = z ∧ p (Fin.last (k+2)) = w)
    (i : Fin (k+2+1)) (hi : 2 ≤ i.val) (hik : i.val ≤ k) (v : V) :
    (P.filter (fun p => p i = v)).card ≤ L * L := by
  let r := k + 2 - i.val
  have hr : i.val + r = k + 2 := by dsimp [r]; omega
  have h₁ : 0 + i.val ≤ k + 2 := by omega
  calc
    _ ≤ (windows P 0 i.val h₁ z v ×ˢ windows P i.val r hr.le v w).card := by
      apply card_le_card_of_injOn (fun p => (cutSeq p 0 i.val h₁, cutSeq p i.val r hr.le))
      · intro p hp
        obtain ⟨hp, hv⟩ := mem_filter.mp hp
        obtain ⟨hz, hw⟩ := he p hp
        refine mem_product.mpr ⟨cut_mem_windows hp ?_ ?_, cut_mem_windows hp ?_ ?_⟩
        · exact (cut_at p h₁ 0 0 (by simp)).trans hz
        · exact (cut_at p h₁ (Fin.last _) i (by simp)).trans hv
        · exact (cut_at p hr.le 0 i (by simp)).trans hv
        · exact (cut_at p hr.le (Fin.last _) (Fin.last _) hr).trans hw
      · intro p _ q _ h
        funext j
        by_cases hj : j.val ≤ i.val
        · exact eq_at_of_cut_eq (hs := h₁) (congrArg Prod.fst h) j (Nat.zero_le _) (by omega)
        · exact eq_at_of_cut_eq (hs := hr.le) (congrArg Prod.snd h) j (by omega) (by have := j.isLt; omega)
    _ ≤ L * L := by
      rw [card_product]
      exact Nat.mul_le_mul (hl 0 i.val h₁ (by omega) hik z v)
        (hl i.val r hr.le (by omega) (by omega) v w)

private abbrev routePair (p : Seq V (k+2)) := (p (leftIx k), p (rightIx k))

/-- On the pair fiber, the central window determines all entries except the two fixed anchors. -/
private lemma card_pair_fiber [DecidableEq V] {P : Finset (Seq V (k+2))} {z w : V} (hk : 1 ≤ k)
    (hl : LightWindows P k L) (he : ∀ p ∈ P, p 0 = z ∧ p (Fin.last (k+2)) = w) (a : V × V) :
    (P.filter (fun p => routePair p = a)).card ≤ L := by
  have hs : 1 + k ≤ k + 2 := by omega
  calc
    _ ≤ (windows P 1 k hs a.1 a.2).card := by
      apply card_le_card_of_injOn (fun p => cutSeq p 1 k hs)
      · intro p hp
        obtain ⟨hp, ha⟩ := mem_filter.mp hp
        apply cut_mem_windows hp
        · exact (cut_at p hs 0 (leftIx k) rfl).trans (congrArg Prod.fst ha)
        · exact (cut_at p hs (Fin.last k) (rightIx k) (Nat.add_comm 1 k)).trans (congrArg Prod.snd ha)
      · intro p hp q hq h
        obtain ⟨hpz, hpw⟩ := he p (mem_filter.mp hp).1
        obtain ⟨hqz, hqw⟩ := he q (mem_filter.mp hq).1
        funext j
        by_cases h₀ : j = 0
        · subst j; exact hpz.trans hqz.symm
        by_cases hlast : j = Fin.last (k+2)
        · subst j; exact hpw.trans hqw.symm
        have h₁ : j.val ≠ 0 := fun e => h₀ (Fin.ext e)
        have h₂ : j.val ≠ k+2 := fun e => hlast (Fin.ext e)
        exact eq_at_of_cut_eq h j (by omega) (by have := j.isLt; omega)
    _ ≤ L := hl 1 k hs hk le_rfl _ _

private def innerIndices (k : ℕ) : Finset (Fin (k+2+1)) :=
  Icc ⟨2, by omega⟩ ⟨k, by omega⟩

private lemma mem_innerIndices {i : Fin (k+2+1)} :
    i ∈ innerIndices k ↔ 2 ≤ i.val ∧ i.val ≤ k := mem_Icc

private lemma card_innerIndices (k : ℕ) : (innerIndices k).card = k - 1 := by
  rw [innerIndices, Fin.card_Icc]
  change k + 1 - 2 = k - 1
  omega

/-- A route conflicts with itself. Distinct routes conflict precisely when one of the
injectivity conditions required by `PackedRoutes` would fail. -/
private def Conflict (p q : Seq V (k+2)) : Prop :=
  routePair p = routePair q ∨ ∃ i ∈ innerIndices k, p i = q i

private lemma conflict_symm {p q : Seq V (k+2)} (h : Conflict p q) : Conflict q p := by
  rcases h with h | ⟨i, hi, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨i, hi, h.symm⟩

open scoped Classical in
private lemma card_conflicts {P : Finset (Seq V (k+2))} {z w : V} (hk : 1 ≤ k)
    (hl : LightWindows P k L) (he : ∀ p ∈ P, p 0 = z ∧ p (Fin.last (k+2)) = w)
    (p : Seq V (k+2)) : (P.filter (Conflict p)).card ≤ L + (k-1) * (L*L) := by
  let B := P.filter (fun q => routePair q = routePair p)
  let F (i : Fin (k+2+1)) := P.filter (fun q => q i = p i)
  have hcover : P.filter (Conflict p) ⊆ B ∪ (innerIndices k).biUnion F := by
    intro q hq
    obtain ⟨hq, h⟩ := mem_filter.mp hq
    rcases h with h | ⟨i, hi, h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h.symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hq, h.symm⟩⟩)
  calc
    _ ≤ (B ∪ (innerIndices k).biUnion F).card := card_le_card hcover
    _ ≤ B.card + ((innerIndices k).biUnion F).card := card_union_le _ _
    _ ≤ L + (innerIndices k).card * (L*L) := by
      apply Nat.add_le_add (card_pair_fiber hk hl he _)
      exact card_biUnion_le_card_mul _ F _ fun i hi =>
        card_inner_fiber hl he i (mem_innerIndices.mp hi).1 (mem_innerIndices.mp hi).2 (p i)
    _ = _ := by rw [card_innerIndices]

/-- A maximum nonconflicting subset covers `P` by its closed conflict neighborhoods. -/
private lemma pack_of_neighborhood_bound {α : Type*} (P : Finset α) (R : α → α → Prop)
    [DecidableRel R] (hrefl : ∀ p, R p p) (hsymm : ∀ {p q}, R p q → R q p)
    (B : ℕ) (hB : ∀ p ∈ P, (P.filter (R p)).card ≤ B) :
    ∃ U ⊆ P, (U : Set α).Pairwise (fun p q => ¬R p q) ∧ P.card ≤ B * U.card := by
  classical
  let candidates : Finset (Finset α) :=
    P.powerset.filter (fun U : Finset α => (U : Set α).Pairwise (fun p q => ¬R p q))
  have hempty : ∅ ∈ candidates := by simp [candidates]
  obtain ⟨U, hU, hmax⟩ := exists_max_image candidates Finset.card ⟨∅, hempty⟩
  obtain ⟨hsub, hind⟩ := mem_filter.mp hU
  have hUP : U ⊆ P := mem_powerset.mp hsub
  have cover : P ⊆ U.biUnion (fun q => P.filter (R q)) := by
    intro p hp
    by_contra hn
    have hfree (q : α) (hq : q ∈ U) : ¬R q p := fun h =>
      hn (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hp, h⟩⟩)
    have hpU : p ∉ U := fun h => hfree p h (hrefl p)
    have hinsert : insert p U ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hUP), ?_⟩
      rw [coe_insert]
      exact hind.insert fun q hq _ => ⟨fun h => hfree q hq (hsymm h), hfree q hq⟩
    have hle := hmax _ hinsert
    rw [card_insert_of_notMem hpU] at hle
    omega
  refine ⟨U, hUP, hind, (card_le_card cover).trans ?_⟩
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul U _ B fun q hq => hB q (hUP hq)

/-- A light, role-separated batch between fixed anchors has a packed subfamily of size
at least the original size divided by a constant depending only on the window bounds. -/
theorem pack_light_routes (k L : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (z w : V)
      (P : Finset (Seq V (k+2))), LightBatch G k L P → RoleSeparated P →
      (∀ p ∈ P, p 0 = z ∧ p (Fin.last (k+2)) = w) →
      ∃ U : Finset (Seq V (k+2)), U ⊆ P ∧ PackedRoutes G k z w U ∧ P.card ≤ C * U.card := by
  classical
  let B := L + (k-1) * (L*L)
  refine ⟨max 1 B, lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..), ?_⟩
  intro V _ G z w P batch roles ends
  obtain ⟨U, hUP, hind, hcard⟩ := pack_of_neighborhood_bound P Conflict
    (fun _ => Or.inl rfl) (fun h => conflict_symm h) B
    (fun p _ => card_conflicts hk batch.light ends p)
  refine ⟨U, hUP, ?_, hcard.trans (Nat.mul_le_mul_right U.card (le_max_right 1 B))⟩
  refine {
    walking := fun p hp => batch.walking p (hUP hp)
    ends := fun p hp => ends p (hUP hp)
    roles := fun p hp q hq => roles p (hUP hp) q (hUP hq)
    inner := ?_
    pair := ?_ }
  · intro i hi hik p hp q hq h
    by_contra hne
    exact hind hp hq hne (Or.inr ⟨i, mem_innerIndices.mpr ⟨hi, hik⟩, h⟩)
  · intro p hp q hq h
    by_contra hne
    exact hind hp hq hne (Or.inl h)

end Erdos571.Anchor
