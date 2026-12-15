import Mathlib

/-!
# Extracting simultaneous monochromatic sums and products

We take ultrafilter limits twice: first over the lengths of the available grids,
then over fresh indices in a product. This gives a single coloring of sizes
which can be realized on arbitrarily large finite sets of indices. An additive
idempotent ultrafilter supplies distinct block sizes with monochromatic sums.
-/

namespace Erdos172
namespace ExtractAux

open Finset Filter

variable {K : Type}

private def Good (c : ℤ → K) (n : ℕ) (x : ℕ → ℤ) : Prop :=
  (∀ j < n, 0 < x j) ∧ ∀ j < n, ∀ A ⊆ Finset.range j, ∀ T : Finset (Finset ℕ),
    (∀ B ∈ T, B ⊆ Finset.range j ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b) →
    c (x j * (∏ a ∈ A, x a) + ∑ B ∈ T, ∏ b ∈ B, x b) = c (x j * (∏ a ∈ A, x a))

section FiniteColors

variable [Finite K]

private lemma limitColor (U : Ultrafilter ℕ) (f : ℕ → K) :
    ∃ a, ∀ᶠ i in U, f i = a :=
  Ultrafilter.eventually_exists_iff.mp (.of_forall fun i => ⟨f i, rfl⟩)

/-- The color of `s` with `k` further generic indices. -/
private noncomputable def future (F : Finset ℕ → K) : ℕ → Finset ℕ → K
  | 0, s => F s
  | k + 1, s => (limitColor (hyperfilter ℕ) (fun i => future F k (insert i s))).choose

/-- Realize the colors simultaneously on all subsets of a finite set. Keeping
`r` extra levels of the limits allows one more point to be adjoined. -/
private lemma homogeneous (F : Finset ℕ → K) (m r : ℕ) :
    ∃ t : Finset ℕ, t.card = m ∧ ∀ s ⊆ t, ∀ k ≤ r,
      future F k s = future F (s.card + k) ∅ := by
  induction m generalizing r with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨t, ht, h⟩ := ih (r + 1)
    have fresh : ∀ᶠ i in hyperfilter ℕ, i ∉ t := t.finite_toSet.compl_mem_hyperfilter
    have step : ∀ᶠ i in hyperfilter ℕ, ∀ s ∈ t.powerset, ∀ k ∈ range (r + 1),
        future F k (insert i s) = future F (k + 1) s := by
      simp only [eventually_all_finset]
      exact fun s _ k _ => (limitColor _ (fun i => future F k (insert i s))).choose_spec
    obtain ⟨i, hi, hstep⟩ := (fresh.and step).exists
    refine ⟨insert i t, by rw [card_insert_of_notMem hi, ht], ?_⟩
    intro s hs k hk
    by_cases his : i ∈ s
    · have hsub := subset_insert_iff.mp hs
      have he := hstep (s.erase i) (mem_powerset.mpr hsub) k (mem_range.mpr (Nat.lt_succ_of_le hk))
      rw [insert_erase his] at he
      rw [he, h _ hsub _ (Nat.succ_le_succ hk), show (s.erase i).card + (k + 1) = s.card + k by
        have := card_erase_add_one his
        omega]
    · exact h s ((subset_insert_iff_of_notMem his).mp hs) k (Nat.le_succ_of_le hk)

/-- One size coloring works for every requested length, even though the
integer sequence in the hypothesis can be different for each length. -/
private lemma uniformColor (c : ℤ → K) (h : ∀ n, ∃ x, Good c n x) :
    ∃ d : ℕ → K, ∀ r, ∃ (n : ℕ) (x : ℕ → ℤ) (t : Finset ℕ),
      Good c n x ∧ t.card = r ∧ t ⊆ range n ∧
      ∀ s ⊆ t, c (∏ i ∈ s, x i) = d s.card := by
  choose x hx using h
  let F (s : Finset ℕ) := (limitColor (hyperfilter ℕ) (fun n => c (∏ i ∈ s, x n i))).choose
  refine ⟨fun k => future F k ∅, ?_⟩
  intro r
  obtain ⟨t, ht, hF⟩ := homogeneous F r 0
  have hsub : ∀ᶠ n in hyperfilter ℕ, ∀ i ∈ t, i < n :=
    (eventually_all_finset t).mpr fun i _ =>
      (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop
  have heq : ∀ᶠ n in hyperfilter ℕ, ∀ s ∈ t.powerset, c (∏ i ∈ s, x n i) = F s :=
    (eventually_all_finset t.powerset).mpr fun s _ =>
      (limitColor _ (fun n => c (∏ i ∈ s, x n i))).choose_spec
  obtain ⟨n, hn, hval⟩ := (hsub.and heq).exists
  refine ⟨n, x n, t, hx n, ht, fun i hi => mem_range.mpr (hn i hi), ?_⟩
  intro s hs
  exact (hval s (mem_powerset.mpr hs)).trans (hF s hs 0 le_rfl)

end FiniteColors

section Sizes

attribute [local instance] Ultrafilter.add

/-- An additive idempotent supported on positive integers is unbounded. -/
private lemma largeIdempotent :
    ∃ U : Ultrafilter ℕ, U + U = U ∧ ∀ r : ℕ, ∀ᶠ i in ↑U, r ≤ i := by
  have pos : ∀ (a : Stream' ℕ) (m : ℕ), m ∈ Hindman.FS a → (∀ n, 0 < a.get n) → 0 < m := by
    intro a m hm
    induction hm with
    | head' a => exact fun ha => ha 0
    | tail' a m _ ih => exact fun ha => ih (fun i => ha (i + 1))
    | cons' a m _ _ => exact fun ha => Nat.add_pos_left (ha 0) m
  obtain ⟨U, hU, hFS⟩ := Hindman.exists_idempotent_ultrafilter_le_FS (Stream'.const (1 : ℕ))
  have hpos : ∀ᶠ i in ↑U, 0 < i := hFS.mono fun m hm => pos _ _ hm (by simp)
  refine ⟨U, hU, ?_⟩
  intro r
  induction r with
  | zero => exact .of_forall (fun i => Nat.zero_le i)
  | succ r ih =>
    have h : ∀ᶠ i in ↑(U + U), r + 1 ≤ i := by
      rw [Ultrafilter.eventually_add]
      exact ih.mono fun i hi => hpos.mono fun j hj => Nat.add_le_add hi hj
    rwa [hU] at h

/-- At each step choose the new least size `i`, then require all sums `j`
from the remaining sizes to satisfy both `P j` and `P (i + j)`. -/
private lemma chooseSizes (U : Ultrafilter ℕ) (hU : U + U = U)
    (hlarge : ∀ r : ℕ, ∀ᶠ i in ↑U, r ≤ i)
    (m r : ℕ) (P : ℕ → Prop) (hP : ∀ᶠ i in U, P i) :
    ∃ I : Finset ℕ, I.card = m ∧ (∀ i ∈ I, r ≤ i) ∧
      ∀ S ⊆ I, S.Nonempty → P (∑ i ∈ S, i) := by
  induction m generalizing r P with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    have h : ∀ᶠ i in U, ∀ᶠ j in U, P (i + j) := by
      rw [← Ultrafilter.eventually_add, hU]
      exact hP
    obtain ⟨i, hir, hi, h'⟩ := ((hlarge r).and (hP.and h)).exists
    obtain ⟨I, hc, hI, hS⟩ := ih (i + 1) (fun j => P j ∧ P (i + j)) (hP.and h')
    have hiI : i ∉ I := fun hi => Nat.lt_irrefl _ (hI i hi)
    refine ⟨insert i I, by rw [card_insert_of_notMem hiI, hc], ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hir
      · exact hir.trans (Nat.le_of_lt (hI j hj))
    intro S hsub hne
    by_cases his : i ∈ S
    · rw [← add_sum_erase _ _ his]
      rcases (S.erase i).eq_empty_or_nonempty with h0 | hne'
      · simpa [h0] using hi
      · exact (hS _ (subset_insert_iff.mp hsub) hne').2
    · exact (hS _ ((subset_insert_iff_of_notMem his).mp hsub) hne).1

private lemma sizeColor [Finite K] (d : ℕ → K) (m : ℕ) :
    ∃ (a : K) (I : Finset ℕ), I.card = m ∧ (∀ i ∈ I, 2 ≤ i) ∧
      ∀ S ⊆ I, S.Nonempty → d (∑ i ∈ S, i) = a := by
  obtain ⟨U, hU, hlarge⟩ := largeIdempotent
  obtain ⟨a, ha⟩ := limitColor U d
  exact ⟨a, chooseSizes U hU hlarge m 2 (fun i => d i = a) ha⟩

end Sizes

/-- Index the blocks by their sizes. Put the prefixes `P i` in increasing
order of size, followed by the final indices `j i` in *decreasing* order.
Thus the least size in a sum will have the last final index. -/
private lemma blocks (I t : Finset ℕ) (r : ℕ) (hI : ∀ i ∈ I, 2 ≤ i ∧ i < r)
    (ht : t.card = r * r + r) :
    ∃ (P : ℕ → Finset ℕ) (j : ℕ → ℕ),
      (∀ i ∈ I, insert (j i) (P i) ⊆ t ∧ P i ⊆ range (j i) ∧ (P i).card + 1 = i) ∧
      ∀ i ∈ I, ∀ k ∈ I, i < k → insert (j k) (P k) ⊆ range (j i) ∧
        ∀ a ∈ P i, ∀ b ∈ insert (j k) (P k), a < b := by
  let e (a : ℕ) := if h : a < r * r + r then t.orderEmbOfFin ht ⟨a, h⟩ else 0
  have emem {a : ℕ} (ha : a < r * r + r) : e a ∈ t := by
    simp only [e, dif_pos ha]
    exact t.orderEmbOfFin_mem ht _
  have elt {a b : ℕ} (hab : a < b) (hb : b < r * r + r) : e a < e b := by
    simp only [e, dif_pos hb, dif_pos (hab.trans hb)]
    exact (t.orderEmbOfFin ht).strictMono (Fin.mk_lt_mk.mpr hab)
  let R (i : ℕ) := Ico (i * r) (i * r + (i - 1))
  let J (i : ℕ) := r * r + (r - i)
  let P (i : ℕ) := (R i).image e
  let j (i : ℕ) := e (J i)
  have hJ {i : ℕ} (hi : i ∈ I) : r * r ≤ J i ∧ J i < r * r + r := by
    have := hI i hi
    dsimp [J]
    omega
  have hR {i a : ℕ} (hi : i ∈ I) (ha : a ∈ R i) : i * r ≤ a ∧ a < (i + 1) * r := by
    have := hI i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp ha
    rw [Nat.succ_mul]
    omega
  have bound {i a : ℕ} (hi : i ∈ I) (ha : a ∈ R i) : a < r * r :=
    (hR hi ha).2.trans_le (Nat.mul_le_mul_right r (hI i hi).2)
  have inside {i a : ℕ} (hi : i ∈ I) (ha : a ∈ R i) : a < r * r + r :=
    (bound hi ha).trans_le (Nat.le_add_right _ _)
  have before {i k a : ℕ} (hi : i ∈ I) (hk : k ∈ I) (ha : a ∈ P i) : a < j k := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    exact elt ((bound hi hb).trans_le (hJ hk).1) (hJ hk).2
  refine ⟨P, j, ?_, ?_⟩
  · intro i hi
    refine ⟨insert_subset_iff.mpr ⟨emem (hJ hi).2, ?_⟩,
      fun _ ha => mem_range.mpr (before hi hi ha), ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact emem (inside hi hb)
    · have mono : StrictMonoOn e (R i) := fun _ _ _ hb hab => elt hab (inside hi hb)
      have := hI i hi
      dsimp [P]
      rw [card_image_of_injOn mono.injOn, Nat.card_Ico]
      omega
  · intro i hi k hk hik
    constructor
    · have hlt : J k < J i := by
        have := hI k hk
        dsimp [J]
        omega
      exact insert_subset_iff.mpr ⟨mem_range.mpr (elt hlt (hJ hi).2),
        fun _ ha => mem_range.mpr (before hk hi ha)⟩
    · intro a ha b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact before hi hk ha
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      apply elt _ (inside hk hb')
      exact (hR hi ha').2.trans_le ((Nat.mul_le_mul_right r hik).trans (hR hk hb').1)

/-- Form the products over the blocks. For a product we take the disjoint
union; for a sum we apply `Good` at the last index of the smallest block. -/
private lemma monochromatic [Finite K] (c : ℤ → K) (h : ∀ n, ∃ x, Good c n x) (m : ℕ) :
    ∃ (a : K) (I : Finset ℕ) (z : ℕ → ℤ), I.card = m ∧ (∀ i ∈ I, 0 < z i) ∧
      ∀ S ⊆ I, S.Nonempty → c (∑ i ∈ S, z i) = a ∧ c (∏ i ∈ S, z i) = a := by
  obtain ⟨d, hd⟩ := uniformColor c h
  obtain ⟨a, I, hc, hmin, hsize⟩ := sizeColor d m
  let r := I.sup id + 1
  have hI (i : ℕ) (hi : i ∈ I) : 2 ≤ i ∧ i < r :=
    ⟨hmin i hi, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  obtain ⟨n, x, t, hx, ht, htn, hcolor⟩ := hd (r * r + r)
  obtain ⟨P, j, hP, hord⟩ := blocks I t r hI ht
  let B (i : ℕ) := insert (j i) (P i)
  let z (i : ℕ) := ∏ b ∈ B i, x b
  have hnot (i : ℕ) (hi : i ∈ I) : j i ∉ P i :=
    fun hj => notMem_range_self ((hP i hi).2.1 hj)
  have hcard (i : ℕ) (hi : i ∈ I) : (B i).card = i :=
    (card_insert_of_notMem (hnot i hi)).trans (hP i hi).2.2
  have hinj : Set.InjOn B I := by
    intro i hi k hk he
    exact (hcard i hi).symm.trans ((congrArg Finset.card he).trans (hcard k hk))
  have disj {i k : ℕ} (hi : i ∈ I) (hk : k ∈ I) (hik : i < k) : Disjoint (B i) (B k) := by
    obtain ⟨hsub, hlt⟩ := hord i hi k hk hik
    refine disjoint_left.mpr fun b hb hb' => ?_
    rcases mem_insert.mp hb with rfl | hb
    · exact notMem_range_self (hsub hb')
    · exact lt_irrefl _ (hlt b hb b hb')
  have products (S : Finset ℕ) (hS : S ⊆ I) (hne : S.Nonempty) : c (∏ i ∈ S, z i) = a := by
    have hdS : Set.PairwiseDisjoint (S : Set ℕ) B := by
      intro i hi k hk hik
      rcases lt_or_gt_of_ne hik with hlt | hlt
      · exact disj (hS hi) (hS hk) hlt
      · exact (disj (hS hk) (hS hi) hlt).symm
    have hsub : S.biUnion B ⊆ t := by
      intro b hb
      obtain ⟨i, hi, hbi⟩ := mem_biUnion.mp hb
      exact (hP i (hS hi)).1 hbi
    have hsum : (S.biUnion B).card = ∑ i ∈ S, i := by
      rw [card_biUnion hdS]
      exact sum_congr rfl fun i hi => hcard i (hS hi)
    rw [← prod_biUnion (f := x) hdS, hcolor _ hsub, hsum]
    exact hsize S hS hne
  refine ⟨a, I, z, hc, ?_, ?_⟩
  · intro i hi
    exact prod_pos fun b hb => hx.1 b (mem_range.mp (htn ((hP i hi).1 hb)))
  intro S hS hne
  refine ⟨?_, products S hS hne⟩
  let i := S.min' hne
  have hiS : i ∈ S := S.min'_mem hne
  have hi := hS hiS
  have hj : j i < n := mem_range.mp (htn ((hP i hi).1 (mem_insert_self _ _)))
  have hz : z i = x (j i) * ∏ b ∈ P i, x b := prod_insert (hnot i hi)
  have inj : Set.InjOn B (S.erase i) := hinj.mono fun _ hk => hS (mem_erase.mp hk).2
  calc
    c (∑ k ∈ S, z k) = c (z i) := by
      rw [← add_sum_erase S z hiS, hz, ← sum_image (f := fun C => ∏ b ∈ C, x b) inj]
      apply hx.2 (j i) hj (P i) (hP i hi).2.1
      intro C hC
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hC
      have hkI := hS (mem_erase.mp hk).2
      have hik : i < k := S.min'_lt_of_mem_erase_min' hne hk
      obtain ⟨hsub, hlt⟩ := hord i hi k hkI hik
      refine ⟨hsub, ?_, hlt⟩
      rw [hcard k hkI]
      have := (hP i hi).2.2
      omega
    _ = a := by simpa using products {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)

/-- Since all the values are positive, taking natural representatives
intertwines both sums and products with the original integer operations. -/
private lemma naturalColors [Finite K] (g : ℕ → K)
    (h : ∀ n, ∃ x, Good (fun z => g z.natAbs) n x) (m : ℕ) :
    ∃ (a : K) (I : Finset ℕ) (z : ℕ → ℕ), I.card = m ∧ (∀ i ∈ I, 0 < z i) ∧
      ∀ S ⊆ I, S.Nonempty → g (∑ i ∈ S, z i) = a ∧ g (∏ i ∈ S, z i) = a := by
  obtain ⟨a, I, y, hc, hpos, hmono⟩ := monochromatic (fun z => g z.natAbs) h m
  let z (i : ℕ) := (y i).toNat
  have hy (i : ℕ) (hi : i ∈ I) : y i = (z i : ℤ) :=
    (Int.toNat_of_nonneg (hpos i hi).le).symm
  refine ⟨a, I, z, hc, ?_, ?_⟩
  · intro i hi
    have := hpos i hi
    rw [hy i hi] at this
    exact_mod_cast this
  intro S hS hne
  have hs : (∑ i ∈ S, y i) = ((∑ i ∈ S, z i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i hi => hy i (hS hi)
  have hp : (∏ i ∈ S, y i) = ((∏ i ∈ S, z i : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i hi => hy i (hS hi)
  simpa only [hs, hp, Int.natAbs_natCast] using hmono S hS hne

private def tag (x : ℕ) : Fin 2 := ⟨x.log2 % 2, Nat.mod_lt _ (by decide)⟩

private lemma tag_double {x : ℕ} (hx : 0 < x) : tag (x + x) ≠ tag x := by
  intro he
  have h := congrArg Fin.val he
  change (x + x).log2 % 2 = x.log2 % 2 at h
  rw [← two_mul, Nat.log2_two_mul hx.ne'] at h
  omega

end ExtractAux

open ExtractAux Finset in
/-- Extract simultaneous monochromatic sums and products from arbitrarily
long positive integer sequences with the triangular stability property. -/
theorem extract
    (h : ∀ (K : Type) [Fintype K] (c : ℤ → K) (n : ℕ), ∃ x : ℕ → ℤ,
      (∀ j < n, 0 < x j) ∧ ∀ j < n, ∀ A ⊆ Finset.range j, ∀ T : Finset (Finset ℕ),
        (∀ B ∈ T, B ⊆ Finset.range j ∧ A.card + 2 ≤ B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a < b) →
        c (x j * (∏ a ∈ A, x a) + ∑ B ∈ T, ∏ b ∈ B, x b) = c (x j * (∏ a ∈ A, x a))) :
    ∀ (n : ℕ) (color : ℕ → Fin n) (m), ∃ (A : Finset ℕ), A.card ≥ m ∧ ∃ c, ∀ (S : Finset A),
    S.Nonempty → color (∑ x ∈ S, x) = c ∧ color (∏ x ∈ S, x) = c := by
  intro n color m
  let g (x : ℕ) := (color x, tag x)
  obtain ⟨a, I, z, hc, hpos, hmono⟩ := naturalColors g (h _ (fun z => g z.natAbs)) m
  -- Two equal values would give a singleton and its double the same tag.
  have hinj : Set.InjOn z I := by
    intro i hi k hk he
    by_contra hne
    have hs := (hmono {k} (singleton_subset_iff.mpr hk) (singleton_nonempty _)).1
    have ht := (hmono {i, k} (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hk⟩)
      (by simp)).1
    rw [sum_singleton] at hs
    rw [sum_pair hne, he] at ht
    exact tag_double (hpos k hk) (congrArg Prod.snd (ht.trans hs.symm))
  refine ⟨I.image z, ?_, a.1, ?_⟩
  · rw [card_image_of_injOn hinj, hc]
  intro S hS
  have hsub : S.image Subtype.val ⊆ I.image z := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    exact x.property
  obtain ⟨J, hJ, hJE⟩ := subset_image_iff.mp hsub
  have hne : J.Nonempty := (image_nonempty (f := z)).mp (by rw [hJE]; exact hS.image _)
  have hinjJ : Set.InjOn z J := hinj.mono (fun _ hi => hJ hi)
  obtain ⟨hs, hp⟩ := hmono J hJ hne
  rw [← sum_image (f := fun i => i) hinjJ, hJE, sum_image Subtype.val_injective.injOn] at hs
  rw [← prod_image (f := fun i => i) hinjJ, hJE, prod_image Subtype.val_injective.injOn] at hp
  exact ⟨congrArg Prod.fst hs, congrArg Prod.fst hp⟩

end Erdos172
