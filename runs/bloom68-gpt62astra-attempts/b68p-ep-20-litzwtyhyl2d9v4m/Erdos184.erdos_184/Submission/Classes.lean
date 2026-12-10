import Submission.Base

/-! # Disjoint common-neighbor classes with a fixed reservoir -/

namespace EG184

open Finset
-- The tuple-count estimates compare symbolic powers up to b^12975.
set_option exponentiation.threshold 13000

variable {V : Type*} [DecidableEq V]

private theorem nbr_mono_set (E : Edges V) {A B : Finset V} (h : A ⊆ B) (v : V) :
    nbr E A v ⊆ nbr E B v :=
  filter_subset_filter _ h

/-- The number of ordered edges from one side of a cut to the other. -/
private def cutSize (E : Edges V) (S T : Finset V) : ℕ :=
  ∑ v ∈ S, (nbr E T v).card

private theorem cutSize_comm (E : Edges V) (S T : Finset V) :
    cutSize E S T = cutSize E T S := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := T) (fun v w => s(v,w) ∈ E)
  refine h.trans (sum_congr rfl fun v _ => congrArg Finset.card ?_)
  apply filter_congr
  intro w _
  change s(w,v) ∈ E ↔ s(v,w) ∈ E
  rw [@Sym2.eq_swap _ w v]

private theorem cutSize_insert (E : Edges V) {S : Finset V} (T : Finset V) {v : V}
    (hv : v ∉ S) : cutSize E (insert v S) T = (nbr E T v).card + cutSize E S T :=
  sum_insert hv

/-- Take the larger side of a maximum cut on `X`. -/
private theorem large_max_cut (E : Edges V) (X : Finset V) :
    ∃ Y ⊆ X, X.card ≤ 2 * Y.card ∧
      ∀ A ⊆ X, cutSize E A (X \ A) ≤ cutSize E Y (X \ Y) := by
  obtain ⟨S, hSX, hm⟩ := X.powerset.exists_max_image (fun A => cutSize E A (X \ A))
    X.powerset_nonempty
  have hS := mem_powerset.mp hSX
  have hsum := card_sdiff_add_card_eq_card hS
  by_cases h : (X \ S).card ≤ S.card
  · exact ⟨S, hS, by omega, fun A hA => hm A (mem_powerset.mpr hA)⟩
  · refine ⟨X \ S, sdiff_subset, by omega, ?_⟩
    rw [Finset.sdiff_sdiff_eq_self hS, cutSize_comm E (X \ S) S]
    exact fun A hA => hm A (mem_powerset.mpr hA)

/-- Moving one vertex cannot improve the cut, so at least half its neighbors
in `K` are available outside the chosen side. -/
private theorem cut_degree (E : Edges V) (K X Y : Finset V) (h : On E K)
    (hx : X ⊆ K) (hy : Y ⊆ X)
    (hm : ∀ A ⊆ X, cutSize E A (X \ A) ≤ cutSize E Y (X \ Y))
    {v : V} (hv : v ∈ Y) : (nbr E K v).card ≤ 2 * (nbr E (K \ Y) v).card := by
  have hm' := hm (Y.erase v) ((erase_subset v Y).trans hy)
  rw [sdiff_erase (hy hv), cutSize_comm E (Y.erase v) _,
    cutSize_insert E _ (notMem_sdiff_of_mem_right hv), cutSize_comm E (X \ Y) _] at hm'
  have he := Y.sum_erase_add (fun u => (nbr E (X \ Y) u).card) hv
  change cutSize E (Y.erase v) (X \ Y) + _ = cutSize E Y (X \ Y) at he
  have hloop : s(v,v) ∉ E := fun hvv => (h v v hvv).2.2 rfl
  have hn : nbr E (Y.erase v) v = nbr E Y v := by
    ext w
    by_cases hw : w = v
    · subst w; simp [nbr, hloop]
    · simp [nbr, hw]
  rw [hn] at hm'
  have hout := card_le_card (nbr_mono_set E (sdiff_subset_sdiff_left Y hx) v)
  have hdiff : nbr E K v \ nbr E Y v = nbr E (K \ Y) v := by
    ext w
    simp only [nbr, mem_sdiff, mem_filter]
    tauto
  have hsplit := card_sdiff_add_card_eq_card (nbr_mono_set E (hy.trans hx) v)
  rw [hdiff] at hsplit
  omega

private theorem reservoir (E : Edges V) (K X : Finset V) (b : ℕ) (hb : 10000 ≤ b)
    (h : On E K) (hx : X ⊆ K) (hX : K.card ≤ 6 * X.card)
    (hd : ∀ v ∈ X, b^999 ≤ (nbr E K v).card) :
    ∃ Y ⊆ X, K.card ≤ 12 * Y.card ∧ ∀ v ∈ Y, b^998 ≤ (nbr E (K \ Y) v).card := by
  obtain ⟨Y, hy, hsize, hm⟩ := large_max_cut E X
  refine ⟨Y, hy, by omega, fun v hv => ?_⟩
  have hd' := hd v (hy hv)
  have hc := cut_degree E K X Y h hx hy hm hv
  have hh : b^998 * 2 ≤ b^999 := by
    calc
      _ ≤ b^998 * b := Nat.mul_le_mul_left _ ((by decide : 2 ≤ 10000).trans hb)
      _ = _ := (pow_succ b 998).symm
  omega

/-- Sampling with replacement: every ordered tuple is counted once. -/
private def samples (t : ℕ) (A : Finset V) : Finset (Fin t → V) :=
  Fintype.piFinset fun _ => A

omit [DecidableEq V] in
private theorem card_samples (t : ℕ) (A : Finset V) : (samples t A).card = A.card^t :=
  Fintype.card_piFinset_const A t

omit [DecidableEq V] in
private theorem samples_mono (t : ℕ) {A B : Finset V} (h : A ⊆ B) :
    samples t A ⊆ samples t B :=
  Fintype.piFinset_subset _ _ fun _ => h

private theorem mem_samples_inter {t : ℕ} {A B : Finset V} {f : Fin t → V}
    (ha : f ∈ samples t A) (hb : f ∈ samples t B) : f ∈ samples t (A ∩ B) :=
  Fintype.mem_piFinset.mpr fun i => mem_inter.mpr
    ⟨Fintype.mem_piFinset.mp ha i, Fintype.mem_piFinset.mp hb i⟩

private theorem sum_le_count {α : Type*} {s : Finset α} {f : α → ℕ} {m : ℕ}
    (h : ∀ x ∈ s, f x ≤ m) : ∑ x ∈ s, f x ≤ s.card * m := by
  simpa using s.sum_le_card_nsmul f m h

private theorem count_le_sum {α : Type*} {s : Finset α} {f : α → ℕ} {m : ℕ}
    (h : ∀ x ∈ s, m ≤ f x) : s.card * m ≤ ∑ x ∈ s, f x := by
  simpa using s.card_nsmul_le_sum f m h

/-- Count incidences between candidates and tuples in their neighborhoods.
Discard *all* tuples witnessing a bad pair; each discarded tuple costs at
most `W.card` incidences. -/
private theorem class_from_samples (W R : Finset V) (D : V → Finset V) (t d c m : ℕ)
    (hD : ∀ x ∈ W, D x ⊆ R) (hd : ∀ x ∈ W, d ≤ (D x).card)
    (hn : R.card^t * m + W.card * W.card * c^t * W.card < W.card * d^t) :
    ∃ A ⊆ W, m ≤ A.card ∧ ∀ u ∈ A, ∀ v ∈ A, c ≤ (D u ∩ D v).card := by
  classical
  let T := samples t R
  let C := fun f : Fin t → V => W.filter fun x => f ∈ samples t (D x)
  have hsum : ∑ f ∈ T, (C f).card = ∑ x ∈ W, (D x).card^t := by
    have hh := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := W) (t := T) (fun x f => f ∈ samples t (D x))
    refine hh.symm.trans (sum_congr rfl fun x hx => ?_)
    change (T.filter fun f => f ∈ samples t (D x)).card = _
    rw [filter_mem_eq_inter, inter_eq_right.mpr (samples_mono t (hD x hx)), card_samples]
  let P := (W ×ˢ W).filter fun p => (D p.1 ∩ D p.2).card < c
  let B := P.biUnion fun p => samples t (D p.1 ∩ D p.2)
  have hPT (p) (hp : p ∈ P) : p.1 ∈ W ∧ p.2 ∈ W :=
    mem_product.mp (mem_filter.mp hp).1
  have hBT : B ⊆ T := by
    apply biUnion_subset_iff_forall_subset.mpr
    intro p hp
    exact samples_mono t (inter_subset_left.trans (hD p.1 (hPT p hp).1))
  have hB : B.card ≤ W.card * W.card * c^t := by
    calc
      _ ≤ ∑ p ∈ P, (samples t (D p.1 ∩ D p.2)).card := card_biUnion_le
      _ ≤ P.card * c^t := by
        apply sum_le_count
        intro p hp
        rw [card_samples]
        exact Nat.pow_le_pow_left (le_of_lt (mem_filter.mp hp).2) t
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_product W W))
  have hgood (f : Fin t → V) (hf : f ∉ B) (u) (hu : u ∈ C f) (v) (hv : v ∈ C f) :
      c ≤ (D u ∩ D v).card := by
    by_contra! hc
    obtain ⟨huW, huD⟩ := mem_filter.mp hu
    obtain ⟨hvW, hvD⟩ := mem_filter.mp hv
    exact hf (mem_biUnion.mpr ⟨(u,v), mem_filter.mpr ⟨mem_product.mpr ⟨huW, hvW⟩, hc⟩,
      mem_samples_inter huD hvD⟩)
  by_contra hnone
  have hsmall (f) (hf : f ∈ T \ B) : (C f).card ≤ m := by
    by_contra! hh
    exact hnone ⟨C f, filter_subset _ _, hh.le, hgood f (mem_sdiff.mp hf).2⟩
  have hT : (T \ B).card ≤ R.card^t := (card_le_card sdiff_subset).trans_eq (card_samples t R)
  apply hn.not_ge
  calc
    W.card * d^t ≤ ∑ x ∈ W, (D x).card^t := count_le_sum fun x hx => Nat.pow_le_pow_left (hd x hx) t
    _ = ∑ f ∈ T, (C f).card := hsum.symm
    _ = (∑ f ∈ T \ B, (C f).card) + ∑ f ∈ B, (C f).card := (sum_sdiff hBT).symm
    _ ≤ _ := Nat.add_le_add
      ((sum_le_count hsmall).trans (Nat.mul_le_mul_right _ hT))
      ((sum_le_count (fun f (_ : f ∈ B) => card_filter_le W (fun x => f ∈ samples t (D x)))).trans
        (Nat.mul_le_mul_right _ hB))

private theorem sample_estimate {b w r : ℕ} (hb : 10000 ≤ b) (hw : b^999 ≤ w)
    (hw' : w ≤ b^1001) (hr : r ≤ b^1001) :
    r^12 * b^951 + w * w * (b^750)^12 * w < w * (b^998)^12 := by
  have hb' : 0 < b := (by decide : 0 < 10000).trans_le hb
  calc
    _ ≤ (b^1001)^12 * b^951 + (b^1001 * b^1001 * (b^750)^12 * b^1001) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 12))
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hw' hw')) hw')
    _ = b^12963 + b^12003 := by simp only [← pow_mul, ← pow_add]
    _ ≤ b^12974 + b^12974 := Nat.add_le_add
      (Nat.pow_le_pow_right hb' (by decide : 12963 ≤ 12974))
      (Nat.pow_le_pow_right hb' (by decide : 12003 ≤ 12974))
    _ < b^12974 * b := by
      rw [← Nat.mul_two]
      exact Nat.mul_lt_mul_of_pos_left ((by decide : 2 < 10000).trans_le hb) (pow_pos hb' _)
    _ = b^999 * (b^998)^12 := by rw [← pow_mul, ← pow_add]; exact (pow_succ b 12974).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hw

private theorem one_class (E : Edges V) (R W : Finset V) (b : ℕ) (hb : 10000 ≤ b)
    (hw : b^999 ≤ W.card) (hw' : W.card ≤ b^1001) (hr : R.card ≤ b^1001)
    (hd : ∀ x ∈ W, b^998 ≤ (nbr E R x).card) :
    ∃ A ⊆ W, b^951 ≤ A.card ∧ ∀ u ∈ A, ∀ v ∈ A,
      b^750 ≤ (nbr E R u ∩ nbr E R v).card :=
  class_from_samples W R (nbr E R) 12 (b^998) (b^750) (b^951) (fun _ _ => filter_subset _ _) hd
    (sample_estimate hb hw hw' hr)

/-- A maximum-cardinality disjoint packing from a finite family is saturated:
every nonempty member meets its union. Use natural-number labels so the
packing has the indexing required by `Classes`. -/
private theorem saturated_packing [Fintype V] (F : Finset (Finset V)) :
    ∃ (I : Finset ℕ) (g : ℕ → Finset V), (∀ i ∈ I, g i ∈ F) ∧
      (I : Set ℕ).PairwiseDisjoint g ∧ ∀ A ∈ F, A.Nonempty → ¬ Disjoint A (I.biUnion g) := by
  classical
  let : Encodable (Finset V) := Fintype.toEncodable _
  let g := fun i : ℕ => (Encodable.decode (α := Finset V) i).getD ∅
  have hg (A : Finset V) : g (Encodable.encode A) = A := by simp [g]
  let L := F.image Encodable.encode
  let P := L.powerset.filter fun I : Finset ℕ => (I : Set ℕ).PairwiseDisjoint g
  have h0 : ∅ ∈ P := by simp [P]
  obtain ⟨I, hI, hm⟩ := P.exists_max_image Finset.card ⟨∅, h0⟩
  have hIL : I ⊆ L := mem_powerset.mp (mem_filter.mp hI).1
  have hdis : (I : Set ℕ).PairwiseDisjoint g := (mem_filter.mp hI).2
  refine ⟨I, g, ?_, hdis, ?_⟩
  · intro i hi
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (hIL hi)
    rwa [hg]
  · intro A hA hne hsep
    let i := Encodable.encode A
    have heq : g i = A := hg A
    have hsep' : Disjoint (g i) (I.biUnion g) := heq ▸ hsep
    have hi : i ∉ I := by
      intro hi
      obtain ⟨x, hx⟩ := hne
      have hx' : x ∈ g i := heq ▸ hx
      exact disjoint_left.mp hsep' hx' (subset_biUnion_of_mem g hi hx')
    have hins : insert i I ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_image_of_mem _ hA) hIL), ?_⟩
      rw [coe_insert]
      exact hdis.insert fun j hj _ => hsep'.mono_right (subset_biUnion_of_mem g hj)
    have hle := hm _ hins
    rw [card_insert_of_notMem hi] at hle
    omega

/-- Under the degree and density hypotheses, disjoint classes cover at least
one hundredth of `K`, with their common neighbors outside the whole union. -/
theorem exists_classes {V : Type*} [Fintype V] [LinearOrder V] (E : Edges V) (K X : Finset V)
    (b : ℕ) (hb : 10000 ≤ b) (hl : b^1000 ≤ K.card) (hu : K.card ≤ b^1001) (h : On E K)
    (hx : X ⊆ K) (hX : K.card ≤ 6 * X.card) (hd : ∀ v ∈ X, b^999 ≤ (nbr E K v).card) :
    Nonempty (Classes E K X b) := by
  classical
  obtain ⟨Y, hyX, hsize, hdeg⟩ := reservoir E K X b hb h hx hX hd
  have hyK := hyX.trans hx
  let R := K \ Y
  let Good := fun A : Finset V => b^951 ≤ A.card ∧ ∀ u ∈ A, ∀ v ∈ A,
    b^750 ≤ (nbr E R u ∩ nbr E R v).card
  let F := Y.powerset.filter Good
  obtain ⟨I, g, hin, hdis, hsat⟩ := saturated_packing F
  have hspec (i) (hi : i ∈ I) : g i ⊆ Y ∧ Good (g i) :=
    ⟨mem_powerset.mp (mem_filter.mp (hin i hi)).1, (mem_filter.mp (hin i hi)).2⟩
  let U := I.biUnion g
  have hUY : U ⊆ Y := biUnion_subset_iff_forall_subset.mpr fun i hi => (hspec i hi).1
  have hb' : 0 < b := (by decide : 0 < 10000).trans_le hb
  have hleft : (Y \ U).card < b^999 := by
    by_contra! hmany
    have hw : Y \ U ⊆ Y := sdiff_subset
    obtain ⟨A, hAW, hA, hc⟩ := one_class E R (Y \ U) b hb hmany
      ((card_le_card (hw.trans hyK)).trans hu) ((card_le_card (sdiff_subset : R ⊆ K)).trans hu)
      (fun x hx => hdeg x (hw hx))
    have hAF : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (hAW.trans hw), hA, hc⟩
    exact hsat A hAF (card_pos.mp ((pow_pos hb' 951).trans_le hA)) (sdiff_disjoint.mono_left hAW)
  refine ⟨{ ids := I, group := g, small := ?_, sub := fun i hi => (hspec i hi).1.trans hyX,
            disj := hdis, large := ?_, common := ?_ }⟩
  · apply Nat.le_of_mul_le_mul_right (c := b^951) _ (pow_pos hb' _)
    calc
      I.card * b^951 ≤ ∑ i ∈ I, (g i).card := count_le_sum fun i hi => (hspec i hi).2.1
      _ = U.card := (card_biUnion hdis).symm
      _ ≤ K.card := card_le_card (hUY.trans hyK)
      _ ≤ b^1001 := hu
      _ = b^50 * b^951 := pow_add b 50 951
  · have hscale : 10000 * b^999 ≤ K.card := calc
      _ ≤ b * b^999 := Nat.mul_le_mul_right _ hb
      _ = b^1000 := (pow_succ' b 999).symm
      _ ≤ K.card := hl
    have hsplit := card_sdiff_add_card_eq_card hUY
    change K.card ≤ 100 * U.card
    omega
  · intro i hi u hu v hv _
    have hR : R ⊆ K \ U := sdiff_subset_sdiff_right K hUY
    exact ((hspec i hi).2.2 u hu v hv).trans (card_le_card (inter_subset_inter
      (nbr_mono_set E hR u) (nbr_mono_set E hR v)))

end EG184
